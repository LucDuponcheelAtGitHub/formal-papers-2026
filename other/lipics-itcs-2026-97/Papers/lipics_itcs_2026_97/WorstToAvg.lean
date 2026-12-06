module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.Defs
import Papers.lipics_itcs_2026_97.Derandomization
import Papers.lipics_itcs_2026_97.LanguageCompression
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case to Errorless Average-Case Reductions for `MINrK` and `MINK` (Section 5)

This module proves Theorems 5.1 and 5.2 (Theorem 1.3 and Theorem 1.4 in Section 1.1):

* `theorem_5_1`: unconditional equivalence between worst-case hardness and deterministic errorless
  average-case hardness of `MINrK^{poly}`
  (`MINrKPolyNotIn (PromiseP encBits) ↔ MINrKPolyNotIn AvgP`).
* `theorem_5_2`: under `E_not_subset_ioSIZE`, equivalence between worst-case hardness and
  randomized errorless average-case hardness of `MINK^{poly}`
  (`MINKPolyNotIn (PromiseBPP encBits) ↔ MINKPolyNotIn AvgBPP`).

It also provides two small reusable helpers (`blockTrials_hoeffding_bound` and
`exists_finite_table_polyTime`) for independent trial concentration and finite-length patching.
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.Kolmogorov
open scoped BigOperators ENNReal

/-! ### Independent Block-Trial Hoeffding Concentration and Finite-Table Patching -/

/-- **Hoeffding bound for `N` independent `B`-bit block trials**: splitting a uniform `(N * B)`-bit
coin tape into `N` consecutive `B`-bit blocks via `BitString.listBlock`, the empirical frequency of
a Boolean predicate `f` deviates from its expectation by at least `ε` with probability at most
`2 * Real.exp (-(N * ε ^ 2) / 2)`. -/
theorem blockTrials_hoeffding_bound (f : List Bool → Bool) (N B : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((BitString.uniformList (N * B)).toOuterMeasure
      {coins | ε ≤
        |(((List.range N).countP fun j => f (BitString.listBlock B coins j) : ℕ) : ℝ) / (N : ℝ) -
          (((BitString.uniformList B).map f) true).toReal|}).toReal ≤
      2 * Real.exp (-(N * ε ^ 2) / 2) := by
  classical
  let score : BitString B → ℝ := fun r => if f (List.ofFn r) then 1 else 0
  have hscore_bd : ∀ r, |score r| ≤ 1 := by
    intro r; dsimp only [score]; split_ifs <;> norm_num
  have hmean : 𝔼 r : BitString B, score r = (((BitString.uniformList B).map f) true).toReal := by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    have hsum : (∑ r : BitString B, score r) =
        ((Finset.univ.filter fun r : BitString B => f (List.ofFn r) = true).card : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [hsum]
    unfold BitString.uniformList
    rw [PMF.map_comp, PMF.uniformOfFintype_map_apply]
    have hcard : Nat.card {r : BitString B // (f ∘ List.ofFn) r = true} =
        (Finset.univ.filter fun r : BitString B => f (List.ofFn r) = true).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcount_eq : ∀ w : BitString (N * B),
      (((List.range N).countP fun j => f (BitString.listBlock B (List.ofFn w) j) : ℕ) : ℝ) =
        ∑ j : Fin N, score (BitString.blocksEquiv w j) := by
    intro w
    rw [List.countP_eq_length_filter]
    have hcard_eq : ((List.range N).filter fun j =>
          f (BitString.listBlock B (List.ofFn w) j)).length =
        (Finset.univ.filter fun j : Fin N =>
          f (List.ofFn (BitString.blocksEquiv w j)) = true).card := by
      have hnodup : ((List.range N).filter fun j =>
          f (BitString.listBlock B (List.ofFn w) j)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_bij
        (fun j hj => ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
        ?_ ?_ ?_
      · intro j hj
        have hj' := List.mem_filter.mp (List.mem_toFinset.mp hj)
        have hlt : j < N := List.mem_range.mp hj'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hblk : BitString.listBlock B (List.ofFn w) j =
            List.ofFn (BitString.blocksEquiv w ⟨j, hlt⟩) := by
          simpa [BitString.blocksEquiv_apply] using BitString.listBlock_ofFn w ⟨j, hlt⟩
        rw [← hblk]
        exact hj'.2
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.2, ?_⟩),
          Fin.ext rfl⟩
        have hblk : BitString.listBlock B (List.ofFn w) j.1 =
            List.ofFn (BitString.blocksEquiv w j) := by
          simpa [BitString.blocksEquiv_apply] using BitString.listBlock_ofFn w j
        rw [hblk]
        exact hj'
    rw [hcard_eq]
    simp only [score, Finset.sum_boole]
  have hhoeff := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le
    (m := N) score hscore_bd hε
  rw [hmean] at hhoeff
  have hpush : (PMF.uniformOfFintype (BitString (N * B))).map
      (BitString.blocksEquiv (m := N) (k := B)) =
      PMF.uniformOfFintype (Fin N → BitString B) :=
    PMF.uniformOfFintype_map_equiv (BitString.blocksEquiv (m := N) (k := B))
  have hmap_le : (BitString.uniformList (N * B)).toOuterMeasure
      {coins | ε ≤
        |(((List.range N).countP fun j => f (BitString.listBlock B coins j) : ℕ) : ℝ) / (N : ℝ) -
          (((BitString.uniformList B).map f) true).toReal|} ≤
      (PMF.uniformOfFintype (Fin N → BitString B)).toOuterMeasure
        {ω | ε ≤ |(∑ j, score (ω j)) / (N : ℝ) -
          (((BitString.uniformList B).map f) true).toReal|} := by
    rw [← hpush, BitString.uniformList, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine le_of_eq (congrArg _ ?_)
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcount_eq w]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmap_le.trans hhoeff)).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

private theorem computableInPolyTime_mem_list (L : List (List Bool)) :
    ComputableInPolyTime (fun x : List Bool => decide (x ∈ L)) encBits encBool := by
  induction L with
  | nil =>
    simpa using (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) false)
  | cons a rest ih =>
    have hEq : ComputableInPolyTime (fun x : List Bool => x == a) encBits encBool :=
      ComputableInPolyTime.beq .id' (.const a)
    have hite := ComputableInPolyTime.ite' hEq (.const true) ih
    convert hite using 1
    funext x
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]

/-- For any finite length cutoff `N₀` and any predicate `Q : List Bool → Prop`, there exists a
polynomial-time Boolean table agreeing with `Q` on all binary strings of length `< N₀`. -/
theorem exists_finite_table_polyTime (N₀ : ℕ) (Q : List Bool → Prop) :
    ∃ tbl : List Bool → Bool,
      ComputableInPolyTime tbl encBits encBool ∧
      ∀ x : List Bool, x.length < N₀ → (tbl x = true ↔ Q x) := by
  classical
  let S : Finset (List Bool) :=
    ((Finset.range N₀).biUnion fun m =>
      (Finset.univ : Finset (BitString m)).image List.ofFn).filter Q
  let L : List (List Bool) := S.toList
  refine ⟨fun x => decide (x ∈ L), computableInPolyTime_mem_list L, fun x hx => ?_⟩
  simp only [decide_eq_true_eq, L, Finset.mem_toList, S, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2, fun hQ => ⟨⟨x.length, hx, fun i => x.get i, List.ofFn_get x⟩, hQ⟩⟩

private theorem isSparseAt_ofSet_eq (L : Set (List Bool)) (s : ℝ) (n : ℕ) :
    IsSparseAt (PromiseProblem.ofSet L) s n ↔
      by
        classical
        exact (((Finset.univ : Finset (BitString n)).filter fun x => List.ofFn x ∈ L).card : ℝ) /
          (2 : ℝ) ^ n ≤ s := by
  classical
  rw [isSparseAt_iff]
  simp

private theorem map_uniformList_eq_card_div {α : Type*} [DecidableEq α] (f : List Bool → α)
    (a : α) (n : ℕ) :
    (((BitString.uniformList n).map f) a).toReal =
      ((Finset.univ.filter fun x : BitString n => f (List.ofFn x) = a).card : ℝ) / (2 : ℝ) ^ n := by
  unfold BitString.uniformList
  rw [PMF.map_comp, PMF.uniformOfFintype_map_apply]
  have hcard : Nat.card {x : BitString n // (f ∘ List.ofFn) x = a} =
      (Finset.univ.filter fun x : BitString n => f (List.ofFn x) = a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp [Fintype.card_bool, Fintype.card_fin]

private theorem ofSet_mem_PromiseBPP_of_polyTime {f : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBool) :
    PromiseProblem.ofSet {x | f x = true} ∈ PromiseBPP encBits := by
  rw [mem_PromiseBPP_iff_exists_isPPTOn]
  refine ⟨fun x => pure (f x), hf.isPPTOn, fun x hx => ?_, fun x hx => ?_⟩
  · have hfx : f x = true := hx
    simp [hfx]
    norm_num
  · have hfx : f x = false := by
      have : f x ≠ true := hx
      cases h : f x <;> simp_all
    simp [hfx]
    norm_num

/-! ### Theorem 5.1: Worst-case to deterministic errorless average-case reduction for `MINrK` -/

/-- **Theorem 5.1** (also Theorem 1.4): `MINrK^{poly} ∉ P` if and only if `MINrK^{poly} ∉ AvgP`
(unconditionally). -/
theorem theorem_5_1 :
    MINrKPolyNotIn (PromiseP encBits) ↔ MINrKPolyNotIn AvgP := by
  constructor
  · intro hNotP t₁ t₂ ht₁ h₁₂ hAvg
    let q : Polynomial ℕ := (Polynomial.X + 1) ^ 5
    have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
    obtain ⟨H, hH_poly, hH_ev⟩ := hAvg q hq_pos
    let isBot : List Bool → Bool := fun x => !(H x).isSome
    have hisBot_poly : ComputableInPolyTime isBot encBits encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hH_poly)
    let L : Set (List Bool) := {x | isBot x = true}
    have hL_BPP : PromiseProblem.ofSet L ∈ PromiseBPP encBits :=
      ofSet_mem_PromiseBPP_of_polyTime hisBot_poly
    obtain ⟨Dec, hDec_ppt, hDec_ev⟩ := theorem_2_5 hL_BPP 5
    obtain ⟨pDec, cDec, _, hpDec_mono, hDec_rK⟩ := exists_randTimeBounded_of_isPPTOn hDec_ppt
    let t₃ : Polynomial ℕ := t₂ + pDec
    have h₂₃ : ∀ n, t₂.eval n ≤ t₃.eval n := fun n => by simp [t₃]
    have h₁₃ : ∀ n, t₁.eval n ≤ t₃.eval n := fun n => (h₁₂ n).trans (h₂₃ n)
    have hevt : ∀ᶠ n : ℕ in atTop,
        ((∀ x : List Bool, x.length = n → x ∈ (MINrK t₁.eval t₂.eval h₁₂).yes →
            H x = some true ∨ H x = none) ∧
          (∀ x : List Bool, x.length = n → x ∈ (MINrK t₁.eval t₂.eval h₁₂).no →
            H x = some false ∨ H x = none) ∧
          (((BitString.uniformList n).map H) none).toReal ≤ 1 / ((q.eval n : ℕ) : ℝ)) ∧
        (IsSparseAt (PromiseProblem.ofSet L) (1 / (n : ℝ) ^ 5) n →
          ∀ x : List Bool, x.length = n → x ∈ (PromiseProblem.ofSet L).yes →
            ∃ y : List Bool, y.length = n - (5 - 3) * Nat.log 2 n ∧
              (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec y)) x).toReal) ∧
        (1 ≤ n ∧ cDec + 4 ≤ 2 * Nat.log 2 n ∧ 2 * Nat.log 2 n ≤ n) := by
      filter_upwards [hH_ev, hDec_ev, eventually_ge_atTop 1,
        Nat.eventually_le_log (cDec + 4) Nat.one_lt_two,
        Nat.eventually_add_mul_log_le 0 2 Nat.one_lt_two] with n h1 h2 hn1 hlog1 hlog2
      refine ⟨h1, h2, hn1, by omega, by omega⟩
    rw [Filter.eventually_atTop] at hevt
    obtain ⟨N₀, hN₀⟩ := hevt
    obtain ⟨tbl, htbl_poly, htbl_spec⟩ :=
      exists_finite_table_polyTime N₀ (fun x => x ∈ (MINrK t₁.eval t₃.eval h₁₃).yes)
    let A : List Bool → Bool := fun x =>
      if x.length < N₀ then tbl x else (H x).getD true
    have hA_poly : ComputableInPolyTime A encBits encBool := by
      have hcond : ComputableInPolyTime (fun x : List Bool => decide (x.length < N₀))
          encBits encBool :=
        ComputableInPolyTime.unary_lt' ComputableInPolyTime.length_bits (.const N₀)
      have hget : ComputableInPolyTime (fun x : List Bool => (H x).getD true) encBits encBool :=
        ComputableInPolyTime.optionGetDWithInput hH_poly (.const true)
      have hite := ComputableInPolyTime.ite' hcond htbl_poly hget
      convert hite using 1
      funext x
      simp [A]
    have hA_solves : (MINrK t₁.eval t₃.eval h₁₃).SolvedBy A := by
      constructor
      · intro x hx
        by_cases hlt : x.length < N₀
        · simp only [A, hlt, ↓reduceIte]
          exact (htbl_spec x hlt).mpr hx
        · simp only [A, hlt, ↓reduceIte]
          have hge : N₀ ≤ x.length := by omega
          have hH_yes := (hN₀ x.length hge).1.1 x rfl hx
          rcases hH_yes with hst | hnone
          · simp [hst]
          · simp [hnone]
      · intro x hx
        by_cases hlt : x.length < N₀
        · simp only [A, hlt, ↓reduceIte]
          have hnot : x ∉ (MINrK t₁.eval t₃.eval h₁₃).yes :=
            Set.disjoint_right.mp (MINrK t₁.eval t₃.eval h₁₃).disjoint hx
          cases ht : tbl x with
          | false => rfl
          | true => exact absurd ((htbl_spec x hlt).mp ht) hnot
        · simp only [A, hlt, ↓reduceIte]
          have hge : N₀ ≤ x.length := by omega
          obtain ⟨⟨_, hH_no, hH_bot⟩, hDec_n, hn1, hlog1, hlog2⟩ := hN₀ x.length hge
          have hnot_none : H x ≠ none := by
            intro hnone
            have hsparse :
                IsSparseAt (PromiseProblem.ofSet L) (1 / (x.length : ℝ) ^ 5) x.length := by
              rw [isSparseAt_ofSet_eq]
              refine le_trans (le_of_eq ?_) (hH_bot.trans ?_)
              · rw [map_uniformList_eq_card_div]
                congr 2
                refine Finset.card_bij (fun u _ => u) ?_ ?_ ?_
                · intro u hu
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, isBot,
                    Set.mem_ofPred_eq, Bool.not_eq_true', Option.isSome_eq_false_iff,
                    Option.isNone_iff_eq_none] at hu ⊢
                  exact hu
                · intro _ _ _ _ h; exact h
                · intro u hu
                  refine ⟨u, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, isBot,
                    Set.mem_ofPred_eq, Bool.not_eq_true', Option.isSome_eq_false_iff,
                    Option.isNone_iff_eq_none] at hu ⊢
                  exact hu
              · have hq_ge : (x.length : ℝ) ^ 5 ≤ ((q.eval x.length : ℕ) : ℝ) := by
                  have hnat : x.length ^ 5 ≤ q.eval x.length := by
                    simp only [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
                      Polynomial.eval_one]
                    exact Nat.pow_le_pow_left (by omega) 5
                  exact_mod_cast hnat
                have hx_pos : (0 : ℝ) < (x.length : ℝ) := by exact_mod_cast hn1
                exact one_div_le_one_div_of_le (by positivity) hq_ge
            have hxL : x ∈ (PromiseProblem.ofSet L).yes := by
              simp [L, isBot, hnone]
            obtain ⟨y, hy_len, hy_prob⟩ := hDec_n hsparse x rfl hxL
            have hy_le : y.length ≤ x.length := by omega
            have hstep : pDec.eval y.length ≤ t₃.eval x.length :=
              (hpDec_mono hy_le).trans (by simp [t₃])
            have hrK : randTimeBounded (2 / 3) t₃.eval x ≤ (y.length + cDec : ℕ) :=
              hDec_rK y x hstep hy_prob
            have hrK_lo : randTimeBounded (1 - 2 / 3) t₃.eval x ≤ (y.length + cDec : ℕ) :=
              (randTimeBounded_mono_prob (by norm_num) t₃.eval x).trans hrK
            have hno_ineq : (x.length : ℕ∞) ≤
                randTimeBounded (1 - 2 / 3) t₃.eval x + ((2 + 1 : ℕ) : ℕ∞) := hx
            have hcomb : (x.length : ℕ∞) ≤ ((y.length + cDec + 3 : ℕ) : ℕ∞) := by
              calc (x.length : ℕ∞)
                  ≤ randTimeBounded (1 - 2 / 3) t₃.eval x + ((2 + 1 : ℕ) : ℕ∞) := hno_ineq
                _ ≤ (y.length + cDec : ℕ) + ((2 + 1 : ℕ) : ℕ∞) := add_le_add hrK_lo le_rfl
                _ = ((y.length + cDec + 3 : ℕ) : ℕ∞) := by push_cast; rfl
            have hnat : x.length ≤ y.length + cDec + 3 := by exact_mod_cast hcomb
            omega
          have hx_no2 : x ∈ (MINrK t₁.eval t₂.eval h₁₂).no := by
            have hanti : randTimeBounded (1 - 2 / 3) t₃.eval x ≤
                randTimeBounded (1 - 2 / 3) t₂.eval x :=
              randTimeBounded_anti_time h₂₃ (1 - 2 / 3) x
            have hno_ineq : (x.length : ℕ∞) ≤
                randTimeBounded (1 - 2 / 3) t₃.eval x + ((2 + 1 : ℕ) : ℕ∞) := hx
            exact hno_ineq.trans (add_le_add hanti le_rfl)
          rcases hH_no x rfl hx_no2 with hsf | hnone
          · simp [hsf]
          · exact absurd hnone hnot_none
    exact hNotP t₁ t₃ ht₁ h₁₃ (mem_PromiseP_iff.mpr ⟨A, hA_poly, hA_solves⟩)
  · intro hNotAvg t₁ t₂ ht₁ h₁₂ hP
    exact hNotAvg t₁ t₂ ht₁ h₁₂ (PromiseP_subset_AvgP hP)

/-! ### Theorem 5.2: Worst-case to randomized errorless average-case reduction for `MINK` -/

private theorem two_mul_exp_neg_six_le_one_third :
    2 * Real.exp (-6 : ℝ) ≤ 1 / 3 := by
  have hexp : (7 : ℝ) ≤ Real.exp 6 := by
    linarith [Real.add_one_le_exp (6 : ℝ)]
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
  rw [show 2 * (Real.exp 6)⁻¹ = 2 / Real.exp 6 by ring, div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- **Promise-BPP membership from a constant acceptance-probability gap**:
if `P : List Bool → ProbComp Bool` is strict PPT and `lo < hi`, then the promise problem with
YES = `{x | hi ≤ Pr[P x]}` and NO = `{x | Pr[P x] ≤ lo}` belongs to `PromiseBPP encBits`. -/
theorem mem_PromiseBPP_of_probGap {P : List Bool → ProbComp Bool}
    (hP : IsPPTOn encBits encBool P) {lo hi : ℝ} (hgap : lo < hi) :
    ({ yes := {x | hi ≤ Pr[P x]}
       no := {x | Pr[P x] ≤ lo}
       disjoint := Set.disjoint_left.mpr fun _ hy hn => by
         simp only [Set.mem_ofPred_eq] at hy hn; linarith } : PromiseProblem (List Bool)) ∈
      PromiseBPP encBits := by
  by_cases hhi0 : hi ≤ 0
  · rw [mem_PromiseBPP_iff_exists_isPPTOn]
    refine ⟨fun _ => pure true, (ComputableInPolyTime.const true).isPPTOn, fun x _ => ?_,
      fun x hx => ?_⟩
    · change (2 : ℝ) / 3 ≤ ((ProbComp.eval (pure true)) true).toReal
      simp only [ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]; norm_num
    · have h0 : (0 : ℝ) ≤ Pr[P x] := ENNReal.toReal_nonneg
      have hx' : Pr[P x] ≤ lo := hx
      linarith
  by_cases hlo1 : 1 ≤ lo
  · rw [mem_PromiseBPP_iff_exists_isPPTOn]
    refine ⟨fun _ => pure false, (ComputableInPolyTime.const false).isPPTOn, fun x hx => ?_,
      fun x _ => ?_⟩
    · have h1 : Pr[P x] ≤ 1 := by
        have hle := PMF.coe_le_one (ProbComp.eval (P x)) true
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      have hx' : hi ≤ Pr[P x] := hx
      linarith
    · change (2 : ℝ) / 3 ≤ ((ProbComp.eval (Bool.not <$> pure false)) true).toReal
      rw [ProbComp.eval_map, ProbComp.eval_pure, PMF.map_apply, tsum_eq_single false]
      · simp only [Bool.not_false, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one]; norm_num
      · intro b hb; cases b <;> simp_all
  push Not at hhi0 hlo1
  let lo' : ℝ := max 0 lo
  let hi' : ℝ := min 1 hi
  have hgap' : lo' < hi' := by
    simp only [lo', hi', max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, hlo1⟩, ⟨hhi0, hgap⟩⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hgap'
  have hq_nonneg : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) ≤ (q : ℝ) := (le_max_left 0 lo).trans hq_lo.le
    exact_mod_cast this
  let num : ℕ := q.num.toNat
  let den : ℕ := q.den
  have hden_pos : 0 < den := q.pos
  have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
    have hnum_eq : (num : ℝ) = (q.num : ℝ) := by
      dsimp only [num]
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    rw [hnum_eq]
  have hlo_lt : lo < (num : ℝ) / (den : ℝ) :=
    (le_max_right 0 lo).trans_lt (hq_eq ▸ hq_lo)
  have hhi_gt : (num : ℝ) / (den : ℝ) < hi :=
    (hq_eq ▸ hq_hi).trans_le (min_le_right 1 hi)
  let ε : ℝ := min (hi - (num : ℝ) / (den : ℝ)) ((num : ℝ) / (den : ℝ) - lo)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨N, hN_ge⟩ := exists_nat_gt (12 / ε ^ 2)
  have hN_pos : 0 < N := by
    have h1 : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_ge
    exact_mod_cast h1
  have hN_exp : -((N : ℝ) * ε ^ 2) / 2 ≤ -6 := by
    have h1 : 12 < (N : ℝ) * ε ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hN_ge
      linarith
    linarith
  obtain ⟨c, d, evalP, hevalP, hlaw⟩ := hP.exists_seeded_evaluator
  let B (x : List Bool) : ℕ := c * (x.length + 1) ^ d
  let decideGap (x coins : List Bool) : Bool :=
    decide (num * N ≤ den * (List.range N).countP fun j =>
      evalP x (BitString.listBlock (B x) coins j))
  let M (x : List Bool) : ProbComp Bool :=
    decideGap x <$> BitString.sampleList (N * B x)
  have hB_poly : ComputableInPolyTime B encBits encUnary := by
    have hpoly : ComputableInPolyTime (fun n : ℕ => c * (n + 1) ^ d) encUnary encUnary := by
      fun_prop
    exact hpoly.comp ComputableInPolyTime.length_bits
  have hNB_poly : ComputableInPolyTime (fun x : List Bool => N * B x) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (.const N) hB_poly
  have hdec_poly : ComputableInPolyTime (fun p : List Bool × List Bool => decideGap p.1 p.2)
      (encPair encBits encBits) encBool := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hcoins : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hrange : ComputableInPolyTime (fun _ : List Bool × List Bool => List.range N)
        (encPair encBits encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp (.const N)
    have htest : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ =>
          evalP p.1.1 (BitString.listBlock (B p.1.1) p.1.2 p.2))
        (encPair (encPair encBits encBits) encUnary) encBool := by
      have hp1 : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.1)
          (encPair (encPair encBits encBits) encUnary) encBits :=
        hx.comp (ComputableInPolyTime.fst _ _)
      have hp2 : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.2)
          (encPair (encPair encBits encBits) encUnary) encBits :=
        hcoins.comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.2)
          (encPair (encPair encBits encBits) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hBp : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => B p.1.1)
          (encPair (encPair encBits encBits) encUnary) encUnary :=
        hB_poly.comp hp1
      have hblk : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × ℕ => BitString.listBlock (B p.1.1) p.1.2 p.2)
          (encPair (encPair encBits encBits) encUnary) encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hp2 (ComputableInPolyTime.unary_mul' hj hBp))
          hBp
      exact hevalP.comp (hp1.prod hblk)
    have hcnt : ComputableInPolyTime
        (fun p : List Bool × List Bool => (List.range N).countP fun j =>
          evalP p.1 (BitString.listBlock (B p.1) p.2 j))
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.countPWith htest .id' hrange
    exact ComputableInPolyTime.unary_le' (.const (num * N))
      (ComputableInPolyTime.unary_mul' (.const den) hcnt)
  have hM_ppt : IsPPTOn encBits encBool M :=
    (isPPTOn_sampleList.preprocess hNB_poly).map_with hdec_poly
  rw [mem_PromiseBPP_iff_exists_isPPTOn]
  refine ⟨M, hM_ppt, ?_, ?_⟩
  · intro x hx
    have hx' : hi ≤ Pr[P x] := hx
    have hmean_eq : (((BitString.uniformList (B x)).map (evalP x)) true).toReal = Pr[P x] := by
      rw [hlaw x]; rfl
    have hhoeff := blockTrials_hoeffding_bound (evalP x) N (B x) hε_pos.le
    rw [hmean_eq] at hhoeff
    have hbad_le : ((BitString.uniformList (N * B x)).toOuterMeasure
        {coins | ε ≤
          |(((List.range N).countP fun j =>
              evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) -
            Pr[P x]|}).toReal ≤ 1 / 3 :=
      hhoeff.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN_exp)
        (by norm_num)).trans two_mul_exp_neg_six_le_one_third)
    have hsub : {coins | decideGap x coins = false} ⊆
        {coins | ε ≤
          |(((List.range N).countP fun j =>
              evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) -
            Pr[P x]|} := by
      intro coins hfalse
      simp only [Set.mem_ofPred_eq, decideGap, decide_eq_false_iff_not, not_le] at hfalse
      have hcnt_lt :
          (((List.range N).countP fun j =>
            evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) <
            (num : ℝ) / (den : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        have hdpos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
        rw [div_lt_div_iff₀ hNpos hdpos]
        have hcast : ((den * (List.range N).countP fun j =>
            evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) <
            ((num * N : ℕ) : ℝ) := by exact_mod_cast hfalse
        push_cast at hcast
        linarith
      simp only [Set.mem_ofPred_eq]
      rw [abs_sub_comm]
      have hε_le : ε ≤ hi - (num : ℝ) / (den : ℝ) := min_le_left _ _
      exact (by linarith : ε ≤ _).trans (le_abs_self _)
    have hfalse_le : ((ProbComp.eval (M x)) false).toReal ≤ 1 / 3 := by
      have heq : (ProbComp.eval (M x)) false =
          (BitString.uniformList (N * B x)).toOuterMeasure {coins | decideGap x coins = false} := by
        simp only [M, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_apply,
          PMF.toOuterMeasure_apply]
        refine tsum_congr fun coins => ?_
        by_cases h : decideGap x coins = false
        · simp [Set.indicator, h]
        · simp [Set.indicator, h]
      rw [heq]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((BitString.uniformList (N * B x)).toOuterMeasure.mono hsub)).trans hbad_le
    have hsum := PMF.toReal_true_add_toReal_false (ProbComp.eval (M x))
    change (2 : ℝ) / 3 ≤ ((ProbComp.eval (M x)) true).toReal
    linarith
  · intro x hx
    have hx' : Pr[P x] ≤ lo := hx
    have hmean_eq : (((BitString.uniformList (B x)).map (evalP x)) true).toReal = Pr[P x] := by
      rw [hlaw x]; rfl
    have hhoeff := blockTrials_hoeffding_bound (evalP x) N (B x) hε_pos.le
    rw [hmean_eq] at hhoeff
    have hbad_le : ((BitString.uniformList (N * B x)).toOuterMeasure
        {coins | ε ≤
          |(((List.range N).countP fun j =>
              evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) -
            Pr[P x]|}).toReal ≤ 1 / 3 :=
      hhoeff.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN_exp)
        (by norm_num)).trans two_mul_exp_neg_six_le_one_third)
    have hsub : {coins | decideGap x coins = true} ⊆
        {coins | ε ≤
          |(((List.range N).countP fun j =>
              evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) -
            Pr[P x]|} := by
      intro coins htrue
      simp only [Set.mem_ofPred_eq, decideGap, decide_eq_true_eq] at htrue
      have hcnt_ge : (num : ℝ) / (den : ℝ) ≤
          (((List.range N).countP fun j =>
            evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) / (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        have hdpos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
        rw [div_le_div_iff₀ hdpos hNpos]
        have hcast : ((num * N : ℕ) : ℝ) ≤
            ((den * (List.range N).countP fun j =>
              evalP x (BitString.listBlock (B x) coins j) : ℕ) : ℝ) := by exact_mod_cast htrue
        push_cast at hcast
        linarith
      simp only [Set.mem_ofPred_eq]
      have hε_le : ε ≤ (num : ℝ) / (den : ℝ) - lo := min_le_right _ _
      exact (by linarith : ε ≤ _).trans (le_abs_self _)
    have htrue_le : ((ProbComp.eval (M x)) true).toReal ≤ 1 / 3 := by
      have heq : (ProbComp.eval (M x)) true =
          (BitString.uniformList (N * B x)).toOuterMeasure {coins | decideGap x coins = true} := by
        simp only [M, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_apply,
          PMF.toOuterMeasure_apply]
        refine tsum_congr fun coins => ?_
        by_cases h : decideGap x coins = true
        · simp [Set.indicator, h]
        · simp [Set.indicator, h]
      rw [heq]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((BitString.uniformList (N * B x)).toOuterMeasure.mono hsub)).trans hbad_le
    have hnot_eq : Pr[Bool.not <$> M x] = ((ProbComp.eval (M x)) false).toReal := by
      rw [ProbComp.eval_map]
      congr 1
      rw [PMF.map_apply, tsum_eq_single false]
      · simp
      · intro b hb; cases b <;> simp_all
    rw [hnot_eq]
    have hsum := PMF.toReal_true_add_toReal_false (ProbComp.eval (M x))
    linarith

/-- **Theorem 5.2** (also Theorem 1.3): Assuming `E_not_subset_ioSIZE`,
`MINK^{poly} ∉ BPP` if and only if `MINK^{poly} ∉ AvgBPP`. -/
theorem theorem_5_2 (hE : E_not_subset_ioSIZE) :
    MINKPolyNotIn (PromiseBPP encBits) ↔ MINKPolyNotIn AvgBPP := by
  constructor
  · intro hNotBPP t₁ t₂ ht₁ h₁₂ hAvg
    let q : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + 1) ^ 5
    have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
    obtain ⟨H, hH_ppt, hH_ev⟩ := hAvg q hq_pos
    let isBotProb : List Bool → ProbComp Bool := fun x => (fun o => !o.isSome) <$> H x
    have hisBot_ppt : IsPPTOn encBits encBool isBotProb :=
      hH_ppt.map (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome .id'))
    have hisBot_eq : ∀ x, Pr[isBotProb x] = ((ProbComp.eval (H x)) none).toReal := by
      intro x
      change ((ProbComp.eval ((fun o => !o.isSome) <$> H x)) true).toReal = _
      rw [ProbComp.eval_map]
      congr 1
      rw [PMF.map_apply, tsum_eq_single none]
      · simp
      · intro o ho; cases o with
        | none => exact absurd rfl ho
        | some b => simp
    let Pbot : PromiseProblem (List Bool) :=
      { yes := {x | (1 : ℝ) / 10 ≤ Pr[isBotProb x]}
        no := {x | Pr[isBotProb x] ≤ (1 : ℝ) / 20}
        disjoint := Set.disjoint_left.mpr fun _ hy hn => by
          simp only [Set.mem_ofPred_eq] at hy hn; linarith }
    have hPbot_BPP : Pbot ∈ PromiseBPP encBits :=
      mem_PromiseBPP_of_probGap hisBot_ppt (by norm_num)
    obtain ⟨fL, hfL_poly, hfL_solves⟩ := mem_PromiseP_iff.mp
      (PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE hE encBits hPbot_BPP)
    let L : Set (List Bool) := {x | fL x = true}
    have hL_BPP : PromiseProblem.ofSet L ∈ PromiseBPP encBits :=
      ofSet_mem_PromiseBPP_of_polyTime hfL_poly
    obtain ⟨Dec, hDec_ppt, hDec_ev⟩ := theorem_2_5 hL_BPP 5
    obtain ⟨Dec', hDec'_poly, hDec'_spec⟩ :=
      exists_derandomized_decoder_of_E_not_subset_ioSIZE hE hDec_ppt
    obtain ⟨pDec', cDec', _, hpDec'_mono, hDec'_K⟩ :=
      exists_timeBounded_of_computableInPolyTime hDec'_poly
    let t₃ : Polynomial ℕ := t₂ + pDec'
    have h₂₃ : ∀ n, t₂.eval n ≤ t₃.eval n := fun n => by simp [t₃]
    have h₁₃ : ∀ n, t₁.eval n ≤ t₃.eval n := fun n => (h₁₂ n).trans (h₂₃ n)
    have hevt : ∀ᶠ n : ℕ in atTop,
        ((∀ x : List Bool, x.length = n → x ∈ (MINK t₁.eval t₂.eval h₁₂).yes →
            (9 : ℝ) / 10 ≤
              ((ProbComp.eval (H x)) (some true)).toReal + ((ProbComp.eval (H x)) none).toReal) ∧
          (∀ x : List Bool, x.length = n → x ∈ (MINK t₁.eval t₂.eval h₁₂).no →
            (9 : ℝ) / 10 ≤
              ((ProbComp.eval (H x)) (some false)).toReal + ((ProbComp.eval (H x)) none).toReal) ∧
          (((BitString.uniformList n).bind fun x => ProbComp.eval (H x)) none).toReal ≤
            1 / ((q.eval n : ℕ) : ℝ)) ∧
        (IsSparseAt (PromiseProblem.ofSet L) (1 / (n : ℝ) ^ 5) n →
          ∀ x : List Bool, x.length = n → x ∈ (PromiseProblem.ofSet L).yes →
            ∃ y : List Bool, y.length = n - (5 - 3) * Nat.log 2 n ∧
              (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec y)) x).toReal) ∧
        (1 ≤ n ∧ cDec' + 2 ≤ 2 * Nat.log 2 n ∧ 2 * Nat.log 2 n ≤ n) := by
      filter_upwards [hH_ev, hDec_ev, eventually_ge_atTop 1,
        Nat.eventually_le_log (cDec' + 2) Nat.one_lt_two,
        Nat.eventually_add_mul_log_le 0 2 Nat.one_lt_two] with n h1 h2 hn1 hlog1 hlog2
      refine ⟨h1, h2, hn1, by omega, by omega⟩
    rw [Filter.eventually_atTop] at hevt
    obtain ⟨N₀, hN₀⟩ := hevt
    obtain ⟨tbl, htbl_poly, htbl_spec⟩ :=
      exists_finite_table_polyTime N₀ (fun x => x ∈ (MINK t₁.eval t₃.eval h₁₃).yes)
    let A : List Bool → ProbComp Bool := fun x =>
      if x.length < N₀ then pure (tbl x)
      else if fL x then pure true
      else (fun o => o.getD false) <$> H x
    have hA_ppt : IsPPTOn encBits encBool A := by
      have hcond : ComputableInPolyTime (fun x : List Bool => decide (x.length < N₀))
          encBits encBool :=
        ComputableInPolyTime.unary_lt' ComputableInPolyTime.length_bits (.const N₀)
      have hget : ComputableInPolyTime (fun o : Option Bool => o.getD false)
          (encOption encBool) encBool :=
        ComputableInPolyTime.optionGetDWithInput .id' (.const false)
      have hbranch : IsPPTOn encBits encBool
          (fun x => if fL x then pure true else (fun o => o.getD false) <$> H x) :=
        IsPPTOn.cond hfL_poly (ComputableInPolyTime.const true).isPPTOn (hH_ppt.map hget)
      exact IsPPTOn.ite hcond htbl_poly.isPPTOn hbranch
    have hA_BPP : MINK t₁.eval t₃.eval h₁₃ ∈ PromiseBPP encBits := by
      rw [mem_PromiseBPP_iff_exists_isPPTOn]
      refine ⟨A, hA_ppt, ?_, ?_⟩
      · intro x hx
        by_cases hlt : x.length < N₀
        · have htbl : tbl x = true := (htbl_spec x hlt).mpr hx
          change (2 : ℝ) / 3 ≤ ((ProbComp.eval (A x)) true).toReal
          simp only [A, hlt, ↓reduceIte, htbl, ProbComp.eval_pure, PMF.pure_apply_self,
            ENNReal.toReal_one]
          norm_num
        · have hge : N₀ ≤ x.length := by omega
          obtain ⟨⟨hH_yes, _, _⟩, _, _, _, _⟩ := hN₀ x.length hge
          by_cases hf : fL x = true
          · change (2 : ℝ) / 3 ≤ ((ProbComp.eval (A x)) true).toReal
            simp only [A, hlt, hf, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply_self,
              ENNReal.toReal_one]
            norm_num
          · have hnot_yes : x ∉ Pbot.yes := fun hy => hf (hfL_solves.1 x hy)
            have hbot_lt : ((ProbComp.eval (H x)) none).toReal < (1 : ℝ) / 10 := by
              rw [← hisBot_eq]
              simpa [Pbot] using hnot_yes
            have hsum_ge := hH_yes x rfl hx
            have htrue_eq : ((ProbComp.eval (A x)) true).toReal =
                ((ProbComp.eval (H x)) (some true)).toReal := by
              simp only [A, hlt, hf, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_map]
              congr 1
              rw [PMF.map_apply, tsum_eq_single (some true)]
              · simp
              · intro o ho
                rcases o with _ | b
                · simp
                · cases b
                  · simp
                  · exact absurd rfl ho
            change (2 : ℝ) / 3 ≤ ((ProbComp.eval (A x)) true).toReal
            rw [htrue_eq]
            linarith
      · intro x hx
        by_cases hlt : x.length < N₀
        · have hnot : x ∉ (MINK t₁.eval t₃.eval h₁₃).yes :=
            Set.disjoint_right.mp (MINK t₁.eval t₃.eval h₁₃).disjoint hx
          have htbl : tbl x = false := by
            cases ht : tbl x with
            | false => rfl
            | true => exact absurd ((htbl_spec x hlt).mp ht) hnot
          change (2 : ℝ) / 3 ≤ ((ProbComp.eval (Bool.not <$> A x)) true).toReal
          rw [ProbComp.eval_map]
          simp only [A, hlt, ↓reduceIte, htbl, ProbComp.eval_pure]
          rw [PMF.map_apply, tsum_eq_single false]
          · simp only [Bool.not_false, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one]
            norm_num
          · intro b hb; cases b <;> simp_all
        · have hge : N₀ ≤ x.length := by omega
          obtain ⟨⟨_, hH_no, hH_bot⟩, hDec_n, hn1, hlog1, hlog2⟩ := hN₀ x.length hge
          have hf_false : fL x = false := by
            by_contra hne
            have hft : fL x = true := by cases hf : fL x <;> simp_all
            have hsparse :
                IsSparseAt (PromiseProblem.ofSet L) (1 / (x.length : ℝ) ^ 5) x.length := by
              rw [isSparseAt_ofSet_eq]
              classical
              let F : Finset (BitString x.length) :=
                Finset.univ.filter fun u : BitString x.length => List.ofFn u ∈ L
              have hbind_eq :
                  (((BitString.uniformList x.length).bind fun u =>
                      ProbComp.eval (H u)) none).toReal =
                    (∑ u : BitString x.length, ((ProbComp.eval (H (List.ofFn u))) none).toReal) /
                      (2 : ℝ) ^ x.length := by
                have hpmf :
                    ((BitString.uniformList x.length).bind fun u => ProbComp.eval (H u)) none =
                    (∑ u : BitString x.length, (ProbComp.eval (H (List.ofFn u))) none) /
                      ((2 : ℝ≥0∞) ^ x.length) := by
                  simp only [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype,
                    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
                    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Function.comp_def,
                    ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
                rw [hpmf, ENNReal.toReal_div, ENNReal.toReal_sum
                  (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_pow, ENNReal.toReal_ofNat]
              have hmarkov : (1 / 20 : ℝ) * (F.card : ℝ) ≤
                  ∑ u : BitString x.length, ((ProbComp.eval (H (List.ofFn u))) none).toReal := by
                calc (1 / 20 : ℝ) * (F.card : ℝ)
                    = ∑ _u ∈ F, (1 / 20 : ℝ) := by simp [mul_comm]
                  _ ≤ ∑ u ∈ F, ((ProbComp.eval (H (List.ofFn u))) none).toReal := by
                      refine Finset.sum_le_sum fun u hu => ?_
                      have huL : fL (List.ofFn u) = true := (Finset.mem_filter.mp hu).2
                      have hnot_no : List.ofFn u ∉ Pbot.no := fun hno => by
                        have := hfL_solves.2 (List.ofFn u) hno
                        simp [huL] at this
                      have hgt :
                          (1 : ℝ) / 20 < ((ProbComp.eval (H (List.ofFn u))) none).toReal := by
                        rw [← hisBot_eq]
                        simpa [Pbot] using hnot_no
                      exact hgt.le
                  _ ≤ ∑ u : BitString x.length,
                        ((ProbComp.eval (H (List.ofFn u))) none).toReal :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              have hdiv20 : (1 / 20 : ℝ) * ((F.card : ℝ) / (2 : ℝ) ^ x.length) ≤
                  1 / ((q.eval x.length : ℕ) : ℝ) := by
                have h1 : (1 / 20 : ℝ) * ((F.card : ℝ) / (2 : ℝ) ^ x.length) =
                    ((1 / 20 : ℝ) * (F.card : ℝ)) / (2 : ℝ) ^ x.length := by ring
                rw [h1]
                exact (div_le_div_of_nonneg_right hmarkov (by positivity)).trans
                  (hbind_eq ▸ hH_bot)
              have hq_val : ((q.eval x.length : ℕ) : ℝ) = 20 * ((x.length : ℝ) + 1) ^ 5 := by
                simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                  Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
                push_cast
                ring
              rw [hq_val] at hdiv20
              have hle1 : (F.card : ℝ) / (2 : ℝ) ^ x.length ≤ 1 / ((x.length : ℝ) + 1) ^ 5 := by
                have hsplit : 1 / (20 * ((x.length : ℝ) + 1) ^ 5) =
                    (1 / 20 : ℝ) * (1 / ((x.length : ℝ) + 1) ^ 5) := by field_simp
                rw [hsplit] at hdiv20
                linarith
              have hx_pos : (0 : ℝ) < (x.length : ℝ) := by exact_mod_cast hn1
              have hle2 : (1 : ℝ) / ((x.length : ℝ) + 1) ^ 5 ≤ 1 / (x.length : ℝ) ^ 5 :=
                one_div_le_one_div_of_le (pow_pos hx_pos 5)
                  (pow_le_pow_left₀ hx_pos.le (by linarith) 5)
              convert hle1.trans hle2 using 3
              congr 1; ext u; simp [F]
            have hxL : x ∈ (PromiseProblem.ofSet L).yes := hft
            obtain ⟨y, hy_len, hy_prob⟩ := hDec_n hsparse x rfl hxL
            have hdec'_eq : Dec' y = x := hDec'_spec y x hy_prob
            have hy_le : y.length ≤ x.length := by omega
            have hstep : pDec'.eval y.length ≤ t₃.eval x.length :=
              (hpDec'_mono hy_le).trans (by simp [t₃])
            have hK : timeBounded t₃.eval x ≤ (y.length + cDec' : ℕ) := by
              simpa [hdec'_eq] using hDec'_K (t := t₃.eval) y (by simpa [hdec'_eq] using hstep)
            have hno_ineq : (x.length : ℕ∞) ≤ timeBounded t₃.eval x + 1 := hx
            have hcomb : (x.length : ℕ∞) ≤ ((y.length + cDec' + 1 : ℕ) : ℕ∞) := by
              calc (x.length : ℕ∞)
                  ≤ timeBounded t₃.eval x + 1 := hno_ineq
                _ ≤ (y.length + cDec' : ℕ) + 1 := add_le_add hK le_rfl
                _ = ((y.length + cDec' + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            have hnat : x.length ≤ y.length + cDec' + 1 := by exact_mod_cast hcomb
            omega
          have hx_no2 : x ∈ (MINK t₁.eval t₂.eval h₁₂).no := by
            have hanti : timeBounded t₃.eval x ≤ timeBounded t₂.eval x :=
              timeBounded_anti h₂₃ x
            have hno_ineq : (x.length : ℕ∞) ≤ timeBounded t₃.eval x + 1 := hx
            exact hno_ineq.trans (add_le_add hanti le_rfl)
          have hsum_ge := hH_no x rfl hx_no2
          have hfalse_eq : ((ProbComp.eval (Bool.not <$> A x)) true).toReal =
              ((ProbComp.eval (H x)) (some false)).toReal +
                ((ProbComp.eval (H x)) none).toReal := by
            rw [ProbComp.eval_map]
            simp only [A, hlt, hf_false, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_map,
              PMF.map_comp]
            rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
            congr 1
            rw [PMF.map_apply, tsum_fintype]
            have huniv : (Finset.univ : Finset (Option Bool)) =
                {none, some false, some true} := by decide
            rw [huniv]
            simp
            ring
          change (2 : ℝ) / 3 ≤ ((ProbComp.eval (Bool.not <$> A x)) true).toReal
          rw [hfalse_eq]
          linarith
    exact hNotBPP t₁ t₃ ht₁ h₁₃ hA_BPP
  · intro hNotAvg t₁ t₂ ht₁ h₁₂ hBPP
    exact hNotAvg t₁ t₂ ht₁ h₁₂ (PromiseBPP_subset_AvgBPP hBPP)

end Papers.lipics_itcs_2026_97
