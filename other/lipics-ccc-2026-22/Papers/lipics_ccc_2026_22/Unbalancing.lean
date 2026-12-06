module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_22.Defs
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Kumar–Volk Unbalancing and Observation 13 (Section 2)

This module formalizes Observation 13 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
including a self-contained proof of the Alon–Kumar–Volk unbalancing theorem under standard Lean
axioms via the polynomial method over `ZMod p` and hypergeometric concentration.

## Main results

* `observation13_boundary_counterexample`: witnesses that at the literal boundary `|S| = 2k`
  stated in `paper.md` line 270, a single set (`m = 1`) suffices for every partition `f`.
* `observation13_literal_false`: formal refutation of the literal `2k ≤ |S_i| ≤ n - 2k` claim
  `m ≥ c · n / k` in Observation 13.
* `alon_kumar_volk_unbalancing`: for even `n ≥ 400`, `k ≤ n / 5`, and `l ∈ [19n/40, 21n/40]`,
  every `k`-balancing family of `l`-sets over `Fin n` has size at least `n / (20000 (k + 1))`.
* `observation13_balanced_chain_lower_bound`: every `k`-balanced-chain set system over `Fin n`
  (even `n ≥ 400`, `k ≤ n / 5`) has size at least `n² / (800000 (k + 1))` (`Ω(n²/k)`).
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial

/-- Half-open interval `{x : Fin n | a ≤ x.val ∧ x.val < b}`. -/
private def icoFinset' (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b

private theorem card_icoFinset' {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (icoFinset' n a b).card = b - a := by
  rw [← Finset.card_fin (b - a)]
  refine Finset.card_bij
    (fun x hx => ⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hv : x₁.val - a = x₂.val - a := congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun y _ => ⟨⟨a + y.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; omega⟩, by ext; simp⟩)

/-- **Boundary counterexample for Observation 13** (`paper.md` line 270): at the literal boundary
`|S| = 2k` of `2k ≤ |S| ≤ n - 2k`, a single set `S` (`m = 1`) satisfies `|f(S)| ≤ 2k` for every
partition `f`, so `m ≥ Ω(n/k)` requires strict interior bounds (`2k < |S| < n - 2k`). -/
theorem observation13_boundary_counterexample {n k : ℕ} (hk : 2 * k ≤ n) :
    ∃ S : Finset (Fin n), S.card = 2 * k ∧ ∀ f : Fin n → Bool, (partSum f S).natAbs ≤ 2 * k := by
  have hc : (icoFinset' n 0 (2 * k)).card = 2 * k := by
    simpa using card_icoFinset' (n := n) (Nat.zero_le _) hk
  exact ⟨icoFinset' n 0 (2 * k), hc, fun f => (partSum_abs_le_card f _).trans_eq hc⟩

/-- **Formal refutation of the literal boundary claim in Observation 13** (`paper.md` line 270):
for any constant `c > 0`, taking `k = 1` and for any threshold `N₀` choosing a sufficiently
large even `n ≥ N₀` with `5k ≤ n` yields a nonempty singleton family `{S}` (`m = 1`) satisfying
`2k ≤ |S| ≤ n - 2k` and `|f(S)| ≤ 2k` for every partition `f`, contradicting `m ≥ c · n / k`. -/
theorem observation13_literal_false :
    ¬ ∃ (c : ℝ), 0 < c ∧
      ∀ (k : ℕ), 1 ≤ k → ∃ (N₀ : ℕ),
        ∀ (n : ℕ), N₀ ≤ n → Even n → 5 * k ≤ n →
          ∀ (ℱ : Finset (Finset (Fin n))), ℱ.Nonempty →
            (∀ S ∈ ℱ, 2 * k ≤ S.card ∧ S.card ≤ n - 2 * k) →
            (∀ f : Fin n → Bool, IsBalanced f → ∃ S ∈ ℱ, (partSum f S).natAbs ≤ 2 * k) →
            c * (n : ℝ) / (k : ℝ) ≤ (ℱ.card : ℝ) := by
  rintro ⟨c, hc, hmain⟩
  obtain ⟨N₀, hN₀⟩ := hmain 1 le_rfl
  let m : ℕ := max (max N₀ 3) (Nat.ceil (1 / c) + 1)
  let n : ℕ := 2 * m
  obtain ⟨S, hScard, hSbal⟩ := observation13_boundary_counterexample (n := n) (k := 1) (by omega)
  have h1 : c * (n : ℝ) / ((1 : ℕ) : ℝ) ≤ (({S} : Finset (Finset (Fin n))).card : ℝ) := by
    refine hN₀ n (by omega) ⟨m, by omega⟩ (by omega) {S} (Finset.singleton_nonempty S)
      (fun T hT => ?_) (fun f _ => ⟨S, Finset.mem_singleton_self S, hSbal f⟩)
    rw [Finset.mem_singleton.mp hT, hScard]
    omega
  have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
  have hm_ge : 1 / c + 1 ≤ (m : ℝ) := by
    have : (Nat.ceil (1 / c) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (max N₀ 3) _
    linarith
  have hn_ge : 2 / c + 2 ≤ (n : ℝ) := by
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by simp [n]
    have h2c : 2 / c = 2 * (1 / c) := by ring
    linarith
  have hcn : 2 + 2 * c ≤ c * (n : ℝ) := by
    have : c * (2 / c + 2) ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge hc.le
    have hmul : c * (2 / c + 2) = 2 + 2 * c := by field_simp
    linarith
  simp only [Finset.card_singleton, Nat.cast_one, div_one] at h1
  linarith

private theorem totalDegree_prod_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (d : ℕ) (hd : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hd a (Finset.mem_insert_self a s))
        (ih fun i hi => hd i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · rw [MvPolynomial.totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at h
    have : (MvPolynomial.X i : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    simp [this]

/-- Any polynomial over a field vanishing on all of `{0, 1}ⁿ` except a single point `x₀ ∈ {0, 1}ⁿ`
has total degree at least `n`. -/
private theorem indicator_poly_totalDegree_ge {F : Type*} [Field F] {n : ℕ}
    {H : MvPolynomial (Fin n) F} {x₀ : Fin n → F}
    (hx₀ : ∀ i, x₀ i = 0 ∨ x₀ i = 1)
    (hne : MvPolynomial.eval x₀ H ≠ 0)
    (hvan : ∀ x : Fin n → F, (∀ i, x i = 0 ∨ x i = 1) → x ≠ x₀ → MvPolynomial.eval x H = 0) :
    n ≤ H.totalDegree := by
  classical
  by_contra hlt
  push Not at hlt
  let c : F := MvPolynomial.eval x₀ H
  let P : MvPolynomial (Fin n) F :=
    ∏ i : Fin n, if x₀ i = 1 then MvPolynomial.X i else 1 - MvPolynomial.X i
  let G : MvPolynomial (Fin n) F := H - MvPolynomial.C c * P
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have ht_deg : t.degree = n := by
    have h1 : t.degree = t.sum fun _ e => e := rfl
    rw [h1, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [t]
  have hP_deg : P.totalDegree ≤ n := by
    calc P.totalDegree ≤ ∑ i : Fin n,
            (if x₀ i = 1 then (MvPolynomial.X i : MvPolynomial (Fin n) F)
              else 1 - MvPolynomial.X i).totalDegree :=
          totalDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact totalDegree_X_le_one i
          · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
              (by simp) (totalDegree_X_le_one i))
      _ = n := by simp
  -- Compute coefficient of `t` in `P` by induction on a finset `s : Finset (Fin n)`.
  have hP_coeff_aux : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (if x₀ i = 1 then (MvPolynomial.X i : MvPolynomial (Fin n) F)
        else 1 - MvPolynomial.X i)).coeff (subsetMonomial s) =
      ∏ i ∈ s, (if x₀ i = 1 then (1 : F) else -1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← Finset.singleton_union,
        subsetMonomial_union (Finset.disjoint_singleton_left.mpr ha)]
      have hdeg_s : ∀ m : Fin n →₀ ℕ,
          (∏ i ∈ s, (if x₀ i = 1 then (MvPolynomial.X i : MvPolynomial (Fin n) F)
            else 1 - MvPolynomial.X i)).coeff m ≠ 0 → m a = 0 := by
        intro m hm
        have hsupp : (∏ i ∈ s, (if x₀ i = 1 then (MvPolynomial.X i : MvPolynomial (Fin n) F)
            else 1 - MvPolynomial.X i)) ∈ MvPolynomial.supported F (s : Set (Fin n)) := by
          refine Subalgebra.prod_mem _ fun i hi => ?_
          split_ifs
          · rw [MvPolynomial.supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
          · refine Subalgebra.sub_mem _ (Subalgebra.one_mem _) ?_
            rw [MvPolynomial.supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
        by_contra hma
        exact ha (MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support a).mpr
            ⟨m, MvPolynomial.mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hma⟩)))
      have hsing : subsetMonomial {a} = Finsupp.single a 1 := subsetMonomial_singleton a
      have ha_zero : subsetMonomial s a = 0 := by simp [subsetMonomial_apply, ha]
      have hmem : a ∈ (Finsupp.single a 1 + subsetMonomial s).support :=
        Finsupp.mem_support_iff.mpr (by simp)
      split_ifs with hxa
      · rw [hsing, MvPolynomial.coeff_X_mul']
        simp only [hmem, ↓reduceIte, add_tsub_cancel_left, ih, one_mul]
      · rw [sub_mul, one_mul, MvPolynomial.coeff_sub, hsing, MvPolynomial.coeff_X_mul']
        simp only [hmem, ↓reduceIte, add_tsub_cancel_left, ih]
        have h0 : (∏ i ∈ s, (if x₀ i = 1 then (MvPolynomial.X i : MvPolynomial (Fin n) F)
            else 1 - MvPolynomial.X i)).coeff (Finsupp.single a 1 + subsetMonomial s) = 0 := by
          by_contra hnz
          have := hdeg_s _ hnz
          simp [ha_zero] at this
        rw [h0, zero_sub, neg_one_mul]
  have ht_eq : subsetMonomial (Finset.univ : Finset (Fin n)) = t := by
    ext i; simp [subsetMonomial_apply, t]
  have hP_coeff : P.coeff t ≠ 0 := by
    rw [← ht_eq, hP_coeff_aux]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs <;> norm_num
  have hH_coeff : H.coeff t = 0 := by
    by_contra hnz
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
    have : ∑ i : Fin n, t i = n := by simp [t]
    omega
  have hG_coeff : G.coeff t ≠ 0 := by
    simp only [G, MvPolynomial.coeff_sub, hH_coeff, zero_sub, MvPolynomial.coeff_C_mul, neg_ne_zero]
    exact mul_ne_zero hne hP_coeff
  have hG_deg : G.totalDegree = t.degree := by
    refine le_antisymm ?_ ?_
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) ?_)
      have hCP : (MvPolynomial.C c * P).totalDegree ≤ P.totalDegree :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      omega
    · have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hG_coeff)
      exact hle
  let S : Fin n → Finset F := fun _ => {0, 1}
  have hScard : ∀ i, t i < (S i).card := by
    intro i
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    simp [t, S, Finset.card_pair h01]
  obtain ⟨x, hxS, hxG⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero G t hG_coeff hG_deg S hScard
  have hx01 : ∀ i, x i = 0 ∨ x i = 1 := fun i => by simpa [S] using hxS i
  apply hxG
  simp only [G, map_sub, map_mul, MvPolynomial.eval_C, P, map_prod]
  by_cases heq : x = x₀
  · subst heq
    have hprod : ∏ i : Fin n, MvPolynomial.eval x (if x i = 1 then MvPolynomial.X i
        else 1 - MvPolynomial.X i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rcases hx01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hprod, mul_one, sub_self]
  · rw [hvan x hx01 heq, zero_sub, neg_eq_zero]
    have hex_ne : ∃ i : Fin n, x i ≠ x₀ i := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hprod0 : ∏ i : Fin n, MvPolynomial.eval x (if x₀ i = 1 then MvPolynomial.X i
        else 1 - MvPolynomial.X i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rcases hx₀ i₀ with h0 | h1 <;> rcases hx01 i₀ with h0' | h1'
      · exact absurd (h0'.trans h0.symm) hi₀
      · simp [h0, h1']
      · simp [h1, h0']
      · exact absurd (h1'.trans h1.symm) hi₀
    rw [hprod0, mul_zero]

private theorem alon_kumar_volk_poly_step {n k l p r t : ℕ}
    (hn : 400 ≤ n) (hn2r : n = 2 * r) (hk : k ≤ n / 5)
    (hl1 : 19 * n / 40 ≤ l) (hl2 : l ≤ 21 * n / 40)
    (hp_prime : p.Prime) (hp_gt_n4 : n < 4 * p) (hp_le_r : p ≤ r) (ht : t = r - p)
    {ℱ : Finset (Finset (Fin n))} (hcard : ∀ S ∈ ℱ, S.card = l)
    (hbal : ∀ f : Fin n → Bool, IsBalanced f → ∃ S ∈ ℱ, (partSum f S).natAbs ≤ k)
    {T B : Finset (Fin n)} (hT_card : T.card = t) (hB_card : B.card = t + 1)
    (hTB_disj : Disjoint T B)
    (hgood : ∀ S ∈ ℱ, |((S ∩ T).card : ℝ) - (l : ℝ) * t / n| ≤ (n : ℝ) / 100) :
    p ≤ ℱ.card * (k + 1) := by
  classical
  have : Fact p.Prime := ⟨hp_prime⟩
  let Iset : Finset ℕ := (Finset.range (l + 1)).filter fun c => (2 * (c : ℤ) - (l : ℤ)).natAbs ≤ k
  have hIset_card : Iset.card ≤ k + 1 := by
    have hsub : Iset ⊆ Finset.Icc ((l - k + 1) / 2) ((l + k) / 2) := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  let sumAll : MvPolynomial (Fin n) (ZMod p) := ∑ j : Fin n, MvPolynomial.X j
  let P1 : MvPolynomial (Fin n) (ZMod p) :=
    1 - (sumAll - MvPolynomial.C (r : ZMod p)) ^ (p - 1)
  let P2 : MvPolynomial (Fin n) (ZMod p) := ∏ j ∈ T, MvPolynomial.X j
  let P3 : MvPolynomial (Fin n) (ZMod p) :=
    ∏ j ∈ B, ((1 : MvPolynomial (Fin n) (ZMod p)) - MvPolynomial.X j)
  let P4 : MvPolynomial (Fin n) (ZMod p) :=
    ∏ S ∈ ℱ, ∏ c ∈ Iset, ((∑ j ∈ S, MvPolynomial.X j) - MvPolynomial.C (c : ZMod p))
  let H : MvPolynomial (Fin n) (ZMod p) := P1 * P2 * P3 * P4
  let x₀ : Fin n → ZMod p := fun j => if j ∈ T then 1 else 0
  have hx₀ : ∀ j, x₀ j = 0 ∨ x₀ j = 1 := fun j => by
    simp only [x₀]; split_ifs <;> simp
  have hH_x₀ : MvPolynomial.eval x₀ H ≠ 0 := by
    simp only [H, P1, P2, P3, P4, map_mul, map_sub, map_one, map_pow, map_prod, map_sum,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sumAll]
    have hsum_x₀ : (∑ j : Fin n, x₀ j) - (r : ZMod p) = 0 := by
      have hs : ∑ j : Fin n, x₀ j = (T.card : ZMod p) := by simp [x₀]
      rw [hs, hT_card]
      have htr : (t : ZMod p) - (r : ZMod p) = -((p : ZMod p)) := by
        have htp : (t : ℤ) - (r : ℤ) = -(p : ℤ) := by omega
        have := congrArg (Int.cast (R := ZMod p)) htp
        simpa using this
      rw [htr, ZMod.natCast_self, neg_zero]
    have h1 : (1 : ZMod p) - ((∑ j : Fin n, x₀ j) - (r : ZMod p)) ^ (p - 1) = 1 := by
      rw [hsum_x₀, zero_pow (by have := hp_prime.two_le; omega), sub_zero]
    have h2 : ∏ j ∈ T, x₀ j = 1 := Finset.prod_eq_one fun j hj => by
      simp only [x₀, hj, ↓reduceIte]
    have h3 : ∏ j ∈ B, ((1 : ZMod p) - x₀ j) = 1 := Finset.prod_eq_one fun j hj => by
      have hnot : j ∉ T := Finset.disjoint_right.mp hTB_disj hj
      simp only [x₀, hnot, ↓reduceIte, sub_zero]
    rw [h1, h2, h3, mul_one, mul_one, one_mul]
    refine Finset.prod_ne_zero_iff.mpr fun S hS => Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    have hST : ∑ j ∈ S, x₀ j = ((S ∩ T).card : ZMod p) := by simp [x₀]
    rw [hST]
    have hgoodS := hgood S hS
    have hc_bounds := (Finset.mem_filter.mp hc).2
    have hlt_c : (S ∩ T).card < c := by
      have h1 : ((S ∩ T).card : ℝ) ≤ (l : ℝ) * t / n + (n : ℝ) / 100 := by
        linarith [(abs_le.mp hgoodS).2]
      have h2 : ((l : ℝ) - k) / 2 ≤ (c : ℝ) := by
        have : (l : ℤ) - k ≤ 2 * (c : ℤ) := by omega
        have : (l : ℝ) - k ≤ 2 * (c : ℝ) := by exact_mod_cast this
        linarith
      have htr_real : (t : ℝ) = (n : ℝ) / 2 - (p : ℝ) := by
        have : (2 * t : ℕ) + 2 * p = n := by omega
        have : 2 * (t : ℝ) + 2 * (p : ℝ) = (n : ℝ) := by exact_mod_cast this
        linarith
      have hp_real : (n : ℝ) / 4 < (p : ℝ) := by
        have : (n : ℝ) < 4 * (p : ℝ) := by exact_mod_cast hp_gt_n4
        linarith
      have hl_lo : 19 * (n : ℝ) / 40 - 1 ≤ (l : ℝ) := by
        have hnat : 19 * n ≤ 40 * l + 39 := by omega
        have hreal : 19 * (n : ℝ) ≤ 40 * (l : ℝ) + 39 := by exact_mod_cast hnat
        linarith
      have hk_hi : (k : ℝ) ≤ (n : ℝ) / 5 := by
        have : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ n)
        linarith
      have hn_real : (400 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiff : (l : ℝ) * t / n = (l : ℝ) / 2 - (l : ℝ) * p / n := by
        rw [htr_real]; field_simp
      have hlp : (l : ℝ) * p / n > (19 * (n : ℝ) / 40 - 1) * ((n : ℝ) / 4) / n := by
        refine div_lt_div_of_pos_right ?_ (by linarith)
        calc (19 * (n : ℝ) / 40 - 1) * ((n : ℝ) / 4)
            ≤ (l : ℝ) * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_right hl_lo (by linarith)
          _ < (l : ℝ) * (p : ℝ) := mul_lt_mul_of_pos_left hp_real (by linarith)
      have hlp2 : (19 * (n : ℝ) / 40 - 1) * ((n : ℝ) / 4) / n = 19 * (n : ℝ) / 160 - 1 / 4 := by
        field_simp; ring
      have : ((S ∩ T).card : ℝ) < (c : ℝ) := by linarith
      exact_mod_cast this
    have hc_lt_add : c < (S ∩ T).card + p := by
      have h1 : (l : ℝ) * t / n - (n : ℝ) / 100 ≤ ((S ∩ T).card : ℝ) := by
        linarith [(abs_le.mp hgoodS).1]
      have h2 : (c : ℝ) ≤ ((l : ℝ) + k) / 2 := by
        have : 2 * (c : ℤ) ≤ (l : ℤ) + k := by omega
        have : 2 * (c : ℝ) ≤ (l : ℝ) + k := by exact_mod_cast this
        linarith
      have htr_real : (t : ℝ) = (n : ℝ) / 2 - (p : ℝ) := by
        have : (2 * t : ℕ) + 2 * p = n := by omega
        have : 2 * (t : ℝ) + 2 * (p : ℝ) = (n : ℝ) := by exact_mod_cast this
        linarith
      have hp_real : (n : ℝ) / 4 < (p : ℝ) := by
        have : (n : ℝ) < 4 * (p : ℝ) := by exact_mod_cast hp_gt_n4
        linarith
      have hl_hi : (l : ℝ) ≤ 21 * (n : ℝ) / 40 := by
        have : 40 * (l : ℝ) ≤ 21 * (n : ℝ) := by exact_mod_cast (by omega : 40 * l ≤ 21 * n)
        linarith
      have hk_hi : (k : ℝ) ≤ (n : ℝ) / 5 := by
        have : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ n)
        linarith
      have hn_real : (400 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiff : (l : ℝ) * t / n = (l : ℝ) / 2 - (l : ℝ) * p / n := by
        rw [htr_real]; field_simp
      have h1ml : (p : ℝ) * (19 / 40) ≤ (p : ℝ) * (1 - (l : ℝ) / n) := by
        have hln : (l : ℝ) / n ≤ 21 / 40 := by rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg p)
      have hrew : (p : ℝ) - (l : ℝ) * p / n = (p : ℝ) * (1 - (l : ℝ) / n) := by field_simp
      have : (c : ℝ) < ((S ∩ T).card : ℝ) + (p : ℝ) := by linarith
      exact_mod_cast this
    intro heq
    have hdvd : p ∣ c - (S ∩ T).card := by
      have h0 : ((c - (S ∩ T).card : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt_c)]
        exact sub_eq_zero.mpr (sub_eq_zero.mp heq).symm
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hpos_diff : 0 < c - (S ∩ T).card := by omega
    have hle_p := Nat.le_of_dvd hpos_diff hdvd
    omega
  have hH_van : ∀ x : Fin n → ZMod p, (∀ j, x j = 0 ∨ x j = 1) → x ≠ x₀ →
      MvPolynomial.eval x H = 0 := by
    intro x hx01 hne
    let A : Finset (Fin n) := Finset.univ.filter fun j => x j = 1
    have hsum_x : ∑ j : Fin n, x j = (A.card : ZMod p) := by
      have h1 : ∀ j : Fin n, x j = if j ∈ A then 1 else 0 := fun j => by
        rcases hx01 j with h0 | h1
        · have : j ∉ A := by simp [A, h0]
          simp [this, h0]
        · have : j ∈ A := by simp [A, h1]
          simp [this, h1]
      rw [Finset.sum_congr rfl fun j _ => h1 j]
      simp
    by_cases hmod : ((A.card : ZMod p) - (r : ZMod p)) = 0
    · have hcases : A.card = t ∨ A.card = r ∨ A.card = r + p := by
        have h1 : (((A.card : ℤ) - (r : ℤ) : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact hmod
        have hdvd : (p : ℤ) ∣ (A.card : ℤ) - (r : ℤ) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
        obtain ⟨q, hq⟩ := hdvd
        have hA_le : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
        have hq_range : q = -1 ∨ q = 0 ∨ q = 1 := by
          have hp_pos : (0 : ℤ) < p := by omega
          have h1' : (p : ℤ) * (-2) < (p : ℤ) * q := by omega
          have h2' : (p : ℤ) * q < (p : ℤ) * 2 := by omega
          have hq1 : -2 < q := Int.lt_of_mul_lt_mul_left h1' (le_of_lt hp_pos)
          have hq2 : q < 2 := Int.lt_of_mul_lt_mul_left h2' (le_of_lt hp_pos)
          omega
        rcases hq_range with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> omega
      simp only [H, P1, P2, P3, P4, map_mul, map_sub, map_one, map_pow, map_prod, map_sum,
        MvPolynomial.eval_X, MvPolynomial.eval_C, sumAll]
      rcases hcases with hAt | hAr | hArp
      · have hTA : ¬ T ⊆ A := by
          intro hsub
          have hEq : T = A := Finset.eq_of_subset_of_card_le hsub (by omega)
          apply hne; funext j
          rcases hx01 j with h0 | h1
          · have : j ∉ T := by rw [hEq]; simp [A, h0]
            simp [x₀, this, h0]
          · have : j ∈ T := by rw [hEq]; simp [A, h1]
            simp [x₀, this, h1]
        rw [Finset.not_subset] at hTA
        obtain ⟨j₀, hj₀T, hj₀A⟩ := hTA
        have hxj₀ : x j₀ = 0 := by
          rcases hx01 j₀ with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h1⟩) hj₀A
        have hprod0 : ∏ j ∈ T, x j = 0 := Finset.prod_eq_zero hj₀T hxj₀
        rw [hprod0, mul_zero, zero_mul, zero_mul]
      · let f : Fin n → Bool := fun j => decide (j ∈ A)
        have hf_bal : IsBalanced f := by
          rw [isBalanced_iff_card_filter, Fintype.card_fin]
          have hfilt : (Finset.univ.filter fun j : Fin n => f j = true) = A := by
            ext j; simp [f]
          rw [hfilt, hAr]; omega
        obtain ⟨S, hS_mem, hS_bal⟩ := hbal f hf_bal
        set c := (S ∩ A).card
        have hc_mem : c ∈ Iset := by
          rw [Finset.mem_filter, Finset.mem_range]
          have hc_le : c ≤ l :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard S hS_mem)
          refine ⟨by omega, ?_⟩
          have hps := partSum_eq_two_mul_filter_sub_card f S
          have hfilt : (S.filter fun j => f j = true) = S ∩ A := by ext j; simp [f]
          rw [hfilt, hcard S hS_mem] at hps
          rwa [← hps]
        have hS_sum : ∑ j ∈ S, x j = (c : ZMod p) := by
          have h1 : ∀ j ∈ S, x j = if j ∈ A then 1 else 0 := fun j _ => by
            rcases hx01 j with h0 | h1
            · have : j ∉ A := by simp [A, h0]
              simp [this, h0]
            · have : j ∈ A := by simp [A, h1]
              simp [this, h1]
          rw [Finset.sum_congr rfl h1]
          simp [c]
        have hprod0 : ∏ S' ∈ ℱ, ∏ c' ∈ Iset, ((∑ j ∈ S', x j) - (c' : ZMod p)) = 0 :=
          Finset.prod_eq_zero hS_mem (Finset.prod_eq_zero hc_mem (by rw [hS_sum, sub_self]))
        rw [hprod0, mul_zero]
      · have hBA : (B ∩ A).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint B A := Finset.disjoint_iff_inter_eq_empty.mpr hemp
          have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
            ((Finset.card_le_univ (B ∪ A)).trans_eq (Fintype.card_fin n))
          omega
        obtain ⟨j₀, hj₀⟩ := hBA
        rw [Finset.mem_inter] at hj₀
        have hxj₀ : x j₀ = 1 := (Finset.mem_filter.mp hj₀.2).2
        have hprod0 : ∏ j ∈ B, ((1 : ZMod p) - x j) = 0 :=
          Finset.prod_eq_zero hj₀.1 (by rw [hxj₀, sub_self])
        rw [hprod0, mul_zero, zero_mul]
    · simp only [H, P1, P2, P3, P4, map_mul, map_sub, map_one, map_pow, map_prod, map_sum,
        MvPolynomial.eval_X, MvPolynomial.eval_C, sumAll]
      rw [hsum_x, ZMod.pow_card_sub_one_eq_one hmod, sub_self, zero_mul, zero_mul, zero_mul]
  have hdeg_ge := indicator_poly_totalDegree_ge hx₀ hH_x₀ hH_van
  have hdeg_sumAll : (sumAll - MvPolynomial.C (r : ZMod p)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    exact totalDegree_sum_le _ _ 1 fun j _ => totalDegree_X_le_one j
  have hdeg_1 : P1.totalDegree ≤ p - 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
  have hdeg_2 : P2.totalDegree ≤ t := by
    refine (totalDegree_prod_le T
      (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)))).trans ?_
    refine (Finset.sum_le_sum fun j _ => totalDegree_X_le_one j).trans_eq ?_
    simp [hT_card]
  have hdeg_3 : P3.totalDegree ≤ t + 1 := by
    refine (totalDegree_prod_le B
      (fun j => (1 : MvPolynomial (Fin n) (ZMod p)) - MvPolynomial.X j)).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) (totalDegree_X_le_one j))).trans_eq ?_
    simp [hB_card]
  have hdeg_4 : P4.totalDegree ≤ ℱ.card * (k + 1) := by
    refine (totalDegree_prod_le ℱ (fun S => ∏ c ∈ Iset,
      ((∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p))) -
        MvPolynomial.C (c : ZMod p)))).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => k + 1) fun S _ => ?_).trans_eq (by simp)
    refine (totalDegree_prod_le Iset (fun c =>
      (∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p))) -
        MvPolynomial.C (c : ZMod p))).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun c _ => ?_).trans
      (by simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact hIset_card)
    refine (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    exact totalDegree_sum_le _ _ 1 fun j _ => totalDegree_X_le_one j
  have hdeg_H : H.totalDegree ≤ (p - 1) + t + (t + 1) + ℱ.card * (k + 1) := by
    have h12 : (P1 * P2).totalDegree ≤ P1.totalDegree + P2.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    have h123 : (P1 * P2 * P3).totalDegree ≤ (P1 * P2).totalDegree + P3.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    have h1234 : H.totalDegree ≤ (P1 * P2 * P3).totalDegree + P4.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    omega
  have := hp_prime.two_le; omega

/-- **Alon–Kumar–Volk unbalancing theorem** (`[AlonKumarVolk2020]`, cited in Observation 13):
for even `n ≥ 400`, `k ≤ n / 5`, and `l ∈ [19n/40, 21n/40]`, any `k`-balancing family of `l`-sets
over `Fin n` has size at least `n / (20000 * (k + 1))`. -/
theorem alon_kumar_volk_unbalancing {n k l : ℕ} (heven : Even n) (hn : 400 ≤ n)
    (hk : k ≤ n / 5) (hl1 : 19 * n / 40 ≤ l) (hl2 : l ≤ 21 * n / 40)
    {ℱ : Finset (Finset (Fin n))}
    (hcard : ∀ S ∈ ℱ, S.card = l)
    (hbal : ∀ f : Fin n → Bool, IsBalanced f → ∃ S ∈ ℱ, (partSum f S).natAbs ≤ k) :
    (n : ℝ) / (20000 * ((k : ℝ) + 1)) ≤ (ℱ.card : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  set r := n / 2
  have hn2r : n = 2 * r := by obtain ⟨m, hm⟩ := heven; omega
  have hr_ge : 200 ≤ r := by omega
  -- Step 1: Bertrand's postulate gives a prime `p` with `r / 2 < p ≤ r`.
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) (by omega)
  have hp_le_r : p ≤ r := by omega
  have hp_gt_n4 : n < 4 * p := by omega
  have : Fact p.Prime := ⟨hp_prime⟩
  set t := r - p
  have ht_le_r2 : 2 * t < r := by omega
  -- Step 2: By Chebyshev's inequality on the hypergeometric distribution (`CslibFrontier`),
  -- choose a `t`-subset `T` of `Fin n` with `|#(S ∩ T) - l * t / n| ≤ n / 100` for all `S ∈ ℱ`.
  let U : Finset (Fin n) := Finset.univ
  have hUcard : U.card = n := Finset.card_fin n
  let bad (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    (U.powersetCard t).filter fun T =>
      (n : ℝ) / 100 < |((S ∩ T).card : ℝ) - (l : ℝ) * t / n|
  have hbad_bound : ∀ S ∈ ℱ,
      ((bad S).card : ℝ) ≤ (10000 / (n : ℝ)) * ((U.powersetCard t).card : ℝ) := by
    intro S hS
    have hvar := Cslib.sum_card_inter_sub_sq_le (s := U) (U := S) (ℓ := t) (Finset.subset_univ S)
    rw [hUcard, hcard S hS] at hvar
    have hmarkov : ((bad S).card : ℝ) * ((n : ℝ) ^ 2 / 100) ^ 2 ≤
        ∑ T ∈ U.powersetCard t, ((n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by positivity
      calc ((bad S).card : ℝ) * ((n : ℝ) ^ 2 / 100) ^ 2
          = ∑ _T ∈ bad S, ((n : ℝ) ^ 2 / 100) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ bad S, ((n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t) ^ 2 := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hT' := (Finset.mem_filter.mp hT).2
            have hmul : (n : ℝ) ^ 2 / 100 < |(n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t| := by
              have h1 := mul_lt_mul_of_pos_left hT' hn_pos
              have h2 : (n : ℝ) * |((S ∩ T).card : ℝ) - (l : ℝ) * t / n| =
                  |(n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t| := by
                calc (n : ℝ) * |((S ∩ T).card : ℝ) - (l : ℝ) * t / n|
                    = |(n : ℝ)| * |((S ∩ T).card : ℝ) - (l : ℝ) * t / n| := by
                      rw [abs_of_pos hn_pos]
                  _ = |(n : ℝ) * (((S ∩ T).card : ℝ) - (l : ℝ) * t / n)| := (abs_mul _ _).symm
                  _ = |(n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t| := by
                      congr 1; field_simp
              nlinarith
            nlinarith [sq_abs ((n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t)]
        _ ≤ ∑ T ∈ U.powersetCard t, ((n : ℝ) * ((S ∩ T).card : ℝ) - (l : ℝ) * t) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
    have hlt_le : (l : ℝ) * t ≤ (n : ℝ) ^ 2 := by
      have hl_n : (l : ℝ) ≤ n := by exact_mod_cast (by omega : l ≤ n)
      have ht_n : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
      nlinarith
    have hcomb : ((bad S).card : ℝ) * ((n : ℝ) ^ 2 / 100) ^ 2 ≤
        (n : ℝ) ^ 3 * (n.choose t : ℝ) := by
      calc ((bad S).card : ℝ) * ((n : ℝ) ^ 2 / 100) ^ 2
          ≤ (n : ℝ) * (l : ℝ) * t * (n.choose t : ℝ) := hmarkov.trans hvar
        _ = (n : ℝ) * ((l : ℝ) * t) * (n.choose t : ℝ) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 * (n.choose t : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 * (n.choose t : ℝ) := by ring
    rw [Finset.card_powersetCard, hUcard]
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    have hpow4 : ((n : ℝ) ^ 2 / 100) ^ 2 = (n : ℝ) ^ 4 / 10000 := by ring
    rw [hpow4] at hcomb
    have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h1 : ((bad S).card : ℝ) * (n : ℝ) * (n : ℝ) ^ 3 ≤
        (10000 * (n.choose t : ℝ)) * (n : ℝ) ^ 3 := by nlinarith
    exact le_of_mul_le_mul_right h1 hn3_pos
  have hℱ_small : (ℱ.card : ℝ) < (n : ℝ) / 20000 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    calc (ℱ.card : ℝ) < (n : ℝ) / (20000 * ((k : ℝ) + 1)) := hlt
      _ ≤ (n : ℝ) / 20000 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hunion_lt : ((ℱ.biUnion bad).card : ℝ) < ((U.powersetCard t).card : ℝ) := by
    have hpos : (0 : ℝ) < ((U.powersetCard t).card : ℝ) := by
      rw [Finset.card_powersetCard, hUcard]
      exact_mod_cast Nat.choose_pos (by omega)
    calc ((ℱ.biUnion bad).card : ℝ)
        ≤ ∑ S ∈ ℱ, ((bad S).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ ℱ, (10000 / (n : ℝ)) * ((U.powersetCard t).card : ℝ) :=
          Finset.sum_le_sum hbad_bound
      _ = (ℱ.card : ℝ) * ((10000 / (n : ℝ)) * ((U.powersetCard t).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((n : ℝ) / 20000) * ((10000 / (n : ℝ)) * ((U.powersetCard t).card : ℝ)) := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          exact mul_lt_mul_of_pos_right hℱ_small (mul_pos (div_pos (by norm_num) hn_pos) hpos)
      _ = (1 / 2 : ℝ) * ((U.powersetCard t).card : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          calc (n : ℝ) * 20000⁻¹ * (10000 * (n : ℝ)⁻¹ * ((U.powersetCard t).card : ℝ))
              = ((n : ℝ) * (n : ℝ)⁻¹) * ((10000 * 20000⁻¹) * ((U.powersetCard t).card : ℝ)) := by
                ring
            _ = (1 / 2 : ℝ) * ((U.powersetCard t).card : ℝ) := by
                rw [mul_inv_cancel₀ hn0, one_mul]; norm_num
      _ < ((U.powersetCard t).card : ℝ) := by linarith
  have hexT : ∃ T ∈ U.powersetCard t, T ∉ ℱ.biUnion bad := by
    by_contra hall
    push Not at hall
    have hle : (U.powersetCard t).card ≤ (ℱ.biUnion bad).card := Finset.card_le_card hall
    have : ((U.powersetCard t).card : ℝ) ≤ ((ℱ.biUnion bad).card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨T, hT_mem, hT_good⟩ := hexT
  have hT_card : T.card = t := (Finset.mem_powersetCard.mp hT_mem).2
  -- Step 3: Pick `B ⊆ Tᶜ` of size `t + 1`.
  have hTc_card : t + 1 ≤ (Tᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, hT_card]; omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hTc_card
  have hTB_disj : Disjoint T B :=
    Finset.disjoint_right.mpr fun x hxB hxT => (Finset.mem_compl.mp (hB_sub hxB)) hxT
  have hgood : ∀ S ∈ ℱ, |((S ∩ T).card : ℝ) - (l : ℝ) * t / n| ≤ (n : ℝ) / 100 := by
    intro S hS
    by_contra hbadS
    push Not at hbadS
    exact hT_good (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hT_mem, hbadS⟩⟩)
  have hp_le_mul : p ≤ ℱ.card * (k + 1) :=
    alon_kumar_volk_poly_step hn hn2r hk hl1 hl2 hp_prime hp_gt_n4 hp_le_r rfl
      hcard hbal hT_card hB_card hTB_disj hgood
  have h1 : (n : ℝ) < 4 * ((ℱ.card : ℝ) * ((k : ℝ) + 1)) := by
    have hnat : n < 4 * (ℱ.card * (k + 1)) := by omega
    exact_mod_cast hnat
  have h2 : (ℱ.card : ℝ) * ((k : ℝ) + 1) < (n : ℝ) / 20000 := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  linarith

/-- **Observation 13**: Every `k`-balanced-chain set system `𝒳` over `Fin n` (even `n ≥ 400`,
`k ≤ n / 5`) has size at least `n² / (800000 (k + 1))` (`Ω(n²/k)`). -/
theorem observation13_balanced_chain_lower_bound {n k : ℕ} (heven : Even n) (hn : 400 ≤ n)
    (hk : k ≤ n / 5) {𝒳 : Finset (Finset (Fin n))} (h𝒳 : IsBalancedChain k 𝒳) :
    (n : ℝ) ^ 2 / (800000 * ((k : ℝ) + 1)) ≤ (𝒳.card : ℝ) := by
  let L : Finset ℕ := Finset.Icc (19 * n / 40) (21 * n / 40)
  have hlayer : ∀ l ∈ L, (n : ℝ) / (20000 * ((k : ℝ) + 1)) ≤
      ((𝒳.filter fun S => S.card = l).card : ℝ) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    refine alon_kumar_volk_unbalancing heven hn hk hl.1 hl.2
      (fun S hS => (Finset.mem_filter.mp hS).2) fun f hf => ?_
    obtain ⟨C, hC, hCbal⟩ := isBalancedChain_iff.mp h𝒳 f hf
    let li : Fin (Fintype.card (Fin n) + 1) := ⟨l, by simp; omega⟩
    exact ⟨C li, Finset.mem_filter.mpr ⟨hC.1 li, hC.2.1 li⟩, hCbal li⟩
  have hsum_le : ∑ l ∈ L, (𝒳.filter fun S => S.card = l).card ≤ 𝒳.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun l _ => Finset.filter_subset _ _)
    · intro l₁ _ l₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hL_card : (n : ℝ) / 40 ≤ (L.card : ℝ) := by
    have hnat : n ≤ 40 * L.card := by simp [L, Nat.card_Icc]; omega
    have : (n : ℝ) ≤ 40 * (L.card : ℝ) := by exact_mod_cast hnat
    linarith
  calc (n : ℝ) ^ 2 / (800000 * ((k : ℝ) + 1))
      = ((n : ℝ) / 40) * ((n : ℝ) / (20000 * ((k : ℝ) + 1))) := by
        have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
    _ ≤ (L.card : ℝ) * ((n : ℝ) / (20000 * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hL_card (by positivity)
    _ = ∑ _l ∈ L, (n : ℝ) / (20000 * ((k : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ L, ((𝒳.filter fun S => S.card = l).card : ℝ) := Finset.sum_le_sum hlayer
    _ ≤ (𝒳.card : ℝ) := by exact_mod_cast hsum_le

end Papers.lipics_ccc_2026_22
