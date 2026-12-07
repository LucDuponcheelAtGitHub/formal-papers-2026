module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2610_20539.Convergence

/-!
# Joint Non-Vacuity Witness for Global Convergence

Constructs a concrete breadth-first deterministic execution trace of Algorithm 2 on the
non-constant 1D convex quadratic objective `f(s, x) = (s - 1/3)^2 + x^2` over `[0, 1] × [0, 1]`
and proves that all hypotheses of `global_convergence`, `finite_termination_of_pos_tol`, and
`epsilon_global_optimality` hold simultaneously under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2610.20539`)

* Theorem 2 joint non-vacuity: `pEx`, `witnessTrace`,
  `nonvacuity_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2610_20539

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuity

private def boundedLenPaths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] ((boundedLenPaths n).biUnion fun p ↦ {true :: p, false :: p})

private theorem mem_boundedLenPaths_of_length_le :
    ∀ {p : List Bool} {n : ℕ}, p.length ≤ n → p ∈ boundedLenPaths n
  | [], 0, _ => Finset.mem_singleton_self []
  | [], _ + 1, _ => Finset.mem_insert_self [] _
  | _ :: _, 0, h => by simp at h
  | b :: p, n + 1, h => by
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,
      mem_boundedLenPaths_of_length_le (by simpa using h), ?_⟩)
    cases b <;> simp

private theorem tendsto_selected_level_atTop {ds K : ℕ} {P : PartiallySeparableObj ds K}
    {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
    {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε : ℝ} (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε)
    (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) :
    Tendsto (fun t ↦ (T.stepData t (hnonterm t)).selected.level) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro L; by_contra hnot; push Not at hnot
  let B := (boundedLenPaths L).card
  have hseq : ∀ N : ℕ, ∃ t ≥ N, (T.stepData t (hnonterm t)).selected.path.length ≤ L := fun N ↦ by
    obtain ⟨t, ht, hlt⟩ := hnot N; exact ⟨t, ht, by rw [OuterNode.level_def] at hlt; omega⟩
  choose f hf_ge hf_len using hseq
  let g : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hg_mono : StrictMono g :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hf_ge (g n + 1))
  let S := (Finset.range (B + 1)).image
    fun n ↦ (T.stepData (g n) (hnonterm (g n))).selected.path
  have hS_sub : S ⊆ boundedLenPaths L := fun p hp ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
    exact mem_boundedLenPaths_of_length_le
      (by cases n with | zero => exact hf_len 0 | succ n => exact hf_len (g n + 1))
  have hS_card : S.card = B + 1 := by
    rw [Finset.card_image_of_injective _
      (fun a b h ↦ hg_mono.injective (selected_path_injective T hnonterm h)), Finset.card_range]
  have hle := Finset.card_le_card hS_sub; omega

/-- Concrete non-constant 1D convex quadratic objective `f(s, x) = (s - 1/3)^2 + x^2`. -/
@[expose] def pEx : PartiallySeparableObj 1 1 where
  dsk := fun _ ↦ 1
  couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 1)
  dk := fun _ ↦ 1
  blockFun := fun _ z ↦ (z (Sum.inl 0) - 1 / 3) ^ 2 + (z (Sum.inr 0)) ^ 2

theorem P_ex_eval (s : EuclideanSpace ℝ (Fin 1))
    (x : (k : Fin 1) → EuclideanSpace ℝ (Fin (pEx.dk k))) :
    pEx.eval s x = (s 0 - 1 / 3) ^ 2 + (x 0 ⟨0, Nat.zero_lt_one⟩) ^ 2 := by
  rw [PartiallySeparableObj.eval_def, Fin.sum_univ_one]
  change ((pairSum (pEx.couplingProj 0 s) (x 0)) (Sum.inl ⟨0, Nat.zero_lt_one⟩) - 1 / 3) ^ 2 +
    ((pairSum (pEx.couplingProj 0 s) (x 0)) (Sum.inr ⟨0, Nat.zero_lt_one⟩)) ^ 2 = _
  rw [pairSum_inl, pairSum_inr, PartiallySeparableObj.couplingProj_apply]; rfl

/-- Unit coupling box `S₀ = [0, 1]`. -/
@[expose] def s0Ex : BoxBounds (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
/-- Unit private lower bounds `0` for `pEx`. -/
@[expose] def lxEx : (k : Fin 1) → Fin (pEx.dk k) → ℝ := fun _ _ ↦ 0
/-- Unit private upper bounds `1` for `pEx`. -/
@[expose] def uxEx : (k : Fin 1) → Fin (pEx.dk k) → ℝ := fun _ _ ↦ 1

private theorem hlxEx : ∀ k : Fin 1, ∀ j : Fin (pEx.dk k), lxEx k j ≤ uxEx k j :=
  fun _ _ ↦ zero_le_one

private theorem continuous_pEx_blockFun (k : Fin 1) : Continuous (pEx.blockFun k) :=
  (((PiLp.continuous_apply 2 _ (Sum.inl 0)).sub continuous_const).pow 2).add
    ((PiLp.continuous_apply 2 _ (Sum.inr 0)).pow 2)

private theorem hcont_ex : ∀ k : Fin 1, ContinuousOn (pEx.blockFun k)
    (boxProd (pEx.blockCouplingBox k s0Ex.l s0Ex.u) (boxSet (lxEx k) (uxEx k))) :=
  fun k ↦ (continuous_pEx_blockFun k).continuousOn

private def witnessFlb (q : OuterNode 1) (k : Fin 1)
    (_ : Fin (pEx.dk k) → Fin (partitionResolution 2 2 1 q.level))
    (z : EuclideanSpace ℝ (Fin (pEx.dsk k) ⊕ Fin (pEx.dk k))) : ℝ :=
  pEx.blockFun k z - (1 / 2 : ℝ) ^ q.level

private def witnessSCand (q : OuterNode 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (q.bounds.l 0 + q.bounds.u 0) / 2

private theorem witnessSCand_mem (q : OuterNode 1) :
    witnessSCand q ∈ boxSet q.bounds.l q.bounds.u := mem_boxSet.mpr fun i ↦ by
  rw [Fin.eq_zero i]; change (q.bounds.l 0 + q.bounds.u 0) / 2 ∈ Icc _ _
  exact ⟨by linarith [q.bounds.hlu 0], by linarith [q.bounds.hlu 0]⟩

private def witnessXCand : (k : Fin 1) → EuclideanSpace ℝ (Fin (pEx.dk k)) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ 0

private def witnessSelect (st : AlgoState 1 1 pEx) (hne : st.active.Nonempty) : OuterNode 1 :=
  Classical.choose (Finset.exists_min_image st.active OuterNode.level hne)

private theorem witnessSelect_min (st : AlgoState 1 1 pEx) (hne : st.active.Nonempty) :
    witnessSelect st hne ∈ st.active ∧
      ∀ q ∈ st.active, (witnessSelect st hne).level ≤ q.level :=
  Classical.choose_spec (Finset.exists_min_image st.active OuterNode.level hne)

private def witnessStep (ε : ℝ) (st : AlgoState 1 1 pEx) : AlgoState 1 1 pEx :=
  let _ := Classical.propDecidable
  if h : ¬ terminated ε st then
    let hne := Finset.nonempty_iff_ne_empty.mpr fun he ↦ h ((terminated_iff _ _).mpr (Or.inl he))
    let q := witnessSelect st hne
    stepState pEx lxEx uxEx 2 2 1 st q (witnessFlb q) (witnessSCand q) witnessXCand 0
  else st

private def witnessSeq (ε : ℝ) : ℕ → AlgoState 1 1 pEx
  | 0 => AlgoState.init pEx s0Ex
  | t + 1 => witnessStep ε (witnessSeq ε t)

/-- Breadth-first (minimum-level) deterministic execution trace on `pEx` with `(M₀, γ, L_M) =
(2, 2, 1)`. -/
def witnessTrace (ε : ℝ) : ValidAlgoTrace pEx s0Ex lxEx uxEx 2 2 1 ε where
  tr := witnessSeq ε
  init_eq := rfl
  terminated_fixed := fun t ht ↦ by
    change witnessStep ε (witnessSeq ε t) = witnessSeq ε t; dsimp only [witnessStep]; split_ifs; rfl
  stepData := fun t ht ↦ by
    let st := witnessSeq ε t
    have hne : st.active.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ ht ((terminated_iff _ _).mpr (Or.inl he))
    let q := witnessSelect st hne
    refine ⟨q, (witnessSelect_min st hne).1, witnessFlb q, ?_, ?_, witnessSCand q, witnessXCand,
      witnessSCand_mem q, ?_, ?_, 0, ?_⟩
    · intro k _; exact ((continuous_pEx_blockFun k).sub continuous_const).continuousOn
    · intro k _ z _; change pEx.blockFun k z - (1 / 2 : ℝ) ^ q.level ≤ pEx.blockFun k z
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q.level by positivity]
    · intro k; rw [mem_boxSet]; intro j; simp [witnessXCand, lxEx, uxEx]
    · intro r; refine ⟨witnessSCand q, witnessSCand_mem q, fun k ↦ WithLp.toLp 2 fun j ↦
          (uniformSubbox (lxEx k) (uxEx k) _ (r k)).1 j, fun k ↦ ?_, ?_⟩
      · rw [mem_boxSet]; intro j
        exact ⟨le_rfl, uniformSubbox_le (lxEx k) (uxEx k) (hlxEx k) (r k) j⟩
      · rw [P_ex_eval, P_ex_eval]
        have hx0 : witnessXCand 0 ⟨0, Nat.zero_lt_one⟩ = 0 := rfl; rw [hx0]; simp [sq_nonneg]
    · change witnessStep ε st = _; dsimp only [witnessStep, st]; split_ifs; rfl

private theorem witnessTrace_exhaustiveNodeRefinement (ε : ℝ) (fStar : ℝ) :
    ExhaustiveNodeRefinement (witnessTrace ε) fStar := by
  rw [exhaustiveNodeRefinement_def]
  intro hnonterm t₀ q hpersist _
  let L := q.level; let N := (boundedLenPaths L).card + 1
  let paths := (Finset.range N).image
    fun i ↦ ((witnessTrace ε).stepData (t₀ + i) (hnonterm (t₀ + i))).selected.path
  have hsub : paths ⊆ boundedLenPaths L := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hmem := hpersist (t₀ + i) (Nat.le_add_right t₀ i)
    have hmin : ((witnessTrace ε).stepData (t₀ + i) (hnonterm (t₀ + i))).selected.level ≤ L :=
      (witnessSelect_min ((witnessTrace ε).tr (t₀ + i)) ⟨q, hmem⟩).2 q hmem
    rw [OuterNode.level_def] at hmin; exact mem_boundedLenPaths_of_length_le (by omega)
  have hcard : paths.card = N := (Finset.card_image_of_injective _ fun i j hij ↦ by
    have h := selected_path_injective (witnessTrace ε) hnonterm hij
    omega).trans (Finset.card_range N)
  have hle := Finset.card_le_card hsub; omega

private theorem witnessTrace_lbConsistency (ε : ℝ) : LBConsistency (witnessTrace ε) := by
  rw [lbConsistency_def]
  intro hnonterm tSeq htSeq η hη
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev := (hpow.comp ((tendsto_selected_level_atTop (witnessTrace ε) hnonterm).comp
    htSeq.tendsto_atTop)) (Iic_mem_nhds hη)
  refine Eventually.mono hev fun n hn k r z _ ↦ ?_
  change pEx.blockFun k z - witnessFlb ((witnessTrace ε).stepData (tSeq n)
    (hnonterm (tSeq n))).selected k r z ≤ η
  dsimp only [Function.comp_def, witnessFlb] at *; rw [mem_Iic] at hn; linarith

private def DyadicNode (q : OuterNode 1) : Prop :=
  (∃ k : ℤ, q.bounds.l 0 * (2 : ℝ) ^ q.path.length = k) ∧
    q.bounds.u 0 = q.bounds.l 0 + (1 / 2 : ℝ) ^ q.path.length

private theorem dyadicNode_child {q : OuterNode 1} (hq : DyadicNode q) (b : Bool) (lbVal : ℝ) :
    DyadicNode (q.child 0 b lbVal) := by
  rcases hq with ⟨⟨k, hk⟩, hu⟩
  have hhalf : (1 / 2 : ℝ) ^ q.path.length * (2 : ℝ) ^ q.path.length = 1 := by
    rw [← mul_pow]; norm_num
  cases b
  · refine ⟨⟨2 * k + 1, ?_⟩, ?_⟩
    · simp only [OuterNode.child_path, OuterNode.child_bounds, bisectCoord_l_false_self,
        List.length_append, List.length_singleton, pow_succ]
      calc (q.bounds.l 0 + q.bounds.u 0) / 2 * ((2 : ℝ) ^ q.path.length * 2)
          = 2 * (q.bounds.l 0 * (2 : ℝ) ^ q.path.length) +
              (1 / 2 : ℝ) ^ q.path.length * (2 : ℝ) ^ q.path.length := by rw [hu]; ring
        _ = ((2 * k + 1 : ℤ) : ℝ) := by rw [hk, hhalf]; push_cast; ring
    · simp only [OuterNode.child_path, OuterNode.child_bounds, bisectCoord_l_false_self,
        bisectCoord_u_false_self, List.length_append, List.length_singleton, pow_succ, hu]; ring
  · refine ⟨⟨2 * k, ?_⟩, ?_⟩
    · simp only [OuterNode.child_path, OuterNode.child_bounds, bisectCoord_l_true_self,
        List.length_append, List.length_singleton, pow_succ]
      rw [← mul_assoc, hk]; push_cast; ring
    · simp only [OuterNode.child_path, OuterNode.child_bounds, bisectCoord_l_true_self,
        bisectCoord_u_true_self, List.length_append, List.length_singleton, pow_succ, hu]; ring

private theorem two_pow_mod_three (m : ℕ) : (2 : ℤ) ^ m % 3 = 1 ∨ (2 : ℤ) ^ m % 3 = 2 := by
  induction m with
  | zero => left; decide
  | succ m ih => rcases ih with h | h <;> rw [pow_succ'] <;> omega

private theorem witnessSCand_ne_one_third {q : OuterNode 1} (hq : DyadicNode q) :
    witnessSCand q 0 ≠ 1 / 3 := by
  rcases hq with ⟨⟨k, hk⟩, hu⟩
  have hhalf : (1 / 2 : ℝ) ^ q.path.length * (2 : ℝ) ^ q.path.length = 1 := by
    rw [← mul_pow]; norm_num
  intro hEq
  have h1 : (q.bounds.l 0 + q.bounds.u 0) / 2 * (2 : ℝ) ^ (q.path.length + 1) =
      ((2 * k + 1 : ℤ) : ℝ) := by
    calc (q.bounds.l 0 + q.bounds.u 0) / 2 * (2 : ℝ) ^ (q.path.length + 1)
        = 2 * (q.bounds.l 0 * (2 : ℝ) ^ q.path.length) +
            (1 / 2 : ℝ) ^ q.path.length * (2 : ℝ) ^ q.path.length := by rw [hu, pow_succ]; ring
      _ = ((2 * k + 1 : ℤ) : ℝ) := by rw [hk, hhalf]; push_cast; ring
  rw [show (q.bounds.l 0 + q.bounds.u 0) / 2 = 1 / 3 from hEq] at h1
  have hmod : (2 : ℤ) ^ (q.path.length + 1) = 3 * (2 * k + 1) := by
    exact_mod_cast
      (by push_cast at h1 ⊢; linarith : ((2 : ℤ) ^ _ : ℝ) = ((3 * (2 * k + 1) : ℤ) : ℝ))
  rcases two_pow_mod_three (q.path.length + 1) with h1' | h2 <;> omega

private theorem witnessTrace_dyadic_and_pos (ε : ℝ) : ∀ t : ℕ,
    (∀ q ∈ ((witnessTrace ε).tr t).active, DyadicNode q) ∧
    (∀ s x, ((witnessTrace ε).tr t).incumbent = some (s, x) → 0 < pEx.eval s x) := by
  intro t; induction t with
  | zero =>
    refine ⟨fun q hq ↦ ?_, fun s x hinc ↦ ?_⟩
    · rw [(witnessTrace ε).init_eq, AlgoState.init_active, Finset.mem_singleton] at hq
      subst hq; refine ⟨⟨0, by simp [s0Ex]⟩, by simp [s0Ex]⟩
    · rw [(witnessTrace ε).init_eq, AlgoState.init_incumbent] at hinc; contradiction
  | succ t ih =>
    by_cases hterm : terminated ε ((witnessTrace ε).tr t)
    · rw [(witnessTrace ε).terminated_fixed t hterm]; exact ih
    · let d := (witnessTrace ε).stepData t hterm
      have hq_sel : DyadicNode d.selected := ih.1 d.selected d.selected_mem
      refine ⟨fun q hq ↦ ?_, fun s x hinc ↦ ?_⟩
      · rcases d.active_cases hq with ⟨hq', -⟩ | ⟨b, rfl⟩
        · exact ih.1 q hq'
        · rw [Subsingleton.elim d.splitCoord 0]; exact dyadicNode_child hq_sel b d.nodeLB
      · rw [d.incumbent_eq] at hinc; dsimp only at hinc; split_ifs at hinc
        · obtain ⟨hs, hx⟩ := Prod.mk.inj (Option.some.inj hinc); rw [← hs, ← hx, P_ex_eval]
          have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr (witnessSCand_ne_one_third hq_sel))
          have hxx : witnessXCand 0 ⟨0, Nat.zero_lt_one⟩ = 0 := rfl
          change 0 < (witnessSCand d.selected 0 - 1 / 3) ^ 2 +
            (witnessXCand 0 ⟨0, Nat.zero_lt_one⟩) ^ 2; rw [hxx]; linarith
        · exact ih.2 s x hinc

private def sOpt_ex : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 3
private def xOpt_ex : (k : Fin 1) → EuclideanSpace ℝ (Fin (pEx.dk k)) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ 0
private theorem hsOpt_ex : sOpt_ex ∈ boxSet s0Ex.l s0Ex.u := mem_boxSet.mpr fun i ↦ by
  rw [Fin.eq_zero i]; change (1 / 3 : ℝ) ∈ Icc 0 1; norm_num
private theorem hxOpt_ex : ∀ k, xOpt_ex k ∈ boxSet (lxEx k) (uxEx k) := fun k ↦
  mem_boxSet.mpr fun j ↦ by simp [xOpt_ex, lxEx, uxEx]
private theorem hfOpt_eval_ex : pEx.eval sOpt_ex xOpt_ex = 0 := by
  rw [P_ex_eval]; simp [sOpt_ex, xOpt_ex]

private theorem globalMinVal_pEx_eq_zero : globalMinVal pEx s0Ex lxEx uxEx = 0 := by
  refine le_antisymm ((globalMinVal_le_eval pEx s0Ex lxEx uxEx hlxEx hcont_ex hsOpt_ex
    hxOpt_ex).trans_eq hfOpt_eval_ex) ?_
  rw [globalMinVal_def]
  exact le_csInf ⟨0, (sOpt_ex, xOpt_ex), ⟨hsOpt_ex, fun k _ ↦ hxOpt_ex k⟩, hfOpt_eval_ex⟩
    fun _ ⟨⟨s, x⟩, _, h⟩ ↦ by dsimp only at h; rw [← h, P_ex_eval]; positivity

private theorem witnessTrace_zero_not_terminated :
    ∀ t : ℕ, ¬ terminated 0 ((witnessTrace 0).tr t) := fun t ↦ by
  rcases t with _ | t
  · rw [(witnessTrace 0).init_eq]; exact not_terminated_init pEx s0Ex 0
  · obtain ⟨s, x, hinc⟩ :=
      incumbent_isSome_of_pos (witnessTrace 0) (t + 1) (Nat.succ_le_succ t.zero_le)
    have hpos : 0 < pEx.eval s x := (witnessTrace_dyadic_and_pos 0 (t + 1)).2 s x hinc
    obtain ⟨-, -, hub_eq, -⟩ :=
      incumbent_feasible (witnessTrace 0) hlxEx hcont_ex (t + 1) s x hinc
    have hfOpt : pEx.eval sOpt_ex xOpt_ex = globalMinVal pEx s0Ex lxEx uxEx :=
      hfOpt_eval_ex.trans globalMinVal_pEx_eq_zero.symm
    rcases global_minimizer_dichotomy (witnessTrace 0) (by omega) (by norm_num) hlxEx hcont_ex
        hsOpt_ex hxOpt_ex hfOpt (t + 1) with ⟨q, hq, -, hq_le⟩ | hub_f
    · intro hterm
      rcases (terminated_iff _ _).mp hterm with hempty | ⟨u, l, hu, hl, hle⟩
      · exact Finset.notMem_empty q (hempty ▸ hq)
      · have hl_le : l ≤ 0 := WithBot.coe_le_coe.mp <|
          (hl ▸ lbStar_eq_inf' (witnessTrace 0) (t + 1) ⟨q, hq⟩ ▸
            (Finset.inf'_le (fun p : OuterNode 1 ↦ p.lb) hq).trans hq_le).trans_eq
            (by rw [globalMinVal_pEx_eq_zero])
        have hu_eq : u = pEx.eval s x := WithTop.coe_eq_coe.mp (hu.symm.trans hub_eq); linarith
    · exact absurd hub_f (by
        rw [hub_eq, globalMinVal_pEx_eq_zero, WithTop.coe_eq_coe]; exact hpos.ne')

/-- Joint non-vacuity witness: all hypotheses of `global_convergence`,
`finite_termination_of_pos_tol`, and `epsilon_global_optimality` hold simultaneously on the
non-constant objective `pEx` under the breadth-first trace `witnessTrace`. -/
theorem nonvacuity_convergence :
    globalMinVal pEx s0Ex lxEx uxEx = 0 ∧
    (∃ s₁ ∈ boxSet s0Ex.l s0Ex.u, ∃ s₂ ∈ boxSet s0Ex.l s0Ex.u,
      ∃ x₁ x₂ : (k : Fin 1) → EuclideanSpace ℝ (Fin (pEx.dk k)),
        (∀ k, x₁ k ∈ boxSet (lxEx k) (uxEx k) ∧ x₂ k ∈ boxSet (lxEx k) (uxEx k)) ∧
        pEx.eval s₁ x₁ ≠ pEx.eval s₂ x₂) ∧
    (ExhaustiveBranching (witnessTrace 0) ∧
      ExhaustiveNodeRefinement (witnessTrace 0) (globalMinVal pEx s0Ex lxEx uxEx) ∧
      LBConsistency (witnessTrace 0) ∧
      (∀ t : ℕ, ¬ terminated 0 ((witnessTrace 0).tr t)) ∧
      Tendsto (fun t ↦ ((witnessTrace 0).tr t).ubReal - ((witnessTrace 0).tr t).lbReal)
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      ExhaustiveBranching (witnessTrace ε) ∧
      ExhaustiveNodeRefinement (witnessTrace ε) (globalMinVal pEx s0Ex lxEx uxEx) ∧
      LBConsistency (witnessTrace ε) ∧
      ∃ t : ℕ, 1 ≤ t ∧ terminated ε ((witnessTrace ε).tr t) ∧
        ∃ sStar xStar, ((witnessTrace ε).tr t).incumbent = some (sStar, xStar) ∧
          pEx.eval sStar xStar - globalMinVal pEx s0Ex lxEx uxEx ≤ ε) := by
  have hBr := fun ε ↦
    exhaustiveBranching_of_longestCoord (witnessTrace ε) fun _ _ ↦ Subsingleton.elim _ _
  refine ⟨globalMinVal_pEx_eq_zero, ⟨WithLp.toLp 2 fun _ ↦ 0,
      mem_boxSet.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, WithLp.toLp 2 fun _ ↦ 1,
      mem_boxSet.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, xOpt_ex, xOpt_ex,
      fun k ↦ ⟨hxOpt_ex k, hxOpt_ex k⟩, by rw [P_ex_eval, P_ex_eval]; norm_num⟩,
    ⟨hBr 0, witnessTrace_exhaustiveNodeRefinement 0 _, witnessTrace_lbConsistency 0,
      witnessTrace_zero_not_terminated, (global_convergence (witnessTrace 0) (by omega)
        (by norm_num) le_rfl le_rfl hlxEx hcont_ex (hBr 0)
        (witnessTrace_exhaustiveNodeRefinement 0 _) (witnessTrace_lbConsistency 0)
        witnessTrace_zero_not_terminated).2.2.2.2⟩,
    fun ε hε ↦ ⟨hBr ε, witnessTrace_exhaustiveNodeRefinement ε _, witnessTrace_lbConsistency ε,
      finite_termination_of_pos_tol (witnessTrace ε) (by omega) (by norm_num) le_rfl hε hlxEx
        hcont_ex (hBr ε) (witnessTrace_exhaustiveNodeRefinement ε _)
        (witnessTrace_lbConsistency ε)⟩⟩

end NonVacuity

end Papers.arxiv_2610_20539

end
