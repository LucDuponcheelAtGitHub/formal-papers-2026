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


public import Papers.arxiv_2610_20539.BranchAndBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Global Convergence Analysis for Two-Level Data-Driven Branch-and-Bound

Formalizes Assumptions 2–4 and Theorem 2 (epsilon-global optimality, global convergence of the
lower and upper bounds to `f^*`, and finite termination for any positive tolerance `ε > 0`) for
`arXiv:2610.20539` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2610.20539`)

* Assumption 2 (Eq. `(58)`): `ExhaustiveBranching`,
  `exhaustiveBranching_of_longestCoord`.
* Assumption 3: `ExhaustiveNodeRefinement`,
  `NestedBranchChain.tendsto_level`.
* Assumption 4 (Eq. `(63)`):
  `LBConsistency`, `nodeLB_ge_min_sub_consistency`.
* Theorem 2 (Eq. `(65)–(66)`):
  `epsilon_global_optimality`, `global_convergence`, `finite_termination_of_pos_tol`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2610_20539

/-! ### 4. Assumptions 2–4 and Global Convergence -/

section GlobalConvergence

/-- If every partitionwise model is within `η` of `P.blockFun` on `Z_{k, r}^{(q)}`, then
`stepNodeLB` is at least `fStar - K * η`. -/
theorem nodeLB_ge_min_sub_consistency {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    {M : ℕ} (hM : 1 ≤ M) (q : OuterNode ds)
    (flb : (k : Fin K) → (Fin (P.dk k) → Fin M) →
      EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ)
    (hcont : ∀ (k : Fin K) (r : Fin (P.dk k) → Fin M),
      ContinuousOn (flb k r) (boxProd (P.blockCouplingBox k q.bounds.l q.bounds.u)
        (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)))
    {fStar η : ℝ} (hmin : ∀ s ∈ boxSet q.bounds.l q.bounds.u,
      ∀ y : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
        (∀ k : Fin K, y k ∈ boxSet (lx k) (ux k)) → fStar ≤ P.eval s y)
    (hgap : ∀ (k : Fin K) (r : Fin (P.dk k) → Fin M),
      ∀ z ∈ boxProd (P.blockCouplingBox k q.bounds.l q.bounds.u)
        (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2),
        P.blockFun k z - flb k r z ≤ η) :
    fStar - (K : ℝ) * η ≤ stepNodeLB P lx ux M q flb := by
  classical
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let Xpart := fun k r ↦
    boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2
  rw [stepNodeLB_def, nodeLowerBound_def]
  refine le_csInf (q.bounds.nonempty.image _) ?_; rintro _ ⟨s, hs, rfl⟩
  rw [globalReducedFn_apply]
  choose r_k _ hr_eq using fun k : Fin K ↦ exists_mem_eq_blockEnvelope
    (fun r ↦ reducedPartitionFn (flb k r) (Xpart k r))
    ⟨fun _ ↦ ⟨0, hM_pos⟩, Finset.mem_univ _⟩ (P.couplingProj k s)
  have hy_ex : ∀ k : Fin K, ∃ yk ∈ Xpart k (r_k k), reducedPartitionFn (flb k (r_k k))
      (Xpart k (r_k k)) (P.couplingProj k s) = flb k (r_k k) (pairSum (P.couplingProj k s) yk) := by
    intro k; let φ := fun y ↦ flb k (r_k k) (pairSum (P.couplingProj k s) y)
    have hφ : ContinuousOn φ (Xpart k (r_k k)) := (hcont k (r_k k)).comp
      (continuous_pairSum.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hs, hy⟩
    obtain ⟨yk, hyk, hmk⟩ := (isCompact_boxSet _ _).exists_isMinOn
      (uniformSubbox_nonempty (lx k) (ux k) (hlx k) (r_k k)) hφ
    refine ⟨yk, hyk, ?_⟩; rw [reducedPartitionFn_apply]
    exact le_antisymm (csInf_le ⟨φ yk, by rintro _ ⟨_, hy', rfl⟩; exact hmk hy'⟩
        (mem_image_of_mem φ hyk)) (le_csInf ((uniformSubbox_nonempty _ _ (hlx k) _).image φ)
        (by rintro _ ⟨_, hy', rfl⟩; exact hmk hy'))
  choose y hy_mem hy_eq using hy_ex
  have hf_le := hmin s hs y fun k ↦ uniformSubbox_subset (lx k) (ux k) (hlx k) hM (r_k k) (hy_mem k)
  rw [PartiallySeparableObj.eval_def] at hf_le
  have hsum : ∑ k : Fin K, (P.blockFun k (pairSum (P.couplingProj k s) (y k)) - η) ≤
      ∑ k : Fin K, blockEnvelope (fun r ↦ reducedPartitionFn (flb k r) (Xpart k r))
        Finset.univ (P.couplingProj k s) := Finset.sum_le_sum fun k _ ↦ by
    rw [hr_eq k, hy_eq k]; linarith [hgap k (r_k k) (pairSum (P.couplingProj k s) (y k))
      (pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hs, hy_mem k⟩)]
  have hconst : ∑ _k : Fin K, η = (K : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hconst] at hsum; linarith

section
variable {ds K : ℕ} {P : PartiallySeparableObj ds K}
  {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
  {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε : ℝ} (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε)

/-- Infinite nested sequence of branched outer nodes along an execution trace. -/
structure NestedBranchChain (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) where
  /-- Strictly increasing sequence of branched step indices. -/
  stepIdx : ℕ → ℕ
  /-- Monotonicity of step indices. -/
  stepIdx_strictMono : StrictMono stepIdx
  /-- Branch direction (`true` = left child, `false` = right child) at each step. -/
  branchDir : ℕ → Bool
  /-- Each subsequent step selects the `branchDir n` child of the previous node. -/
  child_step : ∀ n : ℕ,
    (T.stepData (stepIdx (n + 1)) (hnonterm (stepIdx (n + 1)))).selected.bounds =
      bisectCoord (T.stepData (stepIdx n) (hnonterm (stepIdx n))).selected.bounds
        (T.stepData (stepIdx n) (hnonterm (stepIdx n))).splitCoord (branchDir n) ∧
    (T.stepData (stepIdx (n + 1)) (hnonterm (stepIdx (n + 1)))).selected.path =
      (T.stepData (stepIdx n) (hnonterm (stepIdx n))).selected.path ++ [branchDir n]

/-- Along any nested branch chain, the tree level diverges to infinity. -/
theorem NestedBranchChain.tendsto_level {hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)}
    (C : NestedBranchChain T hnonterm) :
    Tendsto (fun n ↦ (T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))).selected.level)
      atTop atTop := by
  let lv₀ := (T.stepData (C.stepIdx 0) (hnonterm (C.stepIdx 0))).selected.level
  have hlevel : ∀ n : ℕ, (T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))).selected.level =
      lv₀ + n := fun n ↦ by
    induction n with
    | zero => exact (Nat.add_zero lv₀).symm
    | succ n ih =>
      rw [OuterNode.level_def, (C.child_step n).2, List.length_append, List.length_singleton,
        ← OuterNode.level_def, ih]; omega
  rw [tendsto_atTop_atTop]; exact fun b ↦ ⟨b, fun n hn ↦ by rw [hlevel n]; omega⟩

/-- Exhaustive outer branching: along any infinite nested branch chain, the coupling box
diameters converge to `0`. -/
def ExhaustiveBranching : Prop :=
  ∀ (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) (C : NestedBranchChain T hnonterm),
    Tendsto (fun n ↦ Metric.diam
      ((T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))).selected.domain)) atTop (𝓝 0)

theorem exhaustiveBranching_def : ExhaustiveBranching T =
    (∀ (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) (C : NestedBranchChain T hnonterm),
      Tendsto (fun n ↦ Metric.diam
        ((T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))).selected.domain))
        atTop (𝓝 0)) := by rfl

/-- Longest-interval coordinate bisection implies `ExhaustiveBranching`. -/
theorem exhaustiveBranching_of_longestCoord [NeZero ds]
    (hsplit : ∀ (t : ℕ) (ht : ¬ terminated ε (T.tr t)),
      (T.stepData t ht).splitCoord = longestCoord (T.stepData t ht).selected.bounds) :
    ExhaustiveBranching T := by
  intro hnonterm C
  have hseq : LongestBisectionSeq
      (fun n ↦ (T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))).selected.bounds) := by
    rw [longestBisectionSeq_iff]; intro n; rw [longestBisectionStep_iff]
    exact ⟨C.branchDir n, (hsplit _ _) ▸ (C.child_step n).1⟩
  simpa [OuterNode.domain_def] using longest_bisection_diam_tendsto_zero hseq

/-- Exhaustive node refinement: if the algorithm does not terminate, no active node whose
inherited lower bound does not exceed `f^*` can remain unselected forever. -/
def ExhaustiveNodeRefinement (fStar : ℝ) : Prop :=
  (∀ t : ℕ, ¬ terminated ε (T.tr t)) → ∀ (t₀ : ℕ) (q : OuterNode ds),
    (∀ t : ℕ, t₀ ≤ t → q ∈ (T.tr t).active) → q.lb ≤ (fStar : WithBot ℝ) → False

theorem exhaustiveNodeRefinement_def (fStar : ℝ) : ExhaustiveNodeRefinement T fStar =
    ((∀ t : ℕ, ¬ terminated ε (T.tr t)) → ∀ (t₀ : ℕ) (q : OuterNode ds),
      (∀ t : ℕ, t₀ ≤ t → q ∈ (T.tr t).active) → q.lb ≤ (fStar : WithBot ℝ) → False) := by rfl

/-- Consistency of the partitionwise lower bounds: along any infinite sequence of refined steps,
the worst-case underestimation gap vanishes. -/
def LBConsistency : Prop :=
  ∀ (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) (tSeq : ℕ → ℕ), StrictMono tSeq →
    ∀ η > 0, ∀ᶠ n in atTop,
      let d := T.stepData (tSeq n) (hnonterm (tSeq n))
      let M := partitionResolution M₀ γ L_M d.selected.level
      ∀ (k : Fin K) (r : Fin (P.dk k) → Fin M),
        ∀ z ∈ boxProd (P.blockCouplingBox k d.selected.bounds.l d.selected.bounds.u)
          (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2),
          P.blockFun k z - d.flb k r z ≤ η

theorem lbConsistency_def : LBConsistency T =
    (∀ (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) (tSeq : ℕ → ℕ), StrictMono tSeq →
      ∀ η > 0, ∀ᶠ n in atTop,
        let d := T.stepData (tSeq n) (hnonterm (tSeq n))
        let M := partitionResolution M₀ γ L_M d.selected.level
        ∀ (k : Fin K) (r : Fin (P.dk k) → Fin M),
          ∀ z ∈ boxProd (P.blockCouplingBox k d.selected.bounds.l d.selected.bounds.u)
            (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2),
            P.blockFun k z - d.flb k r z ≤ η) := by rfl
end

/-- Epsilon-global optimality upon termination: if the algorithm terminates at step `t` with
incumbent `(sStar, xStar)` and tolerance `ε ≥ 0`, then `P.eval sStar xStar - f^* ≤ ε`. -/
theorem epsilon_global_optimality {ds K : ℕ} {P : PartiallySeparableObj ds K}
    {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
    {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε₀ ε : ℝ}
    (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε₀)
    (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hε : 0 ≤ ε) {t : ℕ} (hterm : terminated ε (T.tr t))
    {sStar : EuclideanSpace ℝ (Fin ds)} {xStar : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hinc : (T.tr t).incumbent = some (sStar, xStar)) :
    P.eval sStar xStar - globalMinVal P S₀ lx ux ≤ ε := by
  obtain ⟨sOpt, hsOpt, xOpt, hxOpt, hfOpt⟩ := exists_globalMinVal_minimizer P S₀ lx ux hlx hcont
  obtain ⟨-, -, hub_eq, -⟩ := incumbent_feasible T hlx hcont t sStar xStar hinc
  rcases global_minimizer_dichotomy T hM₀ hγ hlx hcont hsOpt hxOpt hfOpt t with
    ⟨q, hq, -, hq_le⟩ | hub_f
  · rcases (terminated_iff _ _).mp hterm with hempty | ⟨u, l, hu, hl, hgap⟩
    · exact absurd hq (hempty ▸ Finset.notMem_empty q)
    · have hlb_le := hl ▸ lbStar_eq_inf' T t ⟨q, hq⟩ ▸
        (Finset.inf'_le (fun p : OuterNode ds ↦ p.lb) hq).trans hq_le
      have hu_eq : u = P.eval sStar xStar := WithTop.coe_eq_coe.mp (hu.symm.trans hub_eq)
      have hl_le : l ≤ globalMinVal P S₀ lx ux := WithBot.coe_le_coe.mp hlb_le; linarith
  · have hval : P.eval sStar xStar = globalMinVal P S₀ lx ux :=
      WithTop.coe_eq_coe.mp (hub_eq ▸ hub_f)
    linarith

section
variable {ds K : ℕ} {P : PartiallySeparableObj ds K}
  {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
  {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε : ℝ} (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε)

private theorem exists_selected_time_of_le_fStar {fStar : ℝ}
    (hExh : ExhaustiveNodeRefinement T fStar) (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t))
    {t₀ : ℕ} {q : OuterNode ds} (hq₀ : q ∈ (T.tr t₀).active)
    (hq_lb : q.lb ≤ (fStar : WithBot ℝ)) : ∃ tHit : ℕ, t₀ ≤ tHit ∧
      (T.stepData tHit (hnonterm tHit)).selected = q ∧
      ∀ t : ℕ, tHit + 1 ≤ t → q ∉ (T.tr t).active := by
  classical
  have hex : ∃ k : ℕ, q ∉ (T.tr (t₀ + k)).active := by
    by_contra hnot; push Not at hnot
    exact hExh hnonterm t₀ q (fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hnot k) hq_lb
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hk := Nat.find_spec hex; rw [hk0, Nat.add_zero] at hk; exact hk hq₀
  let k := Nat.find hex - 1
  have hk_mem : q ∈ (T.tr (t₀ + k)).active := by
    by_contra hnot; exact Nat.find_min hex (by omega) hnot
  have hk_not : q ∉ (T.tr (t₀ + k + 1)).active := by
    rw [show t₀ + k + 1 = t₀ + Nat.find hex by omega]; exact Nat.find_spec hex
  have hsel : (T.stepData (t₀ + k) (hnonterm (t₀ + k))).selected = q := by
    by_contra hne; exact hk_not ((T.stepData (t₀ + k) _).erase_mem hk_mem (Ne.symm hne))
  exact ⟨t₀ + k, Nat.le_add_right t₀ k, hsel, fun t ht ↦
    hsel ▸ selected_not_mem_active_of_lt T (hnonterm (t₀ + k)) (Nat.lt_of_succ_le ht)⟩

private structure MinimizerNode {ds K : ℕ} {P : PartiallySeparableObj ds K}
    (tr : ℕ → AlgoState ds K P) (sOpt : EuclideanSpace ℝ (Fin ds)) (fStar : ℝ) where
  tCur : ℕ
  node : OuterNode ds
  mem : node ∈ (tr tCur).active
  sOptMem : sOpt ∈ boxSet node.bounds.l node.bounds.u
  lbLe : node.lb ≤ (fStar : WithBot ℝ)

private structure MinimizerStep {ds K : ℕ} {P : PartiallySeparableObj ds K}
    {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
    {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε : ℝ}
    (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε) (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t))
    (sOpt : EuclideanSpace ℝ (Fin ds)) (fStar : ℝ) (cur : MinimizerNode T.tr sOpt fStar) where
  tHit : ℕ
  dir : Bool
  next : MinimizerNode T.tr sOpt fStar
  leHit : cur.tCur ≤ tHit
  nextTime : next.tCur = tHit + 1
  selEq : (T.stepData tHit (hnonterm tHit)).selected = cur.node
  nextBounds : next.node.bounds = bisectCoord
    (T.stepData tHit (hnonterm tHit)).selected.bounds
    (T.stepData tHit (hnonterm tHit)).splitCoord dir
  nextPath : next.node.path = (T.stepData tHit (hnonterm tHit)).selected.path ++ [dir]

private noncomputable def nextMinimizerBranch (hM₀ : 1 ≤ M₀) (hγ : 1 < γ)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hExh : ExhaustiveNodeRefinement T (globalMinVal P S₀ lx ux))
    (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t))
    (hub_ne : ∀ t : ℕ, (T.tr t).ubStar ≠ (globalMinVal P S₀ lx ux : WithTop ℝ))
    {sOpt : EuclideanSpace ℝ (Fin ds)} {xOpt : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hxOpt : ∀ k : Fin K, xOpt k ∈ boxSet (lx k) (ux k))
    (hfOpt : P.eval sOpt xOpt = globalMinVal P S₀ lx ux)
    (cur : MinimizerNode T.tr sOpt (globalMinVal P S₀ lx ux)) :
    MinimizerStep T hnonterm sOpt (globalMinVal P S₀ lx ux) cur := by
  classical
  have hEx := exists_selected_time_of_le_fStar T hExh hnonterm cur.mem cur.lbLe
  let tHit := Classical.choose hEx; obtain ⟨hle, hsel, -⟩ := Classical.choose_spec hEx
  let d := T.stepData tHit (hnonterm tHit)
  have hs_sel : sOpt ∈ boxSet d.selected.bounds.l d.selected.bounds.u := hsel ▸ cur.sOptMem
  have hnodeLB : d.nodeLB ≤ globalMinVal P S₀ lx ux := by
    rw [← hfOpt]; exact stepNodeLB_le_eval hM₀ hγ hlx d hs_sel hxOpt
  have hnot_prune : ¬ ((d.nodeLB : WithTop ℝ) ≥ (T.tr (tHit + 1)).ubStar) := fun hprune ↦ by
    obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T (tHit + 1) (by omega)
    exact hub_ne (tHit + 1) (le_antisymm (hprune.trans (WithTop.coe_le_coe.mpr hnodeLB))
      (incumbent_feasible T hlx hcont (tHit + 1) s x hinc).2.2.2)
  let b : Bool := if sOpt ∈ boxSet (bisectCoord d.selected.bounds d.splitCoord true).l
      (bisectCoord d.selected.bounds d.splitCoord true).u then true else false
  have hb_mem : sOpt ∈ boxSet (bisectCoord d.selected.bounds d.splitCoord b).l
      (bisectCoord d.selected.bounds d.splitCoord b).u := by
    have hmem := hs_sel; rw [boxSet_eq_bisect_union d.selected.bounds d.splitCoord] at hmem
    dsimp [b]; split_ifs with hL
    · exact hL
    · exact hmem.resolve_left hL
  exact ⟨tHit, b, ⟨tHit + 1, d.selected.child d.splitCoord b d.nodeLB, d.branch_mem hnot_prune,
    by rwa [OuterNode.child_bounds],
    by rw [OuterNode.child_lb]; exact WithBot.coe_le_coe.mpr hnodeLB⟩,
    hle, rfl, hsel, OuterNode.child_bounds _ _ _ _, OuterNode.child_path _ _ _ _⟩

private theorem tendsto_ubReal_of_assumptions (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hBranch : ExhaustiveBranching T)
    (hExh : ExhaustiveNodeRefinement T (globalMinVal P S₀ lx ux))
    (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) :
    Tendsto (fun t ↦ (T.tr t).ubReal) atTop (𝓝 (globalMinVal P S₀ lx ux)) := by
  let fStar := globalMinVal P S₀ lx ux
  by_cases hex : ∃ t₀ : ℕ, (T.tr t₀).ubStar = (fStar : WithTop ℝ)
  · obtain ⟨t₀, ht₀⟩ := hex
    have hev : ∀ᶠ t in atTop, (T.tr t).ubReal = fStar := eventually_atTop.mpr ⟨max t₀ 1,
      fun t ht ↦ by
        have hle := ubStar_antitone T ((le_max_left t₀ 1).trans ht)
        dsimp only at hle; rw [ht₀] at hle
        obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T t ((le_max_right t₀ 1).trans ht)
        exact AlgoState.ubReal_coe (le_antisymm hle
          (incumbent_feasible T hlx hcont t s x hinc).2.2.2)⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)
  · push Not at hex
    obtain ⟨sOpt, hsOpt, xOpt, hxOpt, hfOpt⟩ := exists_globalMinVal_minimizer P S₀ lx ux hlx hcont
    let nxt := nextMinimizerBranch T hM₀ hγ hlx hcont hExh hnonterm hex hxOpt hfOpt
    let recSeq : ℕ → MinimizerNode T.tr sOpt fStar := Nat.rec
      ⟨0, ⟨[], S₀, ⊥⟩, by rw [T.init_eq, AlgoState.init_active, Finset.mem_singleton], hsOpt,
        bot_le⟩ (fun _ r ↦ (nxt r).next)
    let stepAt (n : ℕ) := nxt (recSeq n)
    have hmono : StrictMono (fun n ↦ (stepAt n).tHit) := strictMono_nat_of_lt_succ fun n ↦ by
      have h1 : (recSeq (n + 1)).tCur = (stepAt n).tHit + 1 := (stepAt n).nextTime
      have h2 := (stepAt (n + 1)).leHit; omega
    let C : NestedBranchChain T hnonterm :=
      { stepIdx := fun n ↦ (stepAt n).tHit, stepIdx_strictMono := hmono
        branchDir := fun n ↦ (stepAt n).dir
        child_step := fun n ↦ by
          rw [(stepAt (n + 1)).selEq]; exact ⟨(stepAt n).nextBounds, (stepAt n).nextPath⟩ }
    let dSel (n : ℕ) := T.stepData (C.stepIdx n) (hnonterm (C.stepIdx n))
    have hsOpt_in : ∀ n : ℕ, sOpt ∈ boxSet (dSel n).selected.bounds.l (dSel n).selected.bounds.u :=
      fun n ↦ by
        change sOpt ∈ boxSet (T.stepData (stepAt n).tHit _).selected.bounds.l _
        rw [(stepAt n).selEq]; exact (recSeq n).sOptMem
    have hcand_exists : ∀ n : ℕ, ∃ sS ∈ (dSel n).selected.domain,
        ∃ xS : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
          (∀ k : Fin K, xS k ∈ boxSet (lx k) (ux k)) ∧
          (∀ k : Fin K, dist (xS k) (xOpt k) ≤ maxPrivateSubboxDiam P lx ux
            (partitionResolution M₀ γ L_M (dSel n).selected.level)) ∧
          P.eval (dSel n).sCand (dSel n).xCand ≤ P.eval sS xS := fun n ↦ by
      let M := partitionResolution M₀ γ L_M (dSel n).selected.level
      have hM : 1 ≤ M := partitionResolution_pos hM₀ hγ (dSel n).selected.level
      have hex_r : ∀ k : Fin K, ∃ rk : Fin (P.dk k) → Fin M, xOpt k ∈ boxSet
          (uniformSubbox (lx k) (ux k) M rk).1
          (uniformSubbox (lx k) (ux k) M rk).2 := fun k ↦ by
        have hm := hxOpt k
        rwa [← iUnion_uniformSubbox_eq (lx k) (ux k) hM (hlx k), mem_iUnion] at hm
      choose r hr using hex_r
      obtain ⟨sS, hsS, xS, hxS_part, hle_eval⟩ := (dSel n).cand_covers r
      exact ⟨sS, by rwa [OuterNode.domain_def], xS,
        fun k ↦ uniformSubbox_subset (lx k) (ux k) (hlx k) hM (r k) (hxS_part k),
        fun k ↦ (Metric.dist_le_diam_of_mem (isBounded_boxSet _ _) (hxS_part k) (hr k)).trans
          (diam_privateSubbox_le_maxPrivateSubboxDiam P lx ux (lt_of_lt_of_le zero_lt_one hM) k _),
        hle_eval⟩
    choose sS hsS xS hxS_X hxS_dist hcand_le using hcand_exists
    have hsS_tendsto : Tendsto sS atTop (𝓝 sOpt) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hBranch hnonterm C)
        (fun _ ↦ dist_nonneg) fun n ↦ by
          rw [OuterNode.domain_def]
          exact Metric.dist_le_diam_of_mem (isBounded_boxSet _ _)
            (OuterNode.domain_def _ ▸ hsS n) (hsOpt_in n)
    have hxS_tendsto : Tendsto xS atTop (𝓝 xOpt) := by
      rw [tendsto_pi_nhds]; intro k; rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (private_diameter_decay P lx ux hM₀ hγ hLM C.tendsto_level)
        (fun _ ↦ dist_nonneg) (fun n ↦ hxS_dist n k)
    have heval_tendsto : Tendsto (fun n ↦ P.eval (sS n) (xS n)) atTop (𝓝 fStar) := by
      dsimp only [fStar]; rw [← hfOpt]
      refine ((continuousOn_partiallySeparableEval P S₀ lx ux hcont (sOpt, xOpt)
        ⟨hsOpt, fun k _ ↦ hxOpt k⟩).tendsto).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hsS_tendsto.prodMk_nhds hxS_tendsto, Eventually.of_forall fun n ↦
          ⟨active_bounds_subset T (C.stepIdx n) _ (dSel n).selected_mem
            (OuterNode.domain_def _ ▸ hsS n), fun k _ ↦ hxS_X n k⟩⟩)
    have hub_le_eval : ∀ n : ℕ, (T.tr (C.stepIdx n + 1)).ubReal ≤ P.eval (sS n) (xS n) :=
      fun n ↦ by
        have h1 : (T.tr (C.stepIdx n + 1)).ubStar ≤
            (P.eval (dSel n).sCand (dSel n).xCand : WithTop ℝ) :=
          (dSel n).ubStar_eq ▸ min_le_left _ _
        rw [ubStar_finite_of_pos T hlx hcont (by omega), WithTop.coe_le_coe] at h1
        exact h1.trans (hcand_le n)
    rw [tendsto_order]
    refine ⟨fun a ha ↦ eventually_atTop.mpr ⟨1, fun t ht ↦ lt_of_lt_of_le ha (by
        obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T t ht
        have hge := (incumbent_feasible T hlx hcont t s x hinc).2.2.2
        rwa [ubStar_finite_of_pos T hlx hcont ht, WithTop.coe_le_coe] at hge)⟩,
      fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp (heval_tendsto (Iio_mem_nhds hb))
    exact eventually_atTop.mpr ⟨C.stepIdx n + 1, fun t ht ↦
      ((ubReal_antitone_of_pos T hlx hcont (by omega) ht).trans (hub_le_eval n)).trans_lt
        (hn n le_rfl)⟩

private theorem tendsto_lbReal_of_assumptions (hM₀ : 1 ≤ M₀) (hγ : 1 < γ)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hε : 0 ≤ ε) (hExh : ExhaustiveNodeRefinement T (globalMinVal P S₀ lx ux))
    (hConsist : LBConsistency T) (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) :
    Tendsto (fun t ↦ (T.tr t).lbReal) atTop (𝓝 (globalMinVal P S₀ lx ux)) := by
  classical
  let fStar := globalMinVal P S₀ lx ux
  have hle_f : ∀ t : ℕ, 1 ≤ t → (T.tr t).lbReal ≤ fStar := fun t ht ↦ by
    have hne := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hnonterm t ((terminated_iff _ _).mpr (Or.inl h))
    have h := lbStar_le_globalMinVal_of_not_terminated T hM₀ hγ hlx hcont hε ht (hnonterm t)
    rwa [lbStar_finite_of_pos_nonempty T ht hne, WithBot.coe_le_coe] at h
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_,
    fun b hb ↦ eventually_atTop.mpr ⟨1, fun t ht ↦ lt_of_le_of_lt (hle_f t ht) hb⟩⟩
  set δ : ℝ := fStar - a; have hδ : 0 < δ := sub_pos.mpr ha; by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ t ≥ N, (T.tr t).lbReal ≤ a := fun N ↦ by
    by_contra hnone; push Not at hnone; exact hnot (eventually_atTop.mpr ⟨N, fun t ht ↦ hnone t ht⟩)
  have hstep_freq : ∀ M : ℕ, ∃ t' ≥ M,
      stepNodeLB P lx ux
        (partitionResolution M₀ γ L_M (T.stepData t' (hnonterm t')).selected.level)
        (T.stepData t' (hnonterm t')).selected (T.stepData t' (hnonterm t')).flb ≤ a := by
    intro M
    have hcut : ∀ t' (b : Bool), ∃ Tcut : ℕ, ∀ t ≥ Tcut,
        let d := T.stepData t' (hnonterm t')
        let q := d.selected.child d.splitCoord b (stepNodeLB P lx ux
          (partitionResolution M₀ γ L_M d.selected.level) d.selected d.flb)
        q ∈ (T.tr (t' + 1)).active → q.lb ≤ (fStar : WithBot ℝ) → q ∉ (T.tr t).active := by
      intro t' b; let d := T.stepData t' (hnonterm t')
      let q := d.selected.child d.splitCoord b d.nodeLB
      by_cases hm : q ∈ (T.tr (t' + 1)).active
      · by_cases hl : q.lb ≤ (fStar : WithBot ℝ)
        · obtain ⟨tH, -, -, hT⟩ := exists_selected_time_of_le_fStar T hExh hnonterm hm hl
          exact ⟨tH + 1, fun t ht _ _ ↦ hT t ht⟩
        · exact ⟨0, fun _ _ _ hle ↦ absurd hle hl⟩
      · exact ⟨0, fun _ _ hmem _ ↦ absurd hmem hm⟩
    choose Tcut hTcut using hcut
    let Ncut := (Finset.range M).sup fun t' ↦ max (Tcut t' true) (Tcut t' false)
    obtain ⟨t, ht_ge, ht_le⟩ := hfreq (max Ncut 1)
    have ht_pos : 1 ≤ t := (le_max_right Ncut 1).trans ht_ge
    have hne := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hnonterm t ((terminated_iff _ _).mpr (Or.inl h))
    obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_mem_eq_inf' hne (fun p : OuterNode ds ↦ p.lb)
    have hq_lb : q.lb = ((T.tr t).lbReal : WithBot ℝ) := by
      rw [← hq_min, ← lbStar_eq_inf' T t hne, lbStar_finite_of_pos_nonempty T ht_pos hne]
    have hq_le_a : q.lb ≤ (a : WithBot ℝ) := hq_lb ▸ WithBot.coe_le_coe.mpr ht_le
    have hq_le_f : q.lb ≤ (fStar : WithBot ℝ) := hq_le_a.trans (WithBot.coe_le_coe.mpr ha.le)
    obtain ⟨t', ht', b, -, hq_succ, hq_eq⟩ := exists_created_step_of_active T t ht_pos q hq_mem
    have ht'_ge : M ≤ t' := by
      by_contra hlt
      have hle_sup := (Finset.le_sup (f := fun i ↦ max (Tcut i true) (Tcut i false))
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))).trans ((le_max_left Ncut 1).trans ht_ge)
      have hb_le : Tcut t' b ≤ t := by cases b <;> omega
      exact hTcut t' b t hb_le (hq_eq ▸ hq_succ) (hq_eq ▸ hq_le_f) (hq_eq ▸ hq_mem)
    exact ⟨t', ht'_ge, by rwa [hq_eq, OuterNode.child_lb, WithBot.coe_le_coe] at hq_le_a⟩
  choose nextStep hnext_ge hnext_le using hstep_freq
  let tSeq : ℕ → ℕ := Nat.rec (nextStep 0) (fun _ prev ↦ nextStep (prev + 1))
  have htSeq_mono : StrictMono tSeq :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hnext_ge (tSeq n + 1))
  have htSeq_le : ∀ n : ℕ, stepNodeLB P lx ux (partitionResolution M₀ γ L_M
      (T.stepData (tSeq n) (hnonterm (tSeq n))).selected.level)
      (T.stepData (tSeq n) (hnonterm (tSeq n))).selected
      (T.stepData (tSeq n) (hnonterm (tSeq n))).flb ≤ a := fun n ↦ by
    cases n with | zero => exact hnext_le 0 | succ n => exact hnext_le (tSeq n + 1)
  let η : ℝ := δ / (2 * ((K : ℝ) + 1)); have hη : 0 < η := by positivity
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hConsist hnonterm tSeq htSeq_mono η hη)
  let d := T.stepData (tSeq n) (hnonterm (tSeq n))
  have hnode_ge := nodeLB_ge_min_sub_consistency P lx ux hlx (partitionResolution_pos hM₀ hγ _)
    d.selected d.flb d.flb_continuousOn (fun s hs y hy ↦ globalMinVal_le_eval P S₀ lx ux hlx hcont
      (active_bounds_subset T (tSeq n) d.selected d.selected_mem hs) hy) (hn n le_rfl)
  have hK_eta : (K : ℝ) * η < δ := by
    calc (K : ℝ) * (δ / (2 * ((K : ℝ) + 1))) ≤ ((K : ℝ) + 1) * (δ / (2 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (lt_add_one (K : ℝ)).le (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  exact absurd (htSeq_le n) (not_le.mpr (lt_of_lt_of_le (by linarith) hnode_ge))

/-- Global convergence: under Assumptions 2–4 and partitionwise validity, along any
non-terminating execution trace with `0 ≤ ε`, both `LB^*` and `UB^*` converge to `f^*` and the
optimality gap `UB^* - LB^*` converges to `0`. -/
theorem global_convergence (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M) (hε : 0 ≤ ε)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hBranch : ExhaustiveBranching T)
    (hExh : ExhaustiveNodeRefinement T (globalMinVal P S₀ lx ux))
    (hConsist : LBConsistency T) (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) :
    Tendsto (fun t ↦ (T.tr t).lbStar) atTop (𝓝 (globalMinVal P S₀ lx ux : WithBot ℝ)) ∧
      Tendsto (fun t ↦ (T.tr t).ubStar) atTop (𝓝 (globalMinVal P S₀ lx ux : WithTop ℝ)) ∧
      Tendsto (fun t ↦ (T.tr t).lbReal) atTop (𝓝 (globalMinVal P S₀ lx ux)) ∧
      Tendsto (fun t ↦ (T.tr t).ubReal) atTop (𝓝 (globalMinVal P S₀ lx ux)) ∧
      Tendsto (fun t ↦ (T.tr t).ubReal - (T.tr t).lbReal) atTop (𝓝 0) := by
  have hlbReal := tendsto_lbReal_of_assumptions T hM₀ hγ hlx hcont hε hExh hConsist hnonterm
  have hubReal := tendsto_ubReal_of_assumptions T hM₀ hγ hLM hlx hcont hBranch hExh hnonterm
  exact ⟨((WithBot.continuous_coe.tendsto _).comp hlbReal).congr'
      (eventually_atTop.mpr ⟨1, fun t ht ↦ (lbStar_finite_of_pos_nonempty T ht
        (Finset.nonempty_iff_ne_empty.mpr fun h ↦
          hnonterm t ((terminated_iff _ _).mpr (Or.inl h)))).symm⟩),
    ((WithTop.continuous_coe.tendsto _).comp hubReal).congr'
      (eventually_atTop.mpr ⟨1, fun t ht ↦ (ubStar_finite_of_pos T hlx hcont ht).symm⟩),
    hlbReal, hubReal, by simpa using hubReal.sub hlbReal⟩

/-- Finite termination for any positive tolerance `ε > 0` under Assumptions 2–4 and
partitionwise validity. -/
theorem finite_termination_of_pos_tol (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M) (hε : 0 < ε)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hBranch : ExhaustiveBranching T)
    (hExh : ExhaustiveNodeRefinement T (globalMinVal P S₀ lx ux))
    (hConsist : LBConsistency T) :
    ∃ t : ℕ, 1 ≤ t ∧ terminated ε (T.tr t) ∧
      ∃ sStar xStar, (T.tr t).incumbent = some (sStar, xStar) ∧
        P.eval sStar xStar - globalMinVal P S₀ lx ux ≤ ε := by
  have hex : ∃ t : ℕ, terminated ε (T.tr t) := by
    by_contra hnonterm; push Not at hnonterm
    obtain ⟨t, ht⟩ := eventually_atTop.mp ((global_convergence T hM₀ hγ hLM hε.le hlx hcont
      hBranch hExh hConsist hnonterm).2.2.2.2 (Iio_mem_nhds hε))
    let t₁ := max t 1
    have hne := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hnonterm t₁ ((terminated_iff _ _).mpr (Or.inl h))
    exact hnonterm t₁ ((terminated_iff _ _).mpr (Or.inr ⟨(T.tr t₁).ubReal, (T.tr t₁).lbReal,
      ubStar_finite_of_pos T hlx hcont (le_max_right t 1),
      lbStar_finite_of_pos_nonempty T (le_max_right t 1) hne, (ht t₁ (le_max_left t 1)).le⟩))
  obtain ⟨t, hterm⟩ := hex
  have ht_pos : 1 ≤ t := by
    cases t
    · exact absurd (T.init_eq ▸ hterm) (not_terminated_init P S₀ ε)
    · omega
  obtain ⟨sStar, xStar, hinc⟩ := incumbent_isSome_of_pos T t ht_pos
  exact ⟨t, ht_pos, hterm, sStar, xStar, hinc,
    epsilon_global_optimality T hM₀ hγ hlx hcont hε.le hterm hinc⟩
end

end GlobalConvergence

end Papers.arxiv_2610_20539
