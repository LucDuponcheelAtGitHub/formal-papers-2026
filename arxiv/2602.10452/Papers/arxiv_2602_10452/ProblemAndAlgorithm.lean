module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin
   Bian, Tao Li, "Distributed Online Convex Optimization with Nonseparable Costs and
   Constraints", arXiv:2602.10452, https://arxiv.org/abs/2602.10452. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.BlockPrimalDual
public import PaperLib.Optimization.OnlineConvex.Consensus
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Regularity/Network Assumptions, and DOPBC Algorithm

Formalization of the distributed online constrained convex optimization setup with nonseparable
cost and constraint functions, the regularity and network consensus assumptions, and the
Distributed Online Primal-Dual with Belief Consensus (DOPBC) algorithm from Pan, Lei, Zuo, Bian,
and Li (`arXiv:2602.10452v2`).

## Main declarations

- **Action spaces and comparator sets**: `AgentSpace`, `JointSpace`, `jointActionSet`,
  `nonempty_jointActionSet`, `isClosed_jointActionSet`, `convex_jointActionSet`,
  `isCompact_jointActionSet`, `feasibleComparatorSet`, `isCompact_feasibleComparatorSet`,
  `exists_isMinOn_cumCost`.
- **Performance metrics**: `staticRegret`, `staticRegret_le_optimal_iff`,
  `cumConstraintViolation`, `signedConstraintSum`, `signedConstraintSum_le_cumConstraintViolation`,
  `cumConstraintViolation_nonneg`.
- **Network and regularity assumptions**: `IsGraphCompatible`, `IsNetworkConsensusMatrix`,
  `isNetworkConsensusMatrix_iff`, `IsRegularOnlineInstance`, `constraintNormBound`,
  `constraintNormBound_nonneg`, `norm_constraint_le_constraintNormBound`,
  `constraintNormBound_le`.
- **DOPBC operators and belief sequences**: `consensusPrimal`, `consensusDual`,
  `executedJointAction`, `primalPseudoGrad`, `norm_primalPseudoGrad_le`, `primalBeliefUpdate`,
  `primalBeliefUpdate_eq_metricProj`, `dualBeliefUpdate`, `unclippedDualBeliefUpdate`,
  `dualBeliefUpdate_eq_unclipped_of_le`, `dopbcPrimalSeq`, `dopbcDualSeq`,
  `dopbcConsensusPrimalSeq`, `dopbcConsensusDualSeq`, `dopbcActionSeq`.
- **Feasibility invariance and consensus mismatch**: `consensusPrimal_mem`, `consensusDual_mem`,
  `executedJointAction_mem`, `dopbcPrimalSeq_mem`, `dopbcDualSeq_mem`,
  `dopbcConsensusPrimalSeq_mem`, `dopbcConsensusDualSeq_mem`, `dopbcActionSeq_mem`,
  `norm_executedJointAction_sub_agentAvg_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`):

- Section 2: `AgentSpace`, `JointSpace`, `jointActionSet`,
  `feasibleComparatorSet`, `exists_isMinOn_cumCost`.
- Section 2, Definition 1: `staticRegret`, `staticRegret_le_optimal_iff`.
- Section 2, Definition 2: `cumConstraintViolation`, `signedConstraintSum`,
  `signedConstraintSum_le_cumConstraintViolation`.
- Section 3, Assumption 1: `IsRegularOnlineInstance`.
- Section 3, Assumption 2: `IsGraphCompatible`, `IsNetworkConsensusMatrix`.
- Section 3, Algorithm 1: `consensusPrimal`, `consensusDual`,
  `executedJointAction`, `primalPseudoGrad`, `primalBeliefUpdate`, `dualBeliefUpdate` and
  `unclippedDualBeliefUpdate`, and the 0-indexed sequences `dopbcPrimalSeq`, `dopbcDualSeq`,
  `dopbcConsensusPrimalSeq`, `dopbcConsensusDualSeq`, `dopbcActionSeq`.

## Formalization Notes

In `main.tex` (`arXiv:2602.10452v2`), Algorithm 1 writes the local dual update as projection
onto the nonnegative
orthant `ℝ^m_{≥ 0}`, whereas Assumption 1(3) and the convergence analysis
project onto the compact box `Λ = [0, Λ_max]^m`. Here `dualBeliefUpdate` projects onto
`Optimization.dualBox m Λ_max` in accordance with Assumption 1(3), while
`unclippedDualBeliefUpdate` formalizes the orthant projection and
`dualBeliefUpdate_eq_unclipped_of_le` characterizes their coincidence when pre-projection dual
coordinates do not exceed `Λ_max`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. Problem Formulation and Performance Metrics -/

section ProblemFormulation

/-- Local Euclidean action space `ℝ^{d_i}` for agent `i : Fin N`. -/
abbrev AgentSpace {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : Type :=
  EuclideanSpace ℝ (Fin (d i))

/-- Joint Euclidean action space `∏_{i=1}^N ℝ^{d_i}` equipped with the `ℓ²` product inner
product. -/
abbrev JointSpace {N : ℕ} (d : Fin N → ℕ) : Type :=
  PiLp 2 (AgentSpace d)

/-- Joint feasible action set `∏_{i=1}^N X_i` inside `JointSpace d`. -/
def jointActionSet {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) : Set (JointSpace d) :=
  Optimization.productSet X

/-- Definitional unfolding of `jointActionSet`. -/
theorem jointActionSet_def {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) :
    jointActionSet X = Optimization.productSet X := rfl

/-- Coordinatewise membership characterization of `jointActionSet`. -/
@[simp, grind =]
theorem mem_jointActionSet_iff {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {x : JointSpace d} :
    x ∈ jointActionSet X ↔ ∀ i : Fin N, x i ∈ X i := Iff.rfl

/-- `jointActionSet X` is nonempty whenever every factor `X i` is nonempty. -/
theorem nonempty_jointActionSet {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, (X i).Nonempty) :
    (jointActionSet X).Nonempty :=
  Optimization.nonempty_productSet_iff.mpr hX

/-- `jointActionSet X` is closed whenever every factor `X i` is closed. -/
theorem isClosed_jointActionSet {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, IsClosed (X i)) :
    IsClosed (jointActionSet X) :=
  Optimization.isClosed_productSet hX

/-- `jointActionSet X` is convex whenever every factor `X i` is convex. -/
theorem convex_jointActionSet {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (jointActionSet X) :=
  Optimization.convex_productSet hX

/-- `jointActionSet X` is compact whenever every factor `X i` is compact. -/
theorem isCompact_jointActionSet {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, IsCompact (X i)) :
    IsCompact (jointActionSet X) := by
  have hpi : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX
  have himg : WithLp.toLp 2 '' Set.pi Set.univ X = jointActionSet X := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ i ↦ h ▸ hy i (Set.mem_univ i), fun h ↦ ⟨x.ofLp, fun i _ ↦ h i, rfl⟩⟩
  rw [← himg]
  exact hpi.image (PiLp.continuous_toLp 2 (AgentSpace d))

/-- Fixed-comparator feasible set `{a ∈ jointActionSet X | ∀ t k, g t a k ≤ 0}` over horizon `T`.
-/
def feasibleComparatorSet {N m T : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m)) : Set (JointSpace d) :=
  {a ∈ jointActionSet X | ∀ (t : Fin T) (k : Fin m), g t a k ≤ 0}

/-- Definitional unfolding of `feasibleComparatorSet`. -/
theorem feasibleComparatorSet_def {N m T : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m)) :
    feasibleComparatorSet X g =
      {a ∈ jointActionSet X | ∀ (t : Fin T) (k : Fin m), g t a k ≤ 0} := rfl

/-- Membership characterization of `feasibleComparatorSet`. -/
@[simp, grind =]
theorem mem_feasibleComparatorSet_iff {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m)} {a : JointSpace d} :
    a ∈ feasibleComparatorSet X g ↔
      a ∈ jointActionSet X ∧ ∀ (t : Fin T) (k : Fin m), g t a k ≤ 0 := Iff.rfl

/-- `feasibleComparatorSet X g` is compact when every `X i` is compact and every `g t` is
continuous on `jointActionSet X`. -/
theorem isCompact_feasibleComparatorSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ i, IsCompact (X i)) (hg : ∀ t : Fin T, ContinuousOn (g t) (jointActionSet X)) :
    IsCompact (feasibleComparatorSet X g) := by
  have hcl : IsClosed (jointActionSet X) := isClosed_jointActionSet fun i ↦ (hX i).isClosed
  have heq : feasibleComparatorSet X g =
      jointActionSet X ∩ ⋂ (t : Fin T) (k : Fin m), {a ∈ jointActionSet X | g t a k ≤ 0} := by
    ext a
    simp only [mem_feasibleComparatorSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun t k ↦ ⟨ha, h t k⟩⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun t k ↦ (h t k).2⟩⟩
  rw [heq]
  refine (isCompact_jointActionSet hX).inter_right
    (isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ ?_)
  have hcont : ContinuousOn (fun a : JointSpace d ↦ g t a k) (jointActionSet X) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).comp_continuousOn (hg t)
  exact hcont.preimage_isClosed_of_isClosed hcl isClosed_Iic

/-- Existence of an optimal fixed feasible comparator minimizing cumulative cost over horizon `T`
when `X i` are compact, `f t` and `g t` are continuous on `jointActionSet X`, and
`feasibleComparatorSet X g` is nonempty. -/
theorem exists_isMinOn_cumCost {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {f : Fin T → JointSpace d → ℝ}
    {g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ i, IsCompact (X i)) (hf : ∀ t : Fin T, ContinuousOn (f t) (jointActionSet X))
    (hg : ∀ t : Fin T, ContinuousOn (g t) (jointActionSet X))
    (hne : (feasibleComparatorSet X g).Nonempty) :
    ∃ a_star ∈ feasibleComparatorSet X g,
      IsMinOn (fun a ↦ ∑ t : Fin T, f t a) (feasibleComparatorSet X g) a_star := by
  have hcont : ContinuousOn (fun a : JointSpace d ↦ ∑ t : Fin T, f t a)
      (feasibleComparatorSet X g) :=
    (continuousOn_finsetSum Finset.univ fun t _ ↦ hf t).mono fun _ ha ↦ ha.1
  exact (isCompact_feasibleComparatorSet hX hg).exists_isMinOn hne hcont

/-- Static regret `∑ t, f t (a t) - ∑ t, f t x_star` of action sequence `a` against a fixed
comparator `x_star`. -/
def staticRegret {N T : ℕ} {d : Fin N → ℕ} (f : Fin T → JointSpace d → ℝ)
    (a : Fin T → JointSpace d) (x_star : JointSpace d) : ℝ :=
  ∑ t : Fin T, f t (a t) - ∑ t : Fin T, f t x_star

/-- Definitional unfolding of `staticRegret`. -/
theorem staticRegret_def {N T : ℕ} {d : Fin N → ℕ} (f : Fin T → JointSpace d → ℝ)
    (a : Fin T → JointSpace d) (x_star : JointSpace d) :
    staticRegret f a x_star = ∑ t : Fin T, f t (a t) - ∑ t : Fin T, f t x_star := rfl

/-- Evaluation formula for `staticRegret`. -/
@[simp, grind =]
theorem staticRegret_apply {N T : ℕ} {d : Fin N → ℕ} (f : Fin T → JointSpace d → ℝ)
    (a : Fin T → JointSpace d) (x_star : JointSpace d) :
    staticRegret f a x_star = ∑ t : Fin T, f t (a t) - ∑ t : Fin T, f t x_star := rfl

/-- Characterization of cumulative-cost minimality on `S` via maximal static regret across `S`. -/
theorem staticRegret_le_optimal_iff {N T : ℕ} {d : Fin N → ℕ}
    (S : Set (JointSpace d)) (f : Fin T → JointSpace d → ℝ)
    (a : Fin T → JointSpace d) (a_star : JointSpace d) :
    (∀ x ∈ S, staticRegret f a x ≤ staticRegret f a a_star) ↔
      IsMinOn (fun x ↦ ∑ t : Fin T, f t x) S a_star := by
  simp only [staticRegret_def, sub_le_sub_iff_left, isMinOn_iff]

/-- Any comparator `x ∈ S` incurs at most the static regret of a cumulative-cost minimizer
`a_star` on `S`. -/
theorem staticRegret_le_of_isMinOn {N T : ℕ} {d : Fin N → ℕ}
    {S : Set (JointSpace d)} {f : Fin T → JointSpace d → ℝ}
    {a_star : JointSpace d} (hmin : IsMinOn (fun x ↦ ∑ t : Fin T, f t x) S a_star)
    (a : Fin T → JointSpace d) {x : JointSpace d} (hx : x ∈ S) :
    staticRegret f a x ≤ staticRegret f a a_star :=
  (staticRegret_le_optimal_iff S f a a_star).mpr hmin x hx

/-- Upper bound equivalence between static regret at an optimal comparator `a_star ∈ S` and
uniform static regret over `S`. -/
theorem staticRegret_isMinOn_le_iff {N T : ℕ} {d : Fin N → ℕ}
    {S : Set (JointSpace d)} {f : Fin T → JointSpace d → ℝ}
    {a_star : JointSpace d} (ha_star : a_star ∈ S)
    (hmin : IsMinOn (fun x ↦ ∑ t : Fin T, f t x) S a_star)
    (a : Fin T → JointSpace d) (B : ℝ) :
    staticRegret f a a_star ≤ B ↔ ∀ x ∈ S, staticRegret f a x ≤ B :=
  ⟨fun h _ hx ↦ (staticRegret_le_of_isMinOn hmin a hx).trans h, fun h ↦ h a_star ha_star⟩

/-- Cumulative constraint violation `∑ t, max (g t (a t) k) 0` for constraint index `k`. -/
def cumConstraintViolation {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) : ℝ :=
  ∑ t : Fin T, max (g t (a t) k) 0

/-- Definitional unfolding of `cumConstraintViolation`. -/
theorem cumConstraintViolation_def {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    cumConstraintViolation g a k = ∑ t : Fin T, max (g t (a t) k) 0 := rfl

/-- Evaluation formula for `cumConstraintViolation`. -/
@[simp, grind =]
theorem cumConstraintViolation_apply {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    cumConstraintViolation g a k = ∑ t : Fin T, max (g t (a t) k) 0 := rfl

/-- Signed constraint sum `∑ t, g t (a t) k` for constraint index `k`. -/
def signedConstraintSum {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) : ℝ :=
  ∑ t : Fin T, g t (a t) k

/-- Definitional unfolding of `signedConstraintSum`. -/
theorem signedConstraintSum_def {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    signedConstraintSum g a k = ∑ t : Fin T, g t (a t) k := rfl

/-- Evaluation formula for `signedConstraintSum`. -/
@[simp, grind =]
theorem signedConstraintSum_apply {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    signedConstraintSum g a k = ∑ t : Fin T, g t (a t) k := rfl

/-- The signed constraint sum is bounded above by the cumulative constraint violation. -/
theorem signedConstraintSum_le_cumConstraintViolation {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    signedConstraintSum g a k ≤ cumConstraintViolation g a k :=
  Finset.sum_le_sum fun t _ ↦ le_max_left (g t (a t) k) 0

/-- Cumulative constraint violation is always nonnegative. -/
theorem cumConstraintViolation_nonneg {N m T : ℕ} {d : Fin N → ℕ}
    (g : Fin T → JointSpace d → EuclideanSpace ℝ (Fin m))
    (a : Fin T → JointSpace d) (k : Fin m) :
    0 ≤ cumConstraintViolation g a k :=
  Finset.sum_nonneg fun t _ ↦ le_max_right (g t (a t) k) 0

end ProblemFormulation

/-! ### 2. Network and Regularity Assumptions -/

section Assumptions

/-- Compatibility of a weight matrix `W` with an undirected graph `G`: off-diagonal entries vanish
on non-adjacent pairs. -/
def IsGraphCompatible {N : ℕ} (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0

/-- Definitional unfolding of `IsGraphCompatible`. -/
theorem isGraphCompatible_def {N : ℕ} (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsGraphCompatible G W ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0 := Iff.rfl

/-- Characterization of `IsGraphCompatible`. -/
@[simp, grind =]
theorem isGraphCompatible_iff {N : ℕ} (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsGraphCompatible G W ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0 := Iff.rfl

/-- Network consensus matrix predicate: `G` is connected, `W` is compatible with `G`, doubly
stochastic, and positive semidefinite, and its second-largest eigenvalue is at most `σ < 1`. -/
structure IsNetworkConsensusMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    (W : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) : Prop where
  /-- The underlying communication graph is connected. -/
  connected : G.Connected
  /-- `W` vanishes on non-adjacent off-diagonal pairs. -/
  compatible : IsGraphCompatible G W
  /-- `W` is doubly stochastic. -/
  doublyStochastic : W ∈ doublyStochastic ℝ (Fin N)
  /-- `W` is symmetric positive semidefinite. -/
  posSemidef : W.PosSemidef
  /-- The second-largest eigenvalue of `W` is at most `σ`. -/
  secondLargestEigenvalueMax_le :
    Optimization.secondLargestEigenvalueMax W posSemidef.isHermitian ≤ σ
  /-- The spectral gap parameter `σ` is strictly less than `1`. -/
  spectral_gap_lt_one : σ < 1

/-- Equivalence between `IsNetworkConsensusMatrix G W σ` and its unfolded conjunction. -/
theorem isNetworkConsensusMatrix_iff {N : ℕ} {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ} :
    IsNetworkConsensusMatrix G W σ ↔
      G.Connected ∧ IsGraphCompatible G W ∧ W ∈ doublyStochastic ℝ (Fin N) ∧
        ∃ hPSD : W.PosSemidef,
          Optimization.secondLargestEigenvalueMax W hPSD.isHermitian ≤ σ ∧ σ < 1 :=
  ⟨fun h ↦ ⟨h.connected, h.compatible, h.doublyStochastic, h.posSemidef,
    h.secondLargestEigenvalueMax_le, h.spectral_gap_lt_one⟩,
   fun ⟨hc, hcomp, hds, hpsd, hle, hlt⟩ ↦ ⟨hc, hcomp, hds, hpsd, hle, hlt⟩⟩

/-- For any `IsNetworkConsensusMatrix`, the second-largest eigenvalue of `W` is nonnegative. -/
theorem IsNetworkConsensusMatrix.secondLargestEigenvalueMax_nonneg {N : ℕ}
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) :
    0 ≤ Optimization.secondLargestEigenvalueMax W hW.posSemidef.isHermitian :=
  Optimization.secondLargestEigenvalueMax_nonneg hW.posSemidef

/-- For any `IsNetworkConsensusMatrix G W σ`, the spectral bound `σ` is nonnegative. -/
theorem IsNetworkConsensusMatrix.nonneg_sigma {N : ℕ} {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ} (hW : IsNetworkConsensusMatrix G W σ) :
    0 ≤ σ :=
  hW.secondLargestEigenvalueMax_nonneg.trans hW.secondLargestEigenvalueMax_le

/-- Entries of a network consensus matrix are nonnegative. -/
theorem IsNetworkConsensusMatrix.nonneg_entry {N : ℕ} {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ} (hW : IsNetworkConsensusMatrix G W σ) (i j : Fin N) :
    0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic hW.doublyStochastic

/-- Each row of a network consensus matrix sums to `1`. -/
theorem IsNetworkConsensusMatrix.row_sum_eq_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ} (hW : IsNetworkConsensusMatrix G W σ) (i : Fin N) :
    ∑ j : Fin N, W i j = 1 :=
  sum_row_of_mem_doublyStochastic hW.doublyStochastic i

/-- Each column of a network consensus matrix sums to `1`. -/
theorem IsNetworkConsensusMatrix.col_sum_eq_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ} (hW : IsNetworkConsensusMatrix G W σ) (j : Fin N) :
    ∑ i : Fin N, W i j = 1 :=
  sum_col_of_mem_doublyStochastic hW.doublyStochastic j

/-- Regularity assumptions on action sets, time-varying cost/constraint functions, gradient and
Jacobian bounds, and dual box radius over horizon `T`. -/
structure IsRegularOnlineInstance {N m : ℕ} (T : ℕ) {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (D G_f G_g Λ_max : ℝ) : Prop where
  /-- Each agent's local action set is nonempty. -/
  action_nonempty : ∀ i, (X i).Nonempty
  /-- Each agent's local action set is compact. -/
  action_compact : ∀ i, IsCompact (X i)
  /-- Each agent's local action set is convex. -/
  action_convex : ∀ i, Convex ℝ (X i)
  /-- The diameter bound `D` is nonnegative. -/
  diameter_nonneg : 0 ≤ D
  /-- The Euclidean diameter of `jointActionSet X` is bounded by `D`. -/
  diameter_bound : ∀ x ∈ jointActionSet X, ∀ y ∈ jointActionSet X, ‖x - y‖ ≤ D
  /-- Each cost function `f t` (`t < T`) is convex on `jointActionSet X`. -/
  cost_convex : ∀ t < T, ConvexOn ℝ (jointActionSet X) (f t)
  /-- Each constraint component `g t · k` (`t < T`) is convex on `jointActionSet X`. -/
  constraint_convex : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ (jointActionSet X) (fun x ↦ g t x k)
  /-- Each cost function `f t` (`t < T`) is differentiable on `jointActionSet X`. -/
  cost_diff : ∀ t < T, ∀ x ∈ jointActionSet X, DifferentiableAt ℝ (f t) x
  /-- Each constraint component `g t · k` (`t < T`) is differentiable on `jointActionSet X`. -/
  constraint_diff :
    ∀ t < T, ∀ k : Fin m, ∀ x ∈ jointActionSet X, DifferentiableAt ℝ (fun z ↦ g t z k) x
  /-- Uniform gradient norm bound `G_f` for `f t` (`t < T`) on `jointActionSet X`. -/
  cost_grad_bound : ∀ t < T, ∀ x ∈ jointActionSet X, ‖gradient (f t) x‖ ≤ G_f
  /-- Uniform Frobenius Jacobian norm bound `G_g` for `g t` (`t < T`) on `jointActionSet X`. -/
  constraint_jac_bound :
    ∀ t < T, ∀ x ∈ jointActionSet X, ∑ k : Fin m, ‖gradient (fun z ↦ g t z k) x‖ ^ 2 ≤ G_g ^ 2
  /-- Nonnegativity of the gradient and Jacobian bounds `G_f` and `G_g`. -/
  grad_bounds_nonneg : 0 ≤ G_f ∧ 0 ≤ G_g
  /-- Nonnegativity of the dual box upper bound `Λ_max`. -/
  dual_bound_nonneg : 0 ≤ Λ_max

/-- Under `IsRegularOnlineInstance`, `jointActionSet X` is nonempty. -/
theorem IsRegularOnlineInstance.nonempty_jointActionSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    (jointActionSet X).Nonempty :=
  Papers.arxiv_2602_10452.nonempty_jointActionSet h.action_nonempty

/-- Under `IsRegularOnlineInstance`, `jointActionSet X` is closed. -/
theorem IsRegularOnlineInstance.isClosed_jointActionSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    IsClosed (jointActionSet X) :=
  Papers.arxiv_2602_10452.isClosed_jointActionSet fun i ↦ (h.action_compact i).isClosed

/-- Under `IsRegularOnlineInstance`, `jointActionSet X` is convex. -/
theorem IsRegularOnlineInstance.convex_jointActionSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    Convex ℝ (jointActionSet X) :=
  Papers.arxiv_2602_10452.convex_jointActionSet h.action_convex

/-- Under `IsRegularOnlineInstance`, `jointActionSet X` is compact. -/
theorem IsRegularOnlineInstance.isCompact_jointActionSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    IsCompact (jointActionSet X) :=
  Papers.arxiv_2602_10452.isCompact_jointActionSet h.action_compact

/-- Under `IsRegularOnlineInstance`, `f t` is continuous on `jointActionSet X` for every
`t < T`. -/
theorem IsRegularOnlineInstance.continuous_cost {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {t : ℕ} (ht : t < T) : ContinuousOn (f t) (jointActionSet X) :=
  fun x hx ↦ (h.cost_diff t ht x hx).continuousAt.continuousWithinAt

/-- Under `IsRegularOnlineInstance`, `g t` is continuous on `jointActionSet X` for every
`t < T`. -/
theorem IsRegularOnlineInstance.continuous_constraint {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {t : ℕ} (ht : t < T) : ContinuousOn (g t) (jointActionSet X) := by
  intro x hx
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.comp_continuousWithinAt ?_
  exact continuousWithinAt_pi.mpr fun k ↦
    (h.constraint_diff t ht k x hx).continuousAt.continuousWithinAt

/-- Canonical finite-horizon supremum of `‖g t x‖` over `t < T` and `x ∈ jointActionSet X`
(including `0` so the set is always nonempty and nonnegative). -/
noncomputable def constraintNormBound {N m : ℕ} (T : ℕ) {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x ∈ jointActionSet X, r = ‖g t x‖}

/-- Definitional unfolding of `constraintNormBound`. -/
theorem constraintNormBound_def {N m : ℕ} (T : ℕ) {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) :
    constraintNormBound T X g =
      sSup {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x ∈ jointActionSet X, r = ‖g t x‖} := rfl

private lemma bddAbove_constraintNormSet {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x ∈ jointActionSet X, r = ‖g t x‖} := by
  have hS_cp : IsCompact (jointActionSet X) := h.isCompact_jointActionSet
  have hstep : ∀ s : Fin T, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ jointActionSet X, ‖g s.val x‖ ≤ M := by
    intro s
    have hcont : ContinuousOn (fun x ↦ ‖g s.val x‖) (jointActionSet X) :=
      (h.continuous_constraint s.isLt).norm
    obtain ⟨x_max, _, hmax⟩ := hS_cp.exists_isMaxOn h.nonempty_jointActionSet hcont
    exact ⟨‖g s.val x_max‖, norm_nonneg _, fun x hx ↦ hmax hx⟩
  choose M hM_nn hM_le using hstep
  refine ⟨∑ s : Fin T, M s, ?_⟩
  rintro r (rfl | ⟨t, ht, x, hx, rfl⟩)
  · exact Finset.sum_nonneg fun s _ ↦ hM_nn s
  · let s0 : Fin T := ⟨t, ht⟩
    calc ‖g t x‖ ≤ M s0 := hM_le s0 x hx
      _ ≤ ∑ s : Fin T, M s :=
        Finset.single_le_sum (fun s _ ↦ hM_nn s) (Finset.mem_univ s0)

/-- `constraintNormBound` is always nonnegative. -/
theorem constraintNormBound_nonneg {N m : ℕ} (T : ℕ) {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) :
    0 ≤ constraintNormBound T X g := by
  by_cases hbdd : BddAbove {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x ∈ jointActionSet X, r = ‖g t x‖}
  · exact le_csSup hbdd (Or.inl rfl)
  · rw [constraintNormBound, Real.sSup_of_not_bddAbove hbdd]

/-- Under `IsRegularOnlineInstance`, `‖g t x‖ ≤ constraintNormBound T X g` for all `t < T` and
`x ∈ jointActionSet X`. -/
theorem norm_constraint_le_constraintNormBound {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (h : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {t : ℕ} (ht : t < T) {x : JointSpace d} (hx : x ∈ jointActionSet X) :
    ‖g t x‖ ≤ constraintNormBound T X g :=
  le_csSup (bddAbove_constraintNormSet h) (Or.inr ⟨t, ht, x, hx, rfl⟩)

/-- Any nonnegative uniform upper bound `G_val` on `‖g t x‖` over `t < T` and `x ∈ jointActionSet X`
bounds `constraintNormBound T X g`. -/
theorem constraintNormBound_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {G_val : ℝ}
    (hG : 0 ≤ G_val) (hle : ∀ t < T, ∀ x ∈ jointActionSet X, ‖g t x‖ ≤ G_val) :
    constraintNormBound T X g ≤ G_val := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨t, ht, x, hx, rfl⟩)
  · exact hG
  · exact hle t ht x hx

end Assumptions

/-! ### 3. DOPBC Algorithm Updates and Iterates -/

section Algorithm

/-- Network-wide consensus step on primal belief profiles via `Matrix.kronIdMap W`. -/
noncomputable def consensusPrimal {N : ℕ} {d : Fin N → ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ JointSpace d) : PiLp 2 fun _ : Fin N ↦ JointSpace d :=
  Matrix.kronIdMap W x

/-- Definitional unfolding of `consensusPrimal`. -/
theorem consensusPrimal_def {N : ℕ} {d : Fin N → ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    consensusPrimal W x = Matrix.kronIdMap W x := rfl

/-- Coordinatewise consensus formula for `consensusPrimal`. -/
@[simp, grind =]
theorem consensusPrimal_apply {N : ℕ} {d : Fin N → ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ JointSpace d) (i : Fin N) :
    consensusPrimal W x i = ∑ j : Fin N, W i j • x j :=
  Matrix.kronIdMap_apply W x i

/-- Network-wide consensus step on dual belief profiles via `Matrix.kronIdMap W`. -/
noncomputable def consensusDual {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)) :
    PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m) :=
  Matrix.kronIdMap W lam

/-- Definitional unfolding of `consensusDual`. -/
theorem consensusDual_def {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)) :
    consensusDual W lam = Matrix.kronIdMap W lam := rfl

/-- Coordinatewise consensus formula for `consensusDual`. -/
@[simp, grind =]
theorem consensusDual_apply {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    consensusDual W lam i = ∑ j : Fin N, W i j • lam j :=
  Matrix.kronIdMap_apply W lam i

/-- Executed joint action assembled from each agent `i`'s own block `(xhat i) i`. -/
def executedJointAction {N : ℕ} {d : Fin N → ℕ}
    (xhat : PiLp 2 fun _ : Fin N ↦ JointSpace d) : JointSpace d :=
  WithLp.toLp 2 fun i ↦ (xhat i) i

/-- Definitional unfolding of `executedJointAction`. -/
theorem executedJointAction_def {N : ℕ} {d : Fin N → ℕ}
    (xhat : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    executedJointAction xhat = WithLp.toLp 2 fun i ↦ (xhat i) i := rfl

/-- Block evaluation of `executedJointAction`. -/
@[simp, grind =]
theorem executedJointAction_apply {N : ℕ} {d : Fin N → ℕ}
    (xhat : PiLp 2 fun _ : Fin N ↦ JointSpace d) (i : Fin N) :
    executedJointAction xhat i = (xhat i) i := rfl

/-- Agent `i`'s primal Lagrangian pseudo-gradient
`∇_i f_t(xhat_i) + ∑ k, lamhat_i k • ∇_i g_{k,t}(xhat_i)`. -/
noncomputable def primalPseudoGrad {N m : ℕ} {d : Fin N → ℕ}
    (f_t : JointSpace d → ℝ) (g_t : JointSpace d → EuclideanSpace ℝ (Fin m))
    (i : Fin N) (xhat_i : JointSpace d) (lamhat_i : EuclideanSpace ℝ (Fin m)) :
    AgentSpace d i :=
  Optimization.blockGradient f_t i xhat_i +
    ∑ k : Fin m, lamhat_i k • Optimization.blockGradient (fun z ↦ g_t z k) i xhat_i

/-- Definitional unfolding of `primalPseudoGrad`. -/
theorem primalPseudoGrad_def {N m : ℕ} {d : Fin N → ℕ}
    (f_t : JointSpace d → ℝ) (g_t : JointSpace d → EuclideanSpace ℝ (Fin m))
    (i : Fin N) (xhat_i : JointSpace d) (lamhat_i : EuclideanSpace ℝ (Fin m)) :
    primalPseudoGrad f_t g_t i xhat_i lamhat_i =
      Optimization.blockGradient f_t i xhat_i +
        ∑ k : Fin m, lamhat_i k • Optimization.blockGradient (fun z ↦ g_t z k) i xhat_i := rfl

/-- Scalar coordinate evaluation of `primalPseudoGrad`. -/
@[simp, grind =]
theorem primalPseudoGrad_apply {N m : ℕ} {d : Fin N → ℕ}
    (f_t : JointSpace d → ℝ) (g_t : JointSpace d → EuclideanSpace ℝ (Fin m))
    (i : Fin N) (xhat_i : JointSpace d) (lamhat_i : EuclideanSpace ℝ (Fin m))
    (r : Fin (d i)) :
    primalPseudoGrad f_t g_t i xhat_i lamhat_i r =
      Optimization.blockGradient f_t i xhat_i r +
        ∑ k : Fin m, lamhat_i k * Optimization.blockGradient (fun z ↦ g_t z k) i xhat_i r := by
  simp [primalPseudoGrad_def]

/-- Norm bound `‖primalPseudoGrad f_t g_t i xhat_i lamhat_i‖ ≤ G_f + √m * Λ_max * G_g` when
`lamhat_i ∈ Optimization.dualBox m Λ_max`. -/
theorem norm_primalPseudoGrad_le {N m : ℕ} {d : Fin N → ℕ} {Λ_max G_f G_g : ℝ}
    (hΛ : 0 ≤ Λ_max) (hGg : 0 ≤ G_g)
    (f_t : JointSpace d → ℝ) (g_t : JointSpace d → EuclideanSpace ℝ (Fin m))
    (i : Fin N) (xhat_i : JointSpace d) {lamhat_i : EuclideanSpace ℝ (Fin m)}
    (hlam : lamhat_i ∈ Optimization.dualBox m Λ_max)
    (hf : ‖gradient f_t xhat_i‖ ≤ G_f)
    (hg : ∑ k : Fin m, ‖gradient (fun z ↦ g_t z k) xhat_i‖ ^ 2 ≤ G_g ^ 2) :
    ‖primalPseudoGrad f_t g_t i xhat_i lamhat_i‖ ≤ G_f + Real.sqrt m * Λ_max * G_g :=
  Optimization.norm_blockPseudoGradient_le hΛ hGg f_t (fun k z ↦ g_t z k) i xhat_i hlam hf hg

/-- Blockwise projected primal belief update: projects block `i` of `xhat_i - α • d_i` onto
`X i` and preserves all other blocks `j ≠ i`. -/
noncomputable def primalBeliefUpdate {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (α : ℝ) (i : Fin N)
    (xhat_i : JointSpace d) (d_i : AgentSpace d i) : JointSpace d :=
  WithLp.toLp 2 fun j ↦
    if h : j = i then h ▸ Optimization.metricProj (X i) (xhat_i i - α • d_i) else xhat_i j

/-- Definitional unfolding of `primalBeliefUpdate`. -/
theorem primalBeliefUpdate_def {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (α : ℝ) (i : Fin N)
    (xhat_i : JointSpace d) (d_i : AgentSpace d i) :
    primalBeliefUpdate X α i xhat_i d_i =
      WithLp.toLp 2 fun j ↦
        if h : j = i then h ▸ Optimization.metricProj (X i) (xhat_i i - α • d_i)
        else xhat_i j := rfl

/-- Blockwise evaluation of `primalBeliefUpdate`. -/
@[simp, grind =]
theorem primalBeliefUpdate_apply {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (α : ℝ) (i : Fin N)
    (xhat_i : JointSpace d) (d_i : AgentSpace d i) (j : Fin N) :
    primalBeliefUpdate X α i xhat_i d_i j =
      if h : j = i then h ▸ Optimization.metricProj (X i) (xhat_i i - α • d_i) else xhat_i j := rfl

/-- Updated-block evaluation of `primalBeliefUpdate`. -/
theorem primalBeliefUpdate_apply_self {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (α : ℝ) (i : Fin N)
    (xhat_i : JointSpace d) (d_i : AgentSpace d i) :
    primalBeliefUpdate X α i xhat_i d_i i =
      Optimization.metricProj (X i) (xhat_i i - α • d_i) := by
  simp

/-- Unchanged-block evaluation of `primalBeliefUpdate` for `j ≠ i`. -/
theorem primalBeliefUpdate_apply_of_ne {N : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (α : ℝ) {i j : Fin N} (hij : j ≠ i)
    (xhat_i : JointSpace d) (d_i : AgentSpace d i) :
    primalBeliefUpdate X α i xhat_i d_i j = xhat_i j := by
  simp [hij]

/-- Feasibility preservation of `primalBeliefUpdate` on `jointActionSet X`. -/
theorem primalBeliefUpdate_mem {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {i : Fin N}
    (hX_ne : (X i).Nonempty) (hX_cl : IsClosed (X i)) (hX_conv : Convex ℝ (X i))
    (α : ℝ) {xhat_i : JointSpace d} (hxhat : xhat_i ∈ jointActionSet X)
    (d_i : AgentSpace d i) :
    primalBeliefUpdate X α i xhat_i d_i ∈ jointActionSet X := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp [Optimization.metricProj_mem hX_ne hX_cl hX_conv]
  · simp [hj, hxhat j]

/-- Equivalence between blockwise `primalBeliefUpdate` and full-space metric projection onto
`jointActionSet X` along `-α • Optimization.blockSingle i d_i`. -/
theorem primalBeliefUpdate_eq_metricProj {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    (hX_ne : ∀ j, (X j).Nonempty) (hX_cl : ∀ j, IsClosed (X j))
    (hX_conv : ∀ j, Convex ℝ (X j))
    {xhat_i : JointSpace d} (hxhat : xhat_i ∈ jointActionSet X)
    (α : ℝ) (i : Fin N) (d_i : AgentSpace d i) :
    primalBeliefUpdate X α i xhat_i d_i =
      Optimization.metricProj (jointActionSet X)
        (xhat_i - α • Optimization.blockSingle i d_i) := by
  have hX : ∀ k, (X k).Nonempty ∧ IsClosed (X k) ∧ Convex ℝ (X k) :=
    fun k ↦ ⟨hX_ne k, hX_cl k, hX_conv k⟩
  ext j
  rw [jointActionSet_def, Optimization.metricProj_productSet_sub_blockSingle hX hxhat α i d_i j,
    primalBeliefUpdate_apply]

/-- Box-projected dual belief update onto `Optimization.dualBox m Λ_max`. -/
noncomputable def dualBeliefUpdate {m : ℕ} (Λ_max α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Optimization.metricProj (Optimization.dualBox m Λ_max) (lamhat_i + α • g_val)

/-- Definitional unfolding of `dualBeliefUpdate`. -/
theorem dualBeliefUpdate_def {m : ℕ} (Λ_max α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) :
    dualBeliefUpdate Λ_max α lamhat_i g_val =
      Optimization.metricProj (Optimization.dualBox m Λ_max) (lamhat_i + α • g_val) := rfl

/-- Coordinatewise formula for `dualBeliefUpdate` when `0 ≤ Λ_max`. -/
@[simp, grind =]
theorem dualBeliefUpdate_apply {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    dualBeliefUpdate Λ_max α lamhat_i g_val k =
      max (min (lamhat_i k + α * g_val k) Λ_max) 0 := by
  rw [dualBeliefUpdate_def, Optimization.metricProj_dualBox_apply hΛ, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]

/-- Membership of `dualBeliefUpdate` in `Optimization.dualBox m Λ_max` when `0 ≤ Λ_max`. -/
theorem dualBeliefUpdate_mem {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) :
    dualBeliefUpdate Λ_max α lamhat_i g_val ∈ Optimization.dualBox m Λ_max :=
  Optimization.metricProj_mem (Optimization.nonempty_dualBox hΛ)
    (Optimization.isClosed_dualBox m Λ_max) (Optimization.convex_dualBox m Λ_max) _

/-- Orthant-projected dual belief update onto `ℝ^m_{≥ 0}` without upper box clipping. -/
noncomputable def unclippedDualBeliefUpdate {m : ℕ} (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Optimization.metricProj (Optimization.productSet fun _ : Fin m ↦ Set.Ici (0 : ℝ))
    (lamhat_i + α • g_val)

/-- Definitional unfolding of `unclippedDualBeliefUpdate`. -/
theorem unclippedDualBeliefUpdate_def {m : ℕ} (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) :
    unclippedDualBeliefUpdate α lamhat_i g_val =
      Optimization.metricProj (Optimization.productSet fun _ : Fin m ↦ Set.Ici (0 : ℝ))
        (lamhat_i + α • g_val) := rfl

private lemma metricProj_Ici_zero (t : ℝ) :
    Optimization.metricProj (Set.Ici (0 : ℝ)) t = max t 0 := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0)]
  refine ⟨le_max_right t 0, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ht hy
  · rw [max_eq_left ht, sub_self, zero_mul]

/-- Coordinatewise formula for `unclippedDualBeliefUpdate`. -/
@[simp, grind =]
theorem unclippedDualBeliefUpdate_apply {m : ℕ} (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    unclippedDualBeliefUpdate α lamhat_i g_val k = max (lamhat_i k + α * g_val k) 0 := by
  rw [unclippedDualBeliefUpdate_def,
    Optimization.metricProj_productSet (fun _ ↦ ⟨0, le_rfl⟩) (fun _ ↦ isClosed_Ici)
      (fun _ ↦ convex_Ici 0),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, metricProj_Ici_zero]

/-- Nonnegativity of every coordinate of `unclippedDualBeliefUpdate`. -/
theorem unclippedDualBeliefUpdate_nonneg {m : ℕ} (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    0 ≤ unclippedDualBeliefUpdate α lamhat_i g_val k := by
  rw [unclippedDualBeliefUpdate_apply]
  exact le_max_right _ 0

/-- Agreement of `dualBeliefUpdate` and `unclippedDualBeliefUpdate` when pre-projection dual
coordinates do not exceed `Λ_max`. -/
theorem dualBeliefUpdate_eq_unclipped_of_le {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) (α : ℝ)
    (lamhat_i g_val : EuclideanSpace ℝ (Fin m))
    (hunclip : ∀ k : Fin m, lamhat_i k + α * g_val k ≤ Λ_max) :
    dualBeliefUpdate Λ_max α lamhat_i g_val = unclippedDualBeliefUpdate α lamhat_i g_val := by
  ext k
  rw [dualBeliefUpdate_apply hΛ, unclippedDualBeliefUpdate_apply, min_eq_left (hunclip k)]

mutual
  /-- 0-indexed sequence of local primal belief profiles `t ↦ x_t` generated by DOPBC. -/
  noncomputable def dopbcPrimalSeq {N m : ℕ} {d : Fin N → ℕ}
      (X : ∀ i : Fin N, Set (AgentSpace d i))
      (f : ℕ → JointSpace d → ℝ)
      (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
      (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
      (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
      ℕ → PiLp 2 fun _ : Fin N ↦ JointSpace d
    | 0 => x₀
    | t + 1 =>
      let xhat := consensusPrimal W (dopbcPrimalSeq X f g W α Λ_max x₀ t)
      let lamhat := consensusDual W (dopbcDualSeq X f g W α Λ_max x₀ t)
      WithLp.toLp 2 fun i ↦
        primalBeliefUpdate X (α t) i (xhat i)
          (primalPseudoGrad (f t) (g t) i (xhat i) (lamhat i))

  /-- 0-indexed sequence of local dual belief profiles `t ↦ λ_t` generated by DOPBC. -/
  noncomputable def dopbcDualSeq {N m : ℕ} {d : Fin N → ℕ}
      (X : ∀ i : Fin N, Set (AgentSpace d i))
      (f : ℕ → JointSpace d → ℝ)
      (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
      (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
      (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
      ℕ → PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)
    | 0 => 0
    | t + 1 =>
      let xhat := consensusPrimal W (dopbcPrimalSeq X f g W α Λ_max x₀ t)
      let lamhat := consensusDual W (dopbcDualSeq X f g W α Λ_max x₀ t)
      WithLp.toLp 2 fun i ↦
        dualBeliefUpdate Λ_max (α t) (lamhat i) (g t (xhat i))
end

/-- 0-indexed sequence of consensus primal belief profiles `t ↦ xhat_t = consensusPrimal W x_t`
generated by DOPBC. -/
noncomputable def dopbcConsensusPrimalSeq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    PiLp 2 fun _ : Fin N ↦ JointSpace d :=
  consensusPrimal W (dopbcPrimalSeq X f g W α Λ_max x₀ t)

/-- 0-indexed sequence of consensus dual belief profiles `t ↦ lamhat_t = consensusDual W λ_t`
generated by DOPBC. -/
noncomputable def dopbcConsensusDualSeq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m) :=
  consensusDual W (dopbcDualSeq X f g W α Λ_max x₀ t)

/-- 0-indexed sequence of executed joint actions `t ↦ a_t` generated by DOPBC. -/
noncomputable def dopbcActionSeq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) : JointSpace d :=
  executedJointAction (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t)

/-- Initial condition `dopbcPrimalSeq ... 0 = x₀`. -/
@[simp]
theorem dopbcPrimalSeq_zero {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    dopbcPrimalSeq X f g W α Λ_max x₀ 0 = x₀ := rfl

/-- One-step recursion for `dopbcPrimalSeq`. -/
@[simp]
theorem dopbcPrimalSeq_succ {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcPrimalSeq X f g W α Λ_max x₀ (t + 1) =
      WithLp.toLp 2 fun i ↦
        primalBeliefUpdate X (α t) i
          (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
          (primalPseudoGrad (f t) (g t) i
            (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
            (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i)) := rfl

/-- Initial condition `dopbcDualSeq ... 0 = 0`. -/
@[simp]
theorem dopbcDualSeq_zero {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    dopbcDualSeq X f g W α Λ_max x₀ 0 = 0 := rfl

/-- One-step recursion for `dopbcDualSeq`. -/
@[simp]
theorem dopbcDualSeq_succ {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcDualSeq X f g W α Λ_max x₀ (t + 1) =
      WithLp.toLp 2 fun i ↦
        dualBeliefUpdate Λ_max (α t)
          (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i)
          (g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)) := rfl

/-- Definitional unfolding of `dopbcConsensusPrimalSeq`. -/
theorem dopbcConsensusPrimalSeq_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t =
      consensusPrimal W (dopbcPrimalSeq X f g W α Λ_max x₀ t) := rfl

/-- Agentwise consensus formula for `dopbcConsensusPrimalSeq`. -/
@[simp]
theorem dopbcConsensusPrimalSeq_apply {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) (i : Fin N) :
    dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i =
      ∑ j : Fin N, W i j • dopbcPrimalSeq X f g W α Λ_max x₀ t j :=
  consensusPrimal_apply W _ i

/-- Definitional unfolding of `dopbcConsensusDualSeq`. -/
theorem dopbcConsensusDualSeq_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcConsensusDualSeq X f g W α Λ_max x₀ t =
      consensusDual W (dopbcDualSeq X f g W α Λ_max x₀ t) := rfl

/-- Agentwise consensus formula for `dopbcConsensusDualSeq`. -/
@[simp]
theorem dopbcConsensusDualSeq_apply {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) (i : Fin N) :
    dopbcConsensusDualSeq X f g W α Λ_max x₀ t i =
      ∑ j : Fin N, W i j • dopbcDualSeq X f g W α Λ_max x₀ t j :=
  consensusDual_apply W _ i

/-- Definitional unfolding of `dopbcActionSeq`. -/
theorem dopbcActionSeq_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcActionSeq X f g W α Λ_max x₀ t =
      executedJointAction (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t) := rfl

/-- Blockwise evaluation of `dopbcActionSeq`. -/
@[simp]
theorem dopbcActionSeq_apply {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) (i : Fin N) :
    dopbcActionSeq X f g W α Λ_max x₀ t i =
      (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) i := rfl

/-- Doubly stochastic primal consensus preserves product feasibility in `(jointActionSet X)^N`. -/
theorem consensusPrimal_mem {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, Convex ℝ (X i))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {x : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx : x ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    consensusPrimal W x ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X :=
  fun i ↦ (convex_jointActionSet hX).sum_mem
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
    (sum_row_of_mem_doublyStochastic hW i) (fun j _ ↦ hx j)

/-- Doubly stochastic dual consensus preserves product feasibility in `(dualBox m Λ_max)^N`. -/
theorem consensusDual_mem {N m : ℕ} {Λ_max : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)}
    (hlam : lam ∈ Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max) :
    consensusDual W lam ∈
      Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max :=
  fun i ↦ (Optimization.convex_dualBox m Λ_max).sum_mem
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
    (sum_row_of_mem_doublyStochastic hW i) (fun j _ ↦ hlam j)

/-- Executed joint action belongs to `jointActionSet X` whenever every agent's primal belief
belongs to `jointActionSet X`. -/
theorem executedJointAction_mem {N : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {xhat : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hxhat : xhat ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    executedJointAction xhat ∈ jointActionSet X :=
  fun i ↦ hxhat i i

/-- Every DOPBC primal belief iterate remains in `(jointActionSet X)^N`. -/
theorem dopbcPrimalSeq_mem {N m : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (Λ_max : ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (t : ℕ) :
    dopbcPrimalSeq X f g W α Λ_max x₀ t ∈
      Optimization.productSet fun _ : Fin N ↦ jointActionSet X := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    intro i
    rw [dopbcPrimalSeq_succ]
    exact primalBeliefUpdate_mem (hX_ne i) (hX_cl i) (hX_conv i) (α t)
      (consensusPrimal_mem hX_conv hW ih i) _

/-- Every DOPBC dual belief iterate remains in `(dualBox m Λ_max)^N` when `0 ≤ Λ_max`. -/
theorem dopbcDualSeq_mem {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcDualSeq X f g W α Λ_max x₀ t ∈
      Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max := by
  induction t with
  | zero =>
    intro i k
    simp [hΛ]
  | succ t _ =>
    intro i
    rw [dopbcDualSeq_succ]
    exact dualBeliefUpdate_mem hΛ (α t) _ _

/-- Every DOPBC consensus primal belief iterate remains in `(jointActionSet X)^N`. -/
theorem dopbcConsensusPrimalSeq_mem {N m : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (Λ_max : ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (t : ℕ) :
    dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t ∈
      Optimization.productSet fun _ : Fin N ↦ jointActionSet X :=
  consensusPrimal_mem hX_conv hW (dopbcPrimalSeq_mem hX_ne hX_cl hX_conv f g hW α Λ_max hx₀ t)

/-- Every DOPBC consensus dual belief iterate remains in `(dualBox m Λ_max)^N` when
`0 ≤ Λ_max`. -/
theorem dopbcConsensusDualSeq_mem {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dopbcConsensusDualSeq X f g W α Λ_max x₀ t ∈
      Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max :=
  consensusDual_mem hW (dopbcDualSeq_mem X f g W α hΛ x₀ t)

/-- Every DOPBC executed joint action belongs to `jointActionSet X`. -/
theorem dopbcActionSeq_mem {N m : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (Λ_max : ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (t : ℕ) :
    dopbcActionSeq X f g W α Λ_max x₀ t ∈ jointActionSet X :=
  executedJointAction_mem
    (dopbcConsensusPrimalSeq_mem hX_ne hX_cl hX_conv f g hW α Λ_max hx₀ t)

/-- Doubly stochastic primal consensus preserves the network-wide agent average. -/
theorem agentAvg_consensusPrimal {N : ℕ} {d : Fin N → ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (x : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    Optimization.agentAvg (consensusPrimal W x) = Optimization.agentAvg x :=
  Optimization.agentAvg_kronIdMap hW x

/-- Doubly stochastic dual consensus preserves the network-wide agent average. -/
theorem agentAvg_consensusDual {N m : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)) :
    Optimization.agentAvg (consensusDual W lam) = Optimization.agentAvg lam :=
  Optimization.agentAvg_kronIdMap hW lam

/-- Consensus primal belief iterates preserve the network-wide average of local primal beliefs. -/
theorem dopbcConsensusPrimalSeq_agentAvg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    Optimization.agentAvg (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t) =
      Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t) :=
  agentAvg_consensusPrimal hW _

/-- Consensus dual belief iterates preserve the network-wide average of local dual beliefs. -/
theorem dopbcConsensusDualSeq_agentAvg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    Optimization.agentAvg (dopbcConsensusDualSeq X f g W α Λ_max x₀ t) =
      Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t) :=
  agentAvg_consensusDual hW _

/-- The distance between the executed joint action `executedJointAction xhat` and the
network-wide average belief `Optimization.agentAvg xhat` is bounded by the consensus dispersion
`Optimization.consensusDispersion xhat`. -/
theorem norm_executedJointAction_sub_agentAvg_le {N : ℕ} {d : Fin N → ℕ}
    (xhat : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    ‖executedJointAction xhat - Optimization.agentAvg xhat‖ ≤
      Optimization.consensusDispersion xhat := by
  have hsq : ‖executedJointAction xhat - Optimization.agentAvg xhat‖ ^ 2 ≤
      Optimization.consensusDispersionSq xhat := by
    rw [PiLp.norm_sq_eq_of_L2, Optimization.consensusDispersionSq_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, executedJointAction_apply]
    have hi : ‖(xhat i - Optimization.agentAvg xhat) i‖ ≤
        ‖xhat i - Optimization.agentAvg xhat‖ :=
      PiLp.norm_apply_le (xhat i - Optimization.agentAvg xhat) i
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [← Real.sqrt_sq (norm_nonneg _), Optimization.consensusDispersion_def]
  exact Real.sqrt_le_sqrt hsq

end Algorithm

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete 3-agent network consensus matrix witness on the complete graph
`⊤ : SimpleGraph (Fin 3)` using `Optimization.lazyCycleMatrixThree` with spectral gap
`σ = 1 / 4 < 1`. -/
theorem lazyCycleMatrixThree_isNetworkConsensusMatrix :
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 3))
      Optimization.lazyCycleMatrixThree (1 / 4) := by
  refine ⟨SimpleGraph.connected_top, fun i j hij hadj ↦ (hadj hij).elim,
    Optimization.lazyCycleMatrixThree_mem_doublyStochastic,
    Optimization.posSemidef_lazyCycleMatrixThree,
    Optimization.secondLargestEigenvalueMax_lazyCycleMatrixThree.le, by norm_num⟩

/-- Negative network connectivity witness: on `Fin 3`, the empty graph `⊥` with the identity
matrix `1` is graph-compatible, doubly stochastic, and positive semidefinite, yet fails
`IsNetworkConsensusMatrix` because `⊥` is disconnected. -/
theorem not_isNetworkConsensusMatrix_bot_finThree (σ : ℝ) :
    IsGraphCompatible (⊥ : SimpleGraph (Fin 3)) 1 ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ doublyStochastic ℝ (Fin 3) ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef ∧
      ¬ IsNetworkConsensusMatrix (⊥ : SimpleGraph (Fin 3)) 1 σ := by
  have hds : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ by simp [Matrix.one_apply], fun j ↦ by simp [Matrix.one_apply]⟩
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hpsd : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun v ↦ ?_
    simp only [star_trivial, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine ⟨fun i j hij _ ↦ Matrix.one_apply_ne hij, hds, hpsd, fun h ↦ ?_⟩
  obtain ⟨w⟩ := h.connected 0 1
  cases w with
  | @cons _ v _ hadj0v _ => exact hadj0v

/-- Concrete 4-agent sparse (non-complete) connected network consensus witness on the 4-cycle
with `σ = 1 / 2 < 1` and exact second-largest eigenvalue `1 / 2`. -/
theorem cycleFour_isNetworkConsensusMatrix :
    let cycleFourGraph : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
        symm := ⟨fun _ _ h ↦ Or.symm h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
    let lazyCycleMatrixFour : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of
        ![![1 / 2, 1 / 4, 0, 1 / 4], ![1 / 4, 1 / 2, 1 / 4, 0],
          ![0, 1 / 4, 1 / 2, 1 / 4], ![1 / 4, 0, 1 / 4, 1 / 2]]
    ¬ cycleFourGraph.Adj 0 2 ∧ ¬ cycleFourGraph.Adj 1 3 ∧
      IsNetworkConsensusMatrix cycleFourGraph lazyCycleMatrixFour (1 / 2) ∧
      (∃ hPSD : lazyCycleMatrixFour.PosSemidef,
        Optimization.secondLargestEigenvalueMax lazyCycleMatrixFour hPSD.isHermitian = 1 / 2) := by
  intro cycleFourGraph lazyCycleMatrixFour
  have hadj_iff : ∀ i j : Fin 4,
      cycleFourGraph.Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val :=
    fun _ _ ↦ Iff.rfl
  have h02 : ¬ cycleFourGraph.Adj 0 2 := by simp [hadj_iff]
  have h13 : ¬ cycleFourGraph.Adj 1 3 := by simp [hadj_iff]
  have hconn : cycleFourGraph.Connected := by
    have h01 : cycleFourGraph.Adj 0 1 := by simp [hadj_iff]
    have h12 : cycleFourGraph.Adj 1 2 := by simp [hadj_iff]
    have h23 : cycleFourGraph.Adj 2 3 := by simp [hadj_iff]
    have hreach0 : ∀ v : Fin 4, cycleFourGraph.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hcomp : IsGraphCompatible cycleFourGraph lazyCycleMatrixFour := fun i j hij hadj ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (simp [lazyCycleMatrixFour]; done) |
        exact (hadj (by simp [hadj_iff])).elim
  have hds : lazyCycleMatrixFour ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [lazyCycleMatrixFour]
    · fin_cases i <;> simp [lazyCycleMatrixFour, Fin.sum_univ_four] <;> norm_num
    · fin_cases j <;> simp [lazyCycleMatrixFour, Fin.sum_univ_four] <;> norm_num
  have hHerm : lazyCycleMatrixFour.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lazyCycleMatrixFour]
  have hPSD : lazyCycleMatrixFour.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    have hquad : v ⬝ᵥ (lazyCycleMatrixFour *ᵥ v) = (1 / 4 : ℝ) *
        ((v 0 + v 1) ^ 2 + (v 1 + v 2) ^ 2 + (v 2 + v 3) ^ 2 + (v 3 + v 0) ^ 2) := by
      simp [lazyCycleMatrixFour, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [star_trivial, hquad]; positivity
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 1, 0, 1], ![1, 0, 1, -1], ![1, -1, 0, 1], ![1, 0, -1, -1]]
  let d : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1 / 4, 1 / 2, 1 / 2, 1 / 4] * Pᵀ
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, P, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hdiag : lazyCycleMatrixFour = P * Matrix.diagonal d * Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lazyCycleMatrixFour, P, Q, d, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four] <;> norm_num
  have hroots : lazyCycleMatrixFour.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlist : List.ofFn hHerm.eigenvalues₀ = [1, 1 / 2, 1 / 2, 0] := by
    rw [← hHerm.sort_roots_charpoly_eq_eigenvalues₀, hroots,
      show (Finset.univ : Finset (Fin 4)).val = ↑[(0 : Fin 4), 1, 2, 3] from rfl]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
      Multiset.coe_sort, d]
    apply List.mergeSort_of_pairwise; simp; norm_num
  rw [List.ofFn_congr (Fintype.card_fin 4) hHerm.eigenvalues₀,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hlist
  simp only [List.cons.injEq] at hlist
  have heig2 : Optimization.secondLargestEigenvalueMax lazyCycleMatrixFour hHerm = 1 / 2 := by
    rw [Optimization.secondLargestEigenvalueMax_def, dite_eq_left (by simp)]
    exact hlist.2.1
  exact ⟨h02, h13, ⟨hconn, hcomp, hds, hPSD, heig2.le, by norm_num⟩, ⟨hPSD, heig2⟩⟩

private lemma hasGradientAt_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E}
    (hf : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_norm_sq_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  refine hasGradientAt_of_hasFDerivAt_innerSL ?_
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext w
  simp

private lemma hasGradientAt_norm_sq_half_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1) x x := by
  refine hasGradientAt_of_hasFDerivAt_innerSL ?_
  have h1 :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)).sub_const (1 : ℝ)
  refine h1.congr_fderiv ?_
  ext w
  simp

private lemma convexOn_norm_sq_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set E) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    have ha1 : a ^ 2 - a = -(a * b) := by nlinarith
    have hb1 : b ^ 2 - b = -(a * b) := by nlinarith
    linear_combination ‖x‖ ^ 2 * ha1 + ‖y‖ ^ 2 * hb1
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith

/-- Concrete non-vacuity witness for `IsRegularOnlineInstance`, `feasibleComparatorSet`,
`exists_isMinOn_cumCost`, and DOPBC sequence feasibility on a nonseparable coupled quadratic
instance over `3` agents. -/
theorem regularOnlineInstance_finThree_witness :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 3, Set (AgentSpace d i) := fun _ ↦ Metric.closedBall 0 1
    let f : ℕ → JointSpace d → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1)]
    IsRegularOnlineInstance 2 X f g (2 * Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) 1 ∧
      (feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val)).Nonempty ∧
      (∃ a_star ∈ feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val),
        IsMinOn (fun a ↦ ∑ t : Fin 2, f t.val a)
          (feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val)) a_star) ∧
      (∀ t : ℕ, dopbcActionSeq X f g Optimization.lazyCycleMatrixThree (fun _ ↦ 1 / 2) 1 0 t ∈
        jointActionSet X) ∧
      (∀ t : ℕ, dopbcDualSeq X f g Optimization.lazyCycleMatrixThree (fun _ ↦ 1 / 2) 1 0 t ∈
        Optimization.productSet fun _ : Fin 3 ↦ Optimization.dualBox 1 1) := by
  intro d X f g
  have hX_ne : ∀ i, (X i).Nonempty := fun i ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hX_cp : ∀ i, IsCompact (X i) := fun i ↦ isCompact_closedBall 0 1
  have hX_cv : ∀ i, Convex ℝ (X i) := fun i ↦ convex_closedBall 0 1
  have hnorm_le : ∀ x ∈ jointActionSet X, ‖x‖ ≤ Real.sqrt 3 := by
    intro x hx
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num)]
      calc ∑ i : Fin 3, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin 3, (1 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖x i‖ ≤ 1 := by simpa [X, dist_zero_right] using hx i
            exact pow_le_pow_left₀ (norm_nonneg _) hi 2
        _ = 3 := by simp
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 3)
  have hgrad_f : ∀ t (x : JointSpace d), gradient (f t) x = x :=
    fun _ x ↦ (hasGradientAt_norm_sq_half x).gradient
  have hgrad_g : ∀ t (x : JointSpace d), gradient (fun z ↦ g t z 0) x = x := by
    intro t x
    have hfun :
        (fun z : JointSpace d ↦ g t z 0) = fun z : JointSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1 :=
      rfl
    rw [hfun]
    exact (hasGradientAt_norm_sq_half_sub_one x).gradient
  have hinst :
      IsRegularOnlineInstance 2 X f g (2 * Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) 1 := by
    refine ⟨hX_ne, hX_cp, hX_cv, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨Real.sqrt_nonneg 3, Real.sqrt_nonneg 3⟩, zero_le_one⟩
    · intro x hx y hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ Real.sqrt 3 + Real.sqrt 3 := add_le_add (hnorm_le x hx) (hnorm_le y hy)
        _ = 2 * Real.sqrt 3 := by ring
    · intro t _
      exact convexOn_norm_sq_half (jointActionSet X) (convex_jointActionSet hX_cv)
    · intro t _ k
      fin_cases k
      change ConvexOn ℝ (jointActionSet X) fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1
      exact (convexOn_norm_sq_half (jointActionSet X) (convex_jointActionSet hX_cv)).sub
        (concaveOn_const (1 : ℝ) (convex_jointActionSet hX_cv))
    · intro t _ x _
      exact (hasGradientAt_norm_sq_half x).differentiableAt
    · intro t _ k x _
      fin_cases k
      change DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1) x
      exact (hasGradientAt_norm_sq_half_sub_one x).differentiableAt
    · intro t _ x hx
      rw [hgrad_f t x]
      exact hnorm_le x hx
    · intro t _ x hx
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        hgrad_g t x]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le x hx) 2
  have h0_feas : (0 : JointSpace d) ∈ feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val) := by
    refine ⟨fun i ↦ Metric.mem_closedBall_self zero_le_one, fun t k ↦ ?_⟩
    fin_cases k
    simp [g]
  have hne_feas : (feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val)).Nonempty := ⟨0, h0_feas⟩
  have hex : ∃ a_star ∈ feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val),
      IsMinOn (fun a ↦ ∑ t : Fin 2, f t.val a)
        (feasibleComparatorSet X (fun t : Fin 2 ↦ g t.val)) a_star :=
    exists_isMinOn_cumCost hX_cp (fun t ↦ hinst.continuous_cost t.isLt)
      (fun t ↦ hinst.continuous_constraint t.isLt) hne_feas
  have hx0 : (0 : PiLp 2 fun _ : Fin 3 ↦ JointSpace d) ∈
      Optimization.productSet fun _ : Fin 3 ↦ jointActionSet X :=
    fun _ i ↦ Metric.mem_closedBall_self zero_le_one
  refine ⟨hinst, hne_feas, hex, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact dopbcActionSeq_mem hX_ne (fun i ↦ (hX_cp i).isClosed) hX_cv f g
      Optimization.lazyCycleMatrixThree_mem_doublyStochastic (fun _ ↦ 1 / 2) 1 hx0 t
  · exact dopbcDualSeq_mem X f g Optimization.lazyCycleMatrixThree (fun _ ↦ 1 / 2)
      zero_le_one 0 t

/-- On the 3-agent coupled quadratic regular instance (`0` is strictly Slater feasible with
`g 0 0 0 = -1 < 0`), when `Λ_max = 1 / 8` and `α = 4^{-1/2} = 1 / 2` (`T = 4, c = 1 / 2`),
starting at `x_init = (1, 1, 1) ∈ jointActionSet X` gives `g 0 x_init 0 = 1 / 2`, so the orthant
projection `unclippedDualBeliefUpdate` produces `1 / 4 > Λ_max`, exiting
`Optimization.dualBox 1 Λ_max` and violating `‖λ‖ ≤ √m * Λ_max`. -/
theorem errata_alg1_unclipped_exits_dualBox :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 3, Set (AgentSpace d i) := fun _ ↦ Metric.closedBall 0 1
    let f : ℕ → JointSpace d → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1)]
    let Λ_max : ℝ := 1 / 8
    let α : ℝ := (4 : ℝ) ^ (-(1 / 2 : ℝ))
    let x_init : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    IsRegularOnlineInstance 4 X f g (2 * Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) Λ_max ∧
      ((0 : JointSpace d) ∈ jointActionSet X ∧ g 0 0 0 < 0) ∧
      x_init ∈ jointActionSet X ∧
      unclippedDualBeliefUpdate α 0 (g 0 x_init) ∉ Optimization.dualBox 1 Λ_max ∧
      Real.sqrt 1 * Λ_max < ‖unclippedDualBeliefUpdate α 0 (g 0 x_init)‖ := by
  intro d X f g Λ_max α x_init
  have hX_ne : ∀ i, (X i).Nonempty := fun i ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hX_cp : ∀ i, IsCompact (X i) := fun i ↦ isCompact_closedBall 0 1
  have hX_cv : ∀ i, Convex ℝ (X i) := fun i ↦ convex_closedBall 0 1
  have hnorm_le : ∀ x ∈ jointActionSet X, ‖x‖ ≤ Real.sqrt 3 := by
    intro x hx
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num)]
      calc ∑ i : Fin 3, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin 3, (1 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖x i‖ ≤ 1 := by simpa [X, dist_zero_right] using hx i
            exact pow_le_pow_left₀ (norm_nonneg _) hi 2
        _ = 3 := by simp
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 3)
  have hinst :
      IsRegularOnlineInstance 4 X f g (2 * Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) Λ_max := by
    refine ⟨hX_ne, hX_cp, hX_cv, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨Real.sqrt_nonneg 3, Real.sqrt_nonneg 3⟩, by norm_num⟩
    · intro x hx y hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ Real.sqrt 3 + Real.sqrt 3 := add_le_add (hnorm_le x hx) (hnorm_le y hy)
        _ = 2 * Real.sqrt 3 := by ring
    · intro t _
      exact convexOn_norm_sq_half (jointActionSet X) (convex_jointActionSet hX_cv)
    · intro t _ k
      fin_cases k
      change ConvexOn ℝ (jointActionSet X) fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1
      exact (convexOn_norm_sq_half (jointActionSet X) (convex_jointActionSet hX_cv)).sub
        (concaveOn_const (1 : ℝ) (convex_jointActionSet hX_cv))
    · intro t _ x _
      exact (hasGradientAt_norm_sq_half x).differentiableAt
    · intro t _ k x _
      fin_cases k
      change DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1) x
      exact (hasGradientAt_norm_sq_half_sub_one x).differentiableAt
    · intro t _ x hx
      rw [(hasGradientAt_norm_sq_half x).gradient]
      exact hnorm_le x hx
    · intro t _ x hx
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have hfun :
          (fun z : JointSpace d ↦ g t z 0) = fun z : JointSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1 :=
        rfl
      rw [hfun, (hasGradientAt_norm_sq_half_sub_one x).gradient]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le x hx) 2
  have hx_init_mem : x_init ∈ jointActionSet X := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x_init i‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x_init]
    nlinarith [norm_nonneg (x_init i)]
  have hnorm_xinit : ‖x_init‖ ^ 2 = 3 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : ∀ i : Fin 3, ‖x_init i‖ ^ 2 = 1 := by
      intro i
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x_init]
    simp [h1]
  have hα : α = 1 / 2 := by
    change (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu0 : unclippedDualBeliefUpdate α 0 (g 0 x_init) 0 = 1 / 4 := by
    rw [unclippedDualBeliefUpdate_apply, hα]
    simp [g, hnorm_xinit]
    norm_num
  refine ⟨hinst, ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, by simp [g]⟩,
    hx_init_mem, ?_, ?_⟩
  · intro hmem
    have hle := (Optimization.mem_dualBox_iff.mp hmem 0).2
    rw [hu0] at hle
    norm_num [Λ_max] at hle
  · have hle : (1 / 4 : ℝ) ≤ ‖unclippedDualBeliefUpdate α 0 (g 0 x_init)‖ := by
      have h1 := PiLp.norm_apply_le (unclippedDualBeliefUpdate α 0 (g 0 x_init)) 0
      rw [Real.norm_eq_abs, hu0] at h1
      linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsqrt : Real.sqrt 1 * Λ_max = 1 / 8 := by norm_num [Λ_max]
    rw [hsqrt]
    linarith

end Witnesses

end Papers.arxiv_2602_10452
