module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_09361.TreeProblem

import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Hierarchical ADMM (hADMM), Tree Lagrangian Decomposition, Stopping Criterion, and nADMM

Formalizes the augmented Lagrangian decomposition, forward-backward Hierarchical ADMM (`hADMM`),
distributed nodewise updates (`Algorithm \ref{alg:hier}`), distributed stopping criterion, and
general Nested ADMM (`nADMM`, `Appendix \ref{app:nADMM}`) from `arXiv:2609.09361v2`.

## Main declarations

- **Augmented Lagrangian & tree decomposition**: `HierOptProblem.layerResidual`,
  `HierOptProblem.edgeResidual`, `HierOptProblem.augLagrangian`, `HierOptProblem.parentLayerLag`,
  `HierOptProblem.leafLayerLag`, `HierOptProblem.augLagrangian_eq_tree_lag`.
- **Forward-backward hADMM & distributed implementation**: `HierOptProblem.IsForwardStep`,
  `HierOptProblem.backwardDualUpdate`, `HierOptProblem.IsHADMMTrajectory`,
  `HierOptProblem.IsDistributedForwardStep`,
  `HierOptProblem.isForwardStep_iff_isDistributedForwardStep`,
  `HierOptProblem.backwardDualUpdate_eq_admmDualUpdate`.
- **Distributed stopping criterion**: `HierOptProblem.dualResidualEdge`,
  `HierOptProblem.nodeResidualR`, `HierOptProblem.globalResidualR`,
  `HierOptProblem.subtreeMaxResidual`, `HierOptProblem.subtreeMaxResidual_root_eq`,
  `HierOptProblem.SatisfiesStoppingCriterion`.
- **Appendix A: General nADMM**: `InSubtree`, `HierOptProblem.SubtreeVarIdx`,
  `HierOptProblem.SubtreeSpace`, `HierOptProblem.subtreeCost`, `HierOptProblem.subtreeHatCost`,
  `HierOptProblem.nADMMTargetV`, `HierOptProblem.nADMMQueryQ`,
  `HierOptProblem.subtreeCost_root_eq_totalObj`, `HierOptProblem.isSubtreeFeasible_root_iff`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2609.09361v2`):
- Section `\ref{sec:lagrangian}` (`\eqref{def:Lagrangian}`, `\eqref{eq:tree-lag}`):
  `augLagrangian`, `parentLayerLag`, `leafLayerLag`, `augLagrangian_eq_tree_lag`.
- Section `\ref{sec:hADMM-algorithm}` (`\eqref{eq:forward}`–`\eqref{eq:backward}`,
  `\eqref{alg:root}`–`\eqref{alg:parent}`, `Algorithm \ref{alg:hier}`): `IsForwardStep`,
  `backwardDualUpdate`, `IsHADMMTrajectory`, `IsDistributedForwardStep`,
  `isForwardStep_iff_isDistributedForwardStep`.
- Section `\ref{sec:stop-crit}` (`\eqref{eq:stop-criterion}`): `dualResidualEdge`,
  `nodeResidualR`, `globalResidualR`, `subtreeMaxResidual`, `subtreeMaxResidual_root_eq`.
- Appendix `\ref{app:nADMM}` (`\eqref{eq:nADMM-v}`–`\eqref{eq:nADMM-hatf}`,
  `Algorithm \ref{alg:nADMM}`): `InSubtree`, `subtreeCost`, `subtreeHatCost`, `nADMMTargetV`,
  `nADMMQueryQ`, `subtreeCost_root_eq_totalObj`, `isSubtreeFeasible_root_iff`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}

/-! ### 1. Residuals, Dual Decomposition, and Augmented Lagrangian (Section 3.1) -/

section AugmentedLagrangian

variable (P : HierOptProblem V G hG root)

/-- Node-level projection `y_{d,ij}` of a layer dual vector `y` onto the edge ending at
non-root child `w : LevelVertex G root k.succ`. -/
noncomputable def dualAt (y : P.DualVec) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) : EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  WithLp.toLp 2 (fun r ↦ (y k) ⟨w, r⟩)

@[simp, grind =]
theorem dualAt_apply (y : P.DualVec) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (r : Fin (P.edgeDim (edgeNonRoot w))) :
    P.dualAt y w r = (y k) ⟨w, r⟩ := by
  unfold dualAt; rfl

/-- Parent node vector extracted from `x k.castSucc` along the edge ending at `w`. -/
noncomputable def parentPrimalAt (x : P.PrimalVec) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) :
    EuclideanSpace ℝ (Fin (P.nodeDim (parentOf hG root (edgeNonRoot w)))) :=
  WithLp.toLp 2 (fun j ↦ x k.castSucc ⟨parentLevelVertex hG root w,
    cast (congrArg (fun z ↦ Fin (P.nodeDim z))
      (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j⟩)

/-- Node-edge primal residual `r_{d,ij}(x) = A_{d,ij} x_{d,i} + B_{d,ij} x_{d+1,j} - c_{d,ij}`. -/
noncomputable def edgeResidual {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (x : P.PrimalVec) :
    EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  (P.matA (edgeNonRoot w)).toEuclideanLin (P.parentPrimalAt x w) +
    (P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w) - P.rhsC (edgeNonRoot w)

/-- Leaf-layer Lagrangian component `L_d^{\mathrm e}` (`\eqref{eq:tree-lag}`): sums
`f_{d,i}(x_{d,i})` over leaf nodes at level `d` (equals `f_D(x_D)` at the last level `D - 1`,
and `0` at root `0` in a nontrivial tree). -/
noncomputable def leafLayerLag (d : Fin (treeDepth G root)) (x : P.PrimalVec) : ℝ :=
  ∑ u : LevelVertex G root d,
    @ite ℝ (IsLeafNode hG root u.1) (Classical.propDecidable _)
      (P.cost u.1 (P.primalAt x u)) 0

/-- At `d = 0` in a nontrivial tree, `leafLayerLag` vanishes (`L_1^{\mathrm e} = 0`). -/
theorem leafLayerLag_zero [Nontrivial V] (x : P.PrimalVec) :
    P.leafLayerLag ⟨0, one_le_treeDepth G root⟩ x = 0 := by
  classical
  unfold leafLayerLag
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hur : u = rootLevelVertex G root := levelVertex_zero_eq hG root u
  have hp : IsParentNode hG root u.1 := hur ▸ isParentNode_root hG root
  have hnl : ¬ IsLeafNode hG root u.1 :=
    fun hl ↦ not_isParentNode_and_isLeafNode hG root u.1 ⟨hp, hl⟩
  simp [hnl]

/-- At the deepest level `treeDepth G root - 1`, every node is a leaf so `leafLayerLag` equals
`levelCost`. -/
theorem leafLayerLag_last (x : P.PrimalVec) :
    P.leafLayerLag ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ x =
      P.levelCost ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩
        (x ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩) := by
  unfold leafLayerLag
  rw [P.levelCost_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmax : G.dist root u.1 = maxTreeDist G root := by
    have hu : G.dist root u.1 = treeDepth G root - 1 := u.2
    have htd : treeDepth G root = maxTreeDist G root + 1 := treeDepth_def G root
    omega
  have hl : IsLeafNode hG root u.1 := isLeafNode_of_dist_eq_max hG root hmax
  simp [hl, P.primalAt_def]

/-- Parent-layer Lagrangian component `L_d^{\mathrm p}` (`\eqref{eq:tree-lag}`): for a
parent-layer index `d : Fin (treeDepth G root)`, sums local costs of parent nodes at level `d`
together with edge Lagrangian terms to their children at level `d + 1`; equals `0` at the deepest
level `D - 1`. -/
noncomputable def parentLayerLag (ρ : ℝ) (d : Fin (treeDepth G root))
    (x : P.PrimalVec) (y : P.DualVec) : ℝ :=
  if h : d.1 + 1 < treeDepth G root then
    let k : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h⟩
    ∑ u : LevelVertex G root k.castSucc,
      @ite ℝ (IsParentNode hG root u.1) (Classical.propDecidable _)
        (P.cost u.1 (P.primalAt x u) +
          ∑ w ∈ @Finset.filter (LevelVertex G root k.succ)
              (fun w ↦ parentLevelVertex hG root w = u)
              (fun _ ↦ Classical.propDecidable _) Finset.univ,
            (⟪P.dualAt y w, P.edgeResidual w x⟫_ℝ + (ρ / 2) * ‖P.edgeResidual w x‖ ^ 2)) 0
  else 0

/-- At `d = treeDepth G root - 1`, `parentLayerLag` vanishes (`L_D^{\mathrm p} = 0`). -/
theorem parentLayerLag_last (ρ : ℝ) (x : P.PrimalVec) (y : P.DualVec) :
    P.parentLayerLag ρ ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩
      x y = 0 := by
  unfold parentLayerLag
  have hnot : ¬ ((treeDepth G root - 1) + 1 < treeDepth G root) := by
    have h1 := one_le_treeDepth G root
    omega
  split_ifs with h
  · exact absurd h hnot
  · rfl

private lemma primalAt_cast_level (x : P.PrimalVec) {d₁ d₂ : Fin (treeDepth G root)}
    (hd : d₁.1 = d₂.1) (v : LevelVertex G root d₁) (hv : G.dist root v.1 = d₂.1) :
    P.primalAt x v = P.primalAt x ⟨v.1, hv⟩ := by
  have hdeq : d₁ = d₂ := Fin.ext hd
  subst hdeq
  rfl

private lemma primalAt_apply (x : P.PrimalVec) {d : Fin (treeDepth G root)}
    (v : LevelVertex G root d) (j : Fin (P.nodeDim v.1)) :
    P.primalAt x v j = x d ⟨v, j⟩ := by
  rw [P.primalAt_def, nodeProj_apply]

section LayerOps

variable [DecidableEq V]

/-- Layer-wise primal residual `r_d(x) = A_d x_d + B_d x_{d+1} - c_d`. -/
noncomputable def layerResidual (k : Fin (treeDepth G root - 1)) (x : P.PrimalVec) :
    LayerDualSpace root P.edgeDim k :=
  (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
    (P.levelMatrixB k).toEuclideanLin (x k.succ) - P.levelVectorC k

/-- Definitional unfolding of `layerResidual`. -/
theorem layerResidual_def (k : Fin (treeDepth G root - 1)) (x : P.PrimalVec) :
    P.layerResidual k x =
      (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (x k.succ) - P.levelVectorC k := by
  unfold layerResidual; rfl

/-- Coordinate evaluation of `layerResidual` equals `edgeResidual` at every edge `w`. -/
theorem layerResidual_apply (k : Fin (treeDepth G root - 1)) (x : P.PrimalVec)
    (w : LevelVertex G root k.succ) (r : Fin (P.edgeDim (edgeNonRoot w))) :
    P.layerResidual k x ⟨w, r⟩ = P.edgeResidual w x r := by
  unfold layerResidual edgeResidual parentPrimalAt
  have hpr : P.primalAt x w = nodeProj P.nodeDim G root w (x k.succ) := P.primalAt_def x w
  change ((P.levelMatrixA k).toEuclideanLin (x k.castSucc) ⟨w, r⟩ +
      (P.levelMatrixB k).toEuclideanLin (x k.succ) ⟨w, r⟩) - P.levelVectorC k ⟨w, r⟩ =
    ((P.matA (edgeNonRoot w)).toEuclideanLin _ +
      (P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w) - P.rhsC (edgeNonRoot w)) r
  rw [P.toEuclideanLin_levelMatrixA_apply, P.toEuclideanLin_levelMatrixB_apply,
    P.levelVectorC_apply, ← hpr]
  rfl

/-- `IsLevelFeasible x` holds iff every `layerResidual k x = 0`. -/
theorem isLevelFeasible_iff_layerResidual_eq_zero (x : P.PrimalVec) :
    P.IsLevelFeasible x ↔ ∀ k : Fin (treeDepth G root - 1), P.layerResidual k x = 0 := by
  rw [P.isLevelFeasible_def]
  unfold layerResidual
  exact forall_congr' fun k ↦ sub_eq_zero.symm

/-- Decomposition of the layer inner product `⟪y_d, r_d(x)⟫` into parent-child edge terms. -/
theorem inner_dual_layerResidual_eq_sum (k : Fin (treeDepth G root - 1))
    (x : P.PrimalVec) (y : P.DualVec) :
    ⟪y k, P.layerResidual k x⟫_ℝ =
      ∑ w : LevelVertex G root k.succ, ⟪P.dualAt y w, P.edgeResidual w x⟫_ℝ := by
  have hη (p : LayerEdgeIdx root P.edgeDim k) :
      P.layerResidual k x p = P.edgeResidual p.1 x p.2 := by
    cases p; exact P.layerResidual_apply k x _ _
  have hdual (p : LayerEdgeIdx root P.edgeDim k) :
      (y k) p = P.dualAt y p.1 p.2 := by
    cases p; rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ p : LayerEdgeIdx root P.edgeDim k, P.layerResidual k x p * (y k) p =
    ∑ w : LevelVertex G root k.succ, ∑ r : Fin (P.edgeDim (edgeNonRoot w)),
      P.edgeResidual w x r * P.dualAt y w r
  simp_rw [hη, hdual]
  rw [Fintype.sum_sigma]
  rfl

/-- Decomposition of `‖r_d(x)‖^2` into edge residual norms squared. -/
theorem norm_sq_layerResidual_eq_sum (k : Fin (treeDepth G root - 1)) (x : P.PrimalVec) :
    ‖P.layerResidual k x‖ ^ 2 = ∑ w : LevelVertex G root k.succ, ‖P.edgeResidual w x‖ ^ 2 := by
  have hη (p : LayerEdgeIdx root P.edgeDim k) :
      P.layerResidual k x p = P.edgeResidual p.1 x p.2 := by
    cases p; exact P.layerResidual_apply k x _ _
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ p : LayerEdgeIdx root P.edgeDim k, P.layerResidual k x p * P.layerResidual k x p =
    ∑ w : LevelVertex G root k.succ, ∑ r : Fin (P.edgeDim (edgeNonRoot w)),
      P.edgeResidual w x r * P.edgeResidual w x r
  simp_rw [hη]
  rw [Fintype.sum_sigma]
  rfl

/-- Augmented Lagrangian `L(x_1,...,x_D; y_1,...,y_{D-1})` from `\eqref{def:Lagrangian}` with
penalty parameter `ρ`. -/
noncomputable def augLagrangian (ρ : ℝ) (x : P.PrimalVec) (y : P.DualVec) : ℝ :=
  P.totalObj x + ∑ k : Fin (treeDepth G root - 1),
    (⟪y k, P.layerResidual k x⟫_ℝ + (ρ / 2) * ‖P.layerResidual k x‖ ^ 2)

/-- Definitional unfolding of `augLagrangian`. -/
theorem augLagrangian_def (ρ : ℝ) (x : P.PrimalVec) (y : P.DualVec) :
    P.augLagrangian ρ x y =
      P.totalObj x + ∑ k : Fin (treeDepth G root - 1),
        (⟪y k, P.layerResidual k x⟫_ℝ + (ρ / 2) * ‖P.layerResidual k x‖ ^ 2) := by
  unfold augLagrangian; rfl

/-- At `ρ = 0`, `augLagrangian` reduces to the unaugmented Lagrangian. -/
@[simp, grind =]
theorem augLagrangian_zero (x : P.PrimalVec) (y : P.DualVec) :
    P.augLagrangian 0 x y =
      P.totalObj x + ∑ k : Fin (treeDepth G root - 1), ⟪y k, P.layerResidual k x⟫_ℝ := by
  simp [augLagrangian_def]

/-- On any primally feasible tuple `x`, `augLagrangian ρ x y` equals `totalObj x`. -/
theorem augLagrangian_of_feasible (ρ : ℝ) {x : P.PrimalVec} (hfeas : P.IsLevelFeasible x)
    (y : P.DualVec) :
    P.augLagrangian ρ x y = P.totalObj x := by
  have hres := (P.isLevelFeasible_iff_layerResidual_eq_zero x).mp hfeas
  simp [augLagrangian_def, hres]

/-- Tree rearrangement of the augmented Lagrangian `\eqref{eq:tree-lag}`:
`L(x; y) = ∑_{d=1}^D (L_d^{\mathrm p}(x, y) + L_d^{\mathrm e}(x))`. -/
theorem augLagrangian_eq_tree_lag (ρ : ℝ) (x : P.PrimalVec) (y : P.DualVec) :
    P.augLagrangian ρ x y =
      ∑ d : Fin (treeDepth G root), (P.parentLayerLag ρ d x y + P.leafLayerLag d x) := by
  classical
  have hobj : ∀ d : Fin (treeDepth G root),
      P.levelCost d (x d) =
        ∑ u : LevelVertex G root d,
          ((if IsParentNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0) +
          (if IsLeafNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0)) := by
    intro d
    rw [P.levelCost_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases isParentNode_or_isLeafNode hG root u.1 with hp | hl
    · have hnl : ¬ IsLeafNode hG root u.1 :=
        fun h ↦ not_isParentNode_and_isLeafNode hG root u.1 ⟨hp, h⟩
      simp [hp, hnl, P.primalAt_def]
    · have hnp : ¬ IsParentNode hG root u.1 :=
        fun h ↦ not_isParentNode_and_isLeafNode hG root u.1 ⟨h, hl⟩
      simp [hnp, hl, P.primalAt_def]
  have hedge : ∀ k : Fin (treeDepth G root - 1),
      (⟪y k, P.layerResidual k x⟫_ℝ + (ρ / 2) * ‖P.layerResidual k x‖ ^ 2) =
        ∑ u : LevelVertex G root k.castSucc,
          if IsParentNode hG root u.1 then
            ∑ w : LevelVertex G root k.succ with parentLevelVertex hG root w = u,
              (⟪P.dualAt y w, P.edgeResidual w x⟫_ℝ + (ρ / 2) * ‖P.edgeResidual w x‖ ^ 2)
          else 0 := by
    intro k
    rw [P.inner_dual_layerResidual_eq_sum, P.norm_sq_layerResidual_eq_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (LevelVertex G root k.succ))
      (parentLevelVertex hG root)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hp : IsParentNode hG root u.1
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw
      have hchild : ChildVertex hG root u.1 :=
        ⟨w.1, ne_root_of_dist_eq_succ root w.2, by
          have hv := congrArg Subtype.val hw.2
          rw [parentLevelVertex_val] at hv
          exact hv⟩
      exact absurd ⟨hchild⟩ hp
  have h1 := one_le_treeDepth G root
  let F : ℕ → ℝ := fun i ↦
    if h : i + 1 < treeDepth G root then
      ⟪y ⟨i, Nat.lt_pred_iff.mpr h⟩, P.layerResidual ⟨i, Nat.lt_pred_iff.mpr h⟩ x⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual ⟨i, Nat.lt_pred_iff.mpr h⟩ x‖ ^ 2
    else 0
  have hcast : ∀ d : Fin (treeDepth G root),
      P.parentLayerLag ρ d x y =
        (∑ u : LevelVertex G root d,
          if IsParentNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0) + F d.1 := by
    intro d
    unfold parentLayerLag
    dsimp only [F]
    by_cases h : d.1 + 1 < treeDepth G root
    · simp only [h, ↓reduceDIte]
      let k : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h⟩
      have hsplit : (∑ u : LevelVertex G root k.castSucc,
          @ite ℝ (IsParentNode hG root u.1) (Classical.propDecidable _)
            (P.cost u.1 (P.primalAt x u) +
              ∑ w ∈ @Finset.filter (LevelVertex G root k.succ)
                  (fun w ↦ parentLevelVertex hG root w = u)
                  (fun _ ↦ Classical.propDecidable _) Finset.univ,
                (⟪P.dualAt y w, P.edgeResidual w x⟫_ℝ +
                  (ρ / 2) * ‖P.edgeResidual w x‖ ^ 2)) 0) =
          (∑ u : LevelVertex G root k.castSucc,
            if IsParentNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0) +
          (∑ u : LevelVertex G root k.castSucc,
            if IsParentNode hG root u.1 then
              ∑ w : LevelVertex G root k.succ with parentLevelVertex hG root w = u,
                (⟪P.dualAt y w, P.edgeResidual w x⟫_ℝ + (ρ / 2) * ‖P.edgeResidual w x‖ ^ 2)
            else 0) := by
        have hfilt : ∀ u : LevelVertex G root k.castSucc,
            @Finset.filter (LevelVertex G root k.succ)
              (fun w ↦ parentLevelVertex hG root w = u)
              (fun _ ↦ Classical.propDecidable _) Finset.univ =
              Finset.univ.filter (fun w ↦ parentLevelVertex hG root w = u) :=
          fun u ↦ Finset.ext fun _ ↦ by simp
        simp_rw [hfilt]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> ring
      let e : LevelVertex G root k.castSucc ≃ LevelVertex G root d :=
        ⟨fun u ↦ ⟨u.1, u.2.trans (Fin.val_castSucc k)⟩,
         fun u ↦ ⟨u.1, u.2.trans (Fin.val_castSucc k).symm⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine Eq.trans hsplit (congrArg₂ (· + ·) ?_ (hedge k).symm)
      refine Finset.sum_equiv e (by simp) fun u _ ↦ ?_
      have heu : (e u).1 = u.1 := rfl
      by_cases hp : IsParentNode hG root u.1
      · have hpr := P.primalAt_cast_level x (d₁ := k.castSucc) (d₂ := d)
          (Fin.val_castSucc k) u (u.2.trans (Fin.val_castSucc k))
        simp only [hp, heu, ↓reduceIte]
        exact congrArg (P.cost u.1) hpr
      · simp only [hp, heu, ↓reduceIte]
    · simp only [h, ↓reduceDIte, add_zero]
      have hlast : d.1 = maxTreeDist G root := by
        have hlt : d.1 < maxTreeDist G root + 1 := treeDepth_def G root ▸ d.isLt
        have hge : ¬ (d.1 + 1 < maxTreeDist G root + 1) := treeDepth_def G root ▸ h
        omega
      symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hdist : G.dist root u.1 = maxTreeDist G root := u.2.trans hlast
      have hl := isLeafNode_of_dist_eq_max hG root hdist
      have hnp : ¬ IsParentNode hG root u.1 :=
        fun hp ↦ not_isParentNode_and_isLeafNode hG root u.1 ⟨hp, hl⟩
      simp [hnp]
  have hp_eq : ∑ d : Fin (treeDepth G root), P.parentLayerLag ρ d x y =
      (∑ d : Fin (treeDepth G root), ∑ u : LevelVertex G root d,
        if IsParentNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0) +
      ∑ d : Fin (treeDepth G root), F d.1 := by
    simp_rw [hcast, Finset.sum_add_distrib]
  have hobj_sum : (∑ d : Fin (treeDepth G root), P.levelCost d (x d)) =
      (∑ d : Fin (treeDepth G root), ∑ u : LevelVertex G root d,
        if IsParentNode hG root u.1 then P.cost u.1 (P.primalAt x u) else 0) +
      (∑ d : Fin (treeDepth G root), P.leafLayerLag d x) := by
    unfold leafLayerLag
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hobj d, Finset.sum_add_distrib]
  have hedg_sum :
      (∑ k : Fin (treeDepth G root - 1),
          (⟪y k, P.layerResidual k x⟫_ℝ + (ρ / 2) * ‖P.layerResidual k x‖ ^ 2)) =
        ∑ d : Fin (treeDepth G root), F d.1 := by
    rw [Fin.sum_univ_eq_sum_range F (treeDepth G root)]
    have htd : treeDepth G root = maxTreeDist G root + 1 := treeDepth_def G root
    conv_rhs => rw [htd, Finset.sum_range_succ]
    have hF_last : F (maxTreeDist G root) = 0 := by
      dsimp only [F]
      have hnot : ¬ (maxTreeDist G root + 1 < treeDepth G root) := by rw [htd]; omega
      simp only [hnot, ↓reduceDIte]
    rw [hF_last, add_zero]
    have hpred : treeDepth G root - 1 = maxTreeDist G root := by rw [htd]; omega
    conv_rhs => rw [← hpred, ← Fin.sum_univ_eq_sum_range F (treeDepth G root - 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]
    have hklt : k.1 + 1 < treeDepth G root := by have := k.isLt; omega
    simp only [hklt, ↓reduceDIte]
  rw [augLagrangian_def, P.totalObj_def, hobj_sum, hedg_sum, Finset.sum_add_distrib, hp_eq]
  ring

end LayerOps

end AugmentedLagrangian

/-! ### 2. Forward-Backward hADMM and Distributed Implementation (Section 3.2) -/

section HADMM

variable (P : HierOptProblem V G hG root)

/-- Primal prefix state at depth `d`: equals `xNext d'` for already-updated upper levels `d' < d`,
and `x d'` for levels `d' ≥ d`. -/
noncomputable def forwardPrefix (x xNext : P.PrimalVec) (d : Fin (treeDepth G root)) :
    P.PrimalVec :=
  fun d' ↦ if d'.1 < d.1 then xNext d' else x d'

@[simp]
theorem forwardPrefix_lt (x xNext : P.PrimalVec) (d d' : Fin (treeDepth G root))
    (h : d'.1 < d.1) :
    P.forwardPrefix x xNext d d' = xNext d' := by
  unfold forwardPrefix; simp [h]

@[simp]
theorem forwardPrefix_ge (x xNext : P.PrimalVec) (d d' : Fin (treeDepth G root))
    (h : d.1 ≤ d'.1) :
    P.forwardPrefix x xNext d d' = x d' := by
  unfold forwardPrefix; simp [not_lt.mpr h]

private lemma primalAt_update_eq_of_val {x : P.PrimalVec} {d d' : Fin (treeDepth G root)}
    (z : LevelSpace P.nodeDim G root d) (hd : d'.1 = d.1)
    (w : LevelVertex G root d') (hw : G.dist root w.1 = d.1) :
    P.primalAt (Function.update x d z) w = nodeProj P.nodeDim G root ⟨w.1, hw⟩ z := by
  have hdeq : d' = d := Fin.ext hd
  subst hdeq
  ext j
  simp [P.primalAt_def]

private lemma primalAt_update_of_ne_nat {x : P.PrimalVec} {d d' : Fin (treeDepth G root)}
    (z : LevelSpace P.nodeDim G root d) (hd : d'.1 ≠ d.1) (w : LevelVertex G root d') :
    P.primalAt (Function.update x d z) w = P.primalAt x w := by
  have hne : d' ≠ d := fun h ↦ hd (congrArg Fin.val h)
  ext j
  simp [P.primalAt_def, Function.update_of_ne hne]

private lemma update_apply_cast (x : P.PrimalVec) {d₁ d₂ : Fin (treeDepth G root)}
    (hd : d₁.1 = d₂.1) (z : LevelSpace P.nodeDim G root d₂)
    (u₁ : LevelVertex G root d₁) (u₂ : LevelVertex G root d₂) (hu : u₁.1 = u₂.1)
    (j₁ : Fin (P.nodeDim u₁.1)) (j₂ : Fin (P.nodeDim u₂.1))
    (hj : cast (congrArg (fun z' ↦ Fin (P.nodeDim z')) hu) j₁ = j₂) :
    Function.update x d₂ z d₁ ⟨u₁, j₁⟩ = z ⟨u₂, j₂⟩ := by
  have hdeq : d₁ = d₂ := Fin.ext hd
  subst hdeq
  have hueq : u₁ = u₂ := Subtype.ext hu
  subst hueq
  cases hj
  simp [Function.update_self]

section HADMMOps

variable [DecidableEq V]

/-- Forward pass `\eqref{eq:forward}` of hADMM: for each level `d = 1, ..., D`, `xNext d`
minimizes `z ↦ L(x_1^{k+1}, ..., x_{d-1}^{k+1}, z, x_{d+1}^k, ..., x_D^k; y^k)`. -/
def IsForwardStep (ρ : ℝ) (x xNext : P.PrimalVec) (y : P.DualVec) : Prop :=
  ∀ (d : Fin (treeDepth G root)) (z : LevelSpace P.nodeDim G root d),
    P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d (xNext d)) y ≤
      P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d z) y

/-- Definitional unfolding of `IsForwardStep`. -/
theorem isForwardStep_def (ρ : ℝ) (x xNext : P.PrimalVec) (y : P.DualVec) :
    P.IsForwardStep ρ x xNext y ↔
      ∀ (d : Fin (treeDepth G root)) (z : LevelSpace P.nodeDim G root d),
        P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d (xNext d)) y ≤
          P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d z) y := by
  unfold IsForwardStep; rfl

/-- Backward dual pass `\eqref{eq:backward}` of hADMM:
`y_d^{k+1} = y_d^k + ρ(A_d x_d^{k+1} + B_d x_{d+1}^{k+1} - c_d)`. -/
noncomputable def backwardDualUpdate (ρ : ℝ) (xNext : P.PrimalVec) (y : P.DualVec) :
    P.DualVec :=
  fun k ↦ y k + ρ • P.layerResidual k xNext

/-- Definitional unfolding of `backwardDualUpdate`. -/
theorem backwardDualUpdate_def (ρ : ℝ) (xNext : P.PrimalVec) (y : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    P.backwardDualUpdate ρ xNext y k = y k + ρ • P.layerResidual k xNext := by
  unfold backwardDualUpdate; rfl

/-- Each layer dual update agrees with the canonical `ADMM.admmDualUpdate` operator. -/
theorem backwardDualUpdate_eq_admmDualUpdate (ρ : ℝ) (xNext : P.PrimalVec) (y : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    P.backwardDualUpdate ρ xNext y k =
      ADMM.admmDualUpdate (P.levelMatrixA k).toEuclideanLin.toContinuousLinearMap
        (P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap
        (P.levelVectorC k) ρ (xNext k.castSucc) (xNext k.succ) (y k) := by
  rw [backwardDualUpdate_def, ADMM.admmDualUpdate_def]
  rfl

/-- Edge-level dual update from `Algorithm \ref{alg:hier}` line 16:
`y_{d,ij}^{k+1} = y_{d,ij}^k + ρ r_{d,ij}^{k+1}`. -/
theorem dualAt_backwardDualUpdate (ρ : ℝ) (xNext : P.PrimalVec) (y : P.DualVec)
    {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    P.dualAt (P.backwardDualUpdate ρ xNext y) w =
      P.dualAt y w + ρ • P.edgeResidual w xNext := by
  ext r
  simp only [dualAt_apply, backwardDualUpdate_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    P.layerResidual_apply]

/-- Complete hADMM trajectory predicate (`\eqref{eq:forward}` and `\eqref{eq:backward}`). -/
def IsHADMMTrajectory (ρ : ℝ) (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec) : Prop :=
  ∀ k : ℕ, P.IsForwardStep ρ (xSeq k) (xSeq (k + 1)) (ySeq k) ∧
    ySeq (k + 1) = P.backwardDualUpdate ρ (xSeq (k + 1)) (ySeq k)

/-- Definitional unfolding of `IsHADMMTrajectory`. -/
theorem isHADMMTrajectory_def (ρ : ℝ) (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec) :
    P.IsHADMMTrajectory ρ xSeq ySeq ↔
      ∀ k : ℕ, P.IsForwardStep ρ (xSeq k) (xSeq (k + 1)) (ySeq k) ∧
        ySeq (k + 1) = P.backwardDualUpdate ρ (xSeq (k + 1)) (ySeq k) := by
  unfold IsHADMMTrajectory; rfl

/-- Downward query `q_{d-1,pi}^{k+1} = A_{d-1,pi} x_{d-1,p}^{k+1} + ρ⁻¹ y_{d-1,pi}^k - c_{d-1,pi}`
sent from parent to child in `Algorithm \ref{alg:hier}` (`\eqref{alg:leaf}`). -/
noncomputable def parentQuery (ρ : ℝ) (xNext : P.PrimalVec) (y : P.DualVec)
    {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  (P.matA (edgeNonRoot w)).toEuclideanLin (P.parentPrimalAt xNext w) +
    ρ⁻¹ • P.dualAt y w - P.rhsC (edgeNonRoot w)

/-- Child-side message `q_{d,ij}^k = B_{d,ij} x_{d+1,j}^k + ρ⁻¹ y_{d,ij}^k - c_{d,ij}` used in
the non-leaf parent subproblem `\eqref{alg:parent}`. -/
noncomputable def childQuery (ρ : ℝ) (x : P.PrimalVec) (y : P.DualVec)
    {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  (P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w) +
    ρ⁻¹ • P.dualAt y w - P.rhsC (edgeNonRoot w)

/-- Distributed local node objective minimized by node `v` at level `d` in
`Algorithm \ref{alg:hier}`: combines `f_{d,v}(u)` with the parent-edge quadratic penalty
`\frac{ρ}{2} ‖B_{d-1,pv} u + q_{d-1,pv}^{k+1}‖^2` (`0 < d.1`) and child-edge quadratic
penalties `\frac{ρ}{2} ∑_w ‖A_{d,vw} u + q_{d,vw}^k‖^2` (`d.1 + 1 < D`). Matches
`\eqref{alg:root}`, `\eqref{alg:leaf}`, and `\eqref{alg:parent}` up to constants independent of
`u`. -/
noncomputable def nodeSubObj (ρ : ℝ) (x xNext : P.PrimalVec) (y : P.DualVec)
    {d : Fin (treeDepth G root)} (v : LevelVertex G root d)
    (u : EuclideanSpace ℝ (Fin (P.nodeDim v.1))) : ℝ :=
  P.cost v.1 u +
    (if h₀ : 0 < d.1 then
      let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      let w : LevelVertex G root k₀.succ :=
        ⟨v.1, v.2.trans (Nat.sub_add_cancel (Nat.succ_le_of_lt h₀)).symm⟩
      (ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin u + P.parentQuery ρ xNext y w‖ ^ 2
    else 0) +
    (if h₁ : d.1 + 1 < treeDepth G root then
      let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      ∑ w : LevelVertex G root k₁.succ,
        if hpar : (parentLevelVertex hG root w).1 = v.1 then
          (ρ / 2) * ‖(P.matA (edgeNonRoot w)).toEuclideanLin
            (WithLp.toLp 2 (fun j ↦ u (cast (congrArg (fun z ↦ Fin (P.nodeDim z))
              ((parentOf_edgeNonRoot w).trans hpar)) j))) +
            P.childQuery ρ x y w‖ ^ 2
        else 0
    else 0)

/-- Distributed forward-step predicate: every node `v` at every level `d` minimizes `nodeSubObj`
over `u ∈ ℝ^{n_v}`. -/
def IsDistributedForwardStep (ρ : ℝ) (x xNext : P.PrimalVec) (y : P.DualVec) : Prop :=
  ∀ (d : Fin (treeDepth G root)) (v : LevelVertex G root d)
    (u : EuclideanSpace ℝ (Fin (P.nodeDim v.1))),
    P.nodeSubObj ρ x xNext y v (P.primalAt xNext v) ≤ P.nodeSubObj ρ x xNext y v u

private lemma inner_add_half_mul_norm_sq_eq_complete_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} (hρ : ρ ≠ 0) (lam res : E) :
    ⟪lam, res⟫_ℝ + (ρ / 2) * ‖res‖ ^ 2 =
      (ρ / 2) * ‖res + ρ⁻¹ • lam‖ ^ 2 - (1 / (2 * ρ)) * ‖lam‖ ^ 2 := by
  have hcomm : ⟪res, lam⟫_ℝ = ⟪lam, res⟫_ℝ := real_inner_comm _ _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, hcomm, sq_abs]
  have h1 : (ρ / 2) * (2 * (ρ⁻¹ * ⟪lam, res⟫_ℝ)) = ⟪lam, res⟫_ℝ := by field_simp
  have h2 : (ρ / 2) * ((ρ⁻¹) ^ 2 * ‖lam‖ ^ 2) = (1 / (2 * ρ)) * ‖lam‖ ^ 2 := by field_simp
  linarith

private lemma augLagrangian_update_diff (ρ : ℝ) (hρ : ρ ≠ 0)
    (x xNext : P.PrimalVec) (y : P.DualVec) (d : Fin (treeDepth G root))
    (z₁ z₂ : LevelSpace P.nodeDim G root d) :
    P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d z₁) y -
        P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d z₂) y =
      ∑ v : LevelVertex G root d,
        (P.nodeSubObj ρ x xNext y v (nodeProj P.nodeDim G root v z₁) -
          P.nodeSubObj ρ x xNext y v (nodeProj P.nodeDim G root v z₂)) := by
  classical
  let s (z : LevelSpace P.nodeDim G root d) := Function.update (P.forwardPrefix x xNext d) d z
  have hobj : P.totalObj (s z₁) - P.totalObj (s z₂) =
      ∑ v : LevelVertex G root d,
        (P.cost v.1 (nodeProj P.nodeDim G root v z₁) -
          P.cost v.1 (nodeProj P.nodeDim G root v z₂)) := by
    simp only [P.totalObj_def, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single d]
    · simp only [s, Function.update_self, P.levelCost_def, Finset.sum_sub_distrib]
    · intro d' _ hd'
      simp only [s, Function.update_of_ne hd', sub_self]
    · intro h; exact absurd (Finset.mem_univ d) h
  have hup_eq : ∀ (k : Fin (treeDepth G root - 1)) (z : LevelSpace P.nodeDim G root d),
      ⟪y k, P.layerResidual k (s z)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z)‖ ^ 2 =
        ∑ w : LevelVertex G root k.succ,
          ((ρ / 2) * ‖P.edgeResidual w (s z) + ρ⁻¹ • P.dualAt y w‖ ^ 2 -
            (1 / (2 * ρ)) * ‖P.dualAt y w‖ ^ 2) := by
    intro k z
    rw [P.inner_dual_layerResidual_eq_sum, P.norm_sq_layerResidual_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact inner_add_half_mul_norm_sq_eq_complete_sq hρ (P.dualAt y w) (P.edgeResidual w (s z))
  have hk_other : ∀ (k : Fin (treeDepth G root - 1)),
      k.1 ≠ d.1 → k.1 + 1 ≠ d.1 →
      (⟪y k, P.layerResidual k (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₁)‖ ^ 2) -
        (⟪y k, P.layerResidual k (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₂)‖ ^ 2) = 0 := by
    intro k hc hs
    have hklt1 : k.1 < treeDepth G root := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
    have hklt2 : k.1 + 1 < treeDepth G root := by
      have := k.isLt; rw [treeDepth_def] at *; omega
    have hc' : (⟨k.1, hklt1⟩ : Fin (treeDepth G root)) ≠ d :=
      fun h ↦ hc (congrArg Fin.val h)
    have hs' : (⟨k.1 + 1, hklt2⟩ : Fin (treeDepth G root)) ≠ d :=
      fun h ↦ hs (congrArg Fin.val h)
    have hA : s z₁ k.castSucc = s z₂ k.castSucc := by
      have h1 : s z₁ ⟨k.1, hklt1⟩ = P.forwardPrefix x xNext d ⟨k.1, hklt1⟩ :=
        Function.update_of_ne hc' z₁ (P.forwardPrefix x xNext d)
      have h2 : s z₂ ⟨k.1, hklt1⟩ = P.forwardPrefix x xNext d ⟨k.1, hklt1⟩ :=
        Function.update_of_ne hc' z₂ (P.forwardPrefix x xNext d)
      exact h1.trans h2.symm
    have hB : s z₁ k.succ = s z₂ k.succ := by
      have h1 : s z₁ ⟨k.1 + 1, hklt2⟩ = P.forwardPrefix x xNext d ⟨k.1 + 1, hklt2⟩ :=
        Function.update_of_ne hs' z₁ (P.forwardPrefix x xNext d)
      have h2 : s z₂ ⟨k.1 + 1, hklt2⟩ = P.forwardPrefix x xNext d ⟨k.1 + 1, hklt2⟩ :=
        Function.update_of_ne hs' z₂ (P.forwardPrefix x xNext d)
      exact h1.trans h2.symm
    have hres : P.layerResidual k (s z₁) = P.layerResidual k (s z₂) := by
      unfold layerResidual; rw [hA, hB]
    rw [hres, sub_self]
  have hp_diff : ∀ (h₀ : 0 < d.1),
      let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      (⟪y k₀, P.layerResidual k₀ (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₀ (s z₁)‖ ^ 2) -
        (⟪y k₀, P.layerResidual k₀ (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₀ (s z₂)‖ ^ 2) =
      ∑ v : LevelVertex G root d,
        let w : LevelVertex G root k₀.succ :=
          ⟨v.1, v.2.trans (Nat.sub_add_cancel (Nat.succ_le_of_lt h₀)).symm⟩
        ((ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (nodeProj P.nodeDim G root v z₁) +
            P.parentQuery ρ xNext y w‖ ^ 2 -
          (ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (nodeProj P.nodeDim G root v z₂) +
            P.parentQuery ρ xNext y w‖ ^ 2) := by
    intro h₀ k₀
    rw [hup_eq k₀ z₁, hup_eq k₀ z₂, ← Finset.sum_sub_distrib]
    have hsucc_val : k₀.succ.1 = d.1 := by simp [k₀]; omega
    have hcast_lt : k₀.1 < d.1 := by simp [k₀]; omega
    have hklt : k₀.1 < treeDepth G root := Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)
    have hparent_eq : ∀ (w : LevelVertex G root k₀.succ) (z : LevelSpace P.nodeDim G root d),
        P.parentPrimalAt (s z) w = P.parentPrimalAt xNext w := fun w z ↦ by
      have hne : (⟨k₀.1, hklt⟩ : Fin (treeDepth G root)) ≠ d :=
        fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hcast_lt)
      have hupd : s z ⟨k₀.1, hklt⟩ = xNext ⟨k₀.1, hklt⟩ := by
        dsimp only [s]
        rw [Function.update_of_ne hne, P.forwardPrefix_lt x xNext d ⟨k₀.1, hklt⟩ hcast_lt]
      have hupd' : s z k₀.castSucc = xNext k₀.castSucc := hupd
      ext j; unfold parentPrimalAt; rw [hupd']
    have hres_sq : ∀ (w : LevelVertex G root k₀.succ) (z : LevelSpace P.nodeDim G root d),
        P.edgeResidual w (s z) + ρ⁻¹ • P.dualAt y w =
          (P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt (s z) w) +
            P.parentQuery ρ xNext y w := fun w z ↦ by
      unfold edgeResidual parentQuery; rw [hparent_eq w z]; abel
    have heq_sum : ∀ f : LevelVertex G root d → ℝ,
        (∑ w : LevelVertex G root k₀.succ,
          f ⟨w.1, w.2.trans hsucc_val⟩) = ∑ v : LevelVertex G root d, f v := by
      intro f
      refine Finset.sum_equiv ⟨fun w ↦ ⟨w.1, w.2.trans hsucc_val⟩,
        fun v ↦ ⟨v.1, v.2.trans hsucc_val.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        (by simp) (fun _ _ ↦ rfl)
    rw [← heq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hres_sq w z₁, hres_sq w z₂]
    have hpr1 := P.primalAt_update_eq_of_val (x := P.forwardPrefix x xNext d) (d' := k₀.succ)
      z₁ hsucc_val w (w.2.trans hsucc_val)
    have hpr2 := P.primalAt_update_eq_of_val (x := P.forwardPrefix x xNext d) (d' := k₀.succ)
      z₂ hsucc_val w (w.2.trans hsucc_val)
    change (ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt (s z₁) w) +
        P.parentQuery ρ xNext y w‖ ^ 2 - (1 / (2 * ρ)) * ‖P.dualAt y w‖ ^ 2 -
      ((ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt (s z₂) w) +
        P.parentQuery ρ xNext y w‖ ^ 2 - (1 / (2 * ρ)) * ‖P.dualAt y w‖ ^ 2) = _
    rw [hpr1, hpr2]
    ring
  have hc_diff : ∀ (h₁ : d.1 + 1 < treeDepth G root),
      let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      let childTerm := fun (z : LevelSpace P.nodeDim G root d) (v : LevelVertex G root d)
          (w : LevelVertex G root k₁.succ) ↦
        if hpar : (parentLevelVertex hG root w).1 = v.1 then
          (ρ / 2) * ‖(P.matA (edgeNonRoot w)).toEuclideanLin
            (WithLp.toLp 2 (fun j ↦ nodeProj P.nodeDim G root v z
              (cast (congrArg (fun z' ↦ Fin (P.nodeDim z'))
                ((parentOf_edgeNonRoot w).trans hpar)) j))) +
            P.childQuery ρ x y w‖ ^ 2
        else 0
      (⟪y k₁, P.layerResidual k₁ (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₁ (s z₁)‖ ^ 2) -
        (⟪y k₁, P.layerResidual k₁ (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₁ (s z₂)‖ ^ 2) =
      ∑ v : LevelVertex G root d,
        ((∑ w : LevelVertex G root k₁.succ, childTerm z₁ v w) -
          (∑ w : LevelVertex G root k₁.succ, childTerm z₂ v w)) := by
    intro h₁ k₁ childTerm
    rw [hup_eq k₁ z₁, hup_eq k₁ z₂, ← Finset.sum_sub_distrib]
    have hcast_val : k₁.castSucc.1 = d.1 := rfl
    have hsucc_ge : d.1 ≤ k₁.succ.1 := by simp [k₁]
    have hsucc_ne : k₁.succ.1 ≠ d.1 := by simp [k₁]
    have hchild_eq : ∀ (w : LevelVertex G root k₁.succ) (z : LevelSpace P.nodeDim G root d),
        P.primalAt (s z) w = P.primalAt x w := fun w z ↦ by
      have hp := P.primalAt_update_of_ne_nat (x := P.forwardPrefix x xNext d) (d' := k₁.succ)
        z hsucc_ne w
      have hfp : P.primalAt (P.forwardPrefix x xNext d) w = P.primalAt x w := by
        have hlt : k₁.1 + 1 < treeDepth G root := by
          have := k₁.isLt; rw [treeDepth_def] at *; omega
        have hge' : P.forwardPrefix x xNext d ⟨k₁.1 + 1, hlt⟩ = x ⟨k₁.1 + 1, hlt⟩ :=
          P.forwardPrefix_ge x xNext d ⟨k₁.1 + 1, hlt⟩ hsucc_ge
        have hge'' : P.forwardPrefix x xNext d k₁.succ = x k₁.succ := hge'
        have hpr1 : P.primalAt (P.forwardPrefix x xNext d) w =
            nodeProj P.nodeDim G root w (P.forwardPrefix x xNext d k₁.succ) := P.primalAt_def _ w
        have hpr2 : P.primalAt x w = nodeProj P.nodeDim G root w (x k₁.succ) := P.primalAt_def _ w
        rw [hpr1, hpr2, hge'']
      exact hp.trans hfp
    have hres_sq : ∀ (w : LevelVertex G root k₁.succ) (z : LevelSpace P.nodeDim G root d),
        P.edgeResidual w (s z) + ρ⁻¹ • P.dualAt y w =
          (P.matA (edgeNonRoot w)).toEuclideanLin (P.parentPrimalAt (s z) w) +
            P.childQuery ρ x y w := fun w z ↦ by
      unfold edgeResidual childQuery; rw [hchild_eq w z]; abel
    have hRHS_swap : (∑ v : LevelVertex G root d,
        ∑ w : LevelVertex G root k₁.succ, (childTerm z₁ v w - childTerm z₂ v w)) =
        ∑ w : LevelVertex G root k₁.succ,
          let pv : LevelVertex G root d :=
            ⟨(parentLevelVertex hG root w).1, (parentLevelVertex hG root w).2.trans hcast_val⟩
          (childTerm z₁ pv w - childTerm z₂ pv w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      let pv : LevelVertex G root d :=
        ⟨(parentLevelVertex hG root w).1, (parentLevelVertex hG root w).2.trans hcast_val⟩
      rw [Finset.sum_eq_single pv]
      · intro v _ hnv
        have hne : (parentLevelVertex hG root w).1 ≠ v.1 :=
          fun heq ↦ hnv (Subtype.ext heq.symm)
        simp [childTerm, hne]
      · intro h; exact absurd (Finset.mem_univ pv) h
    simp_rw [← Finset.sum_sub_distrib]
    rw [hRHS_swap]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let pv : LevelVertex G root d :=
      ⟨(parentLevelVertex hG root w).1, (parentLevelVertex hG root w).2.trans hcast_val⟩
    have hpar_pv : (parentLevelVertex hG root w).1 = pv.1 := rfl
    dsimp only [childTerm]
    simp only [hpar_pv, ↓reduceDIte]
    rw [hres_sq w z₁, hres_sq w z₂]
    have hpar_eq : ∀ z : LevelSpace P.nodeDim G root d,
        P.parentPrimalAt (s z) w =
          WithLp.toLp 2 (fun j ↦ nodeProj P.nodeDim G root pv z
            (cast (congrArg (fun z' ↦ Fin (P.nodeDim z'))
              ((parentOf_edgeNonRoot w).trans hpar_pv)) j)) := fun z ↦ by
      ext j; unfold parentPrimalAt; simp only [nodeProj_apply]
      exact P.update_apply_cast (P.forwardPrefix x xNext d) hcast_val z
        (parentLevelVertex hG root w) pv hpar_pv _ _ rfl
    rw [hpar_eq z₁, hpar_eq z₂]
    ring
  have hlag_split : P.augLagrangian ρ (s z₁) y - P.augLagrangian ρ (s z₂) y =
      (P.totalObj (s z₁) - P.totalObj (s z₂)) +
        ∑ k : Fin (treeDepth G root - 1),
          ((⟪y k, P.layerResidual k (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₁)‖ ^ 2) -
            (⟪y k, P.layerResidual k (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₂)‖ ^ 2)) := by
    have hsplit : ∀ a b c e : ℝ, (a + b) - (c + e) = (a - c) + (b - e) := fun _ _ _ _ ↦ by ring
    rw [augLagrangian_def, augLagrangian_def, hsplit, Finset.sum_sub_distrib]
  rw [hlag_split, hobj]
  have hsum_k :
      (∑ k : Fin (treeDepth G root - 1),
          ((⟪y k, P.layerResidual k (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₁)‖ ^ 2) -
            (⟪y k, P.layerResidual k (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₂)‖ ^ 2))) =
        (if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          (⟪y k₀, P.layerResidual k₀ (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₀ (s z₁)‖ ^ 2) -
            (⟪y k₀, P.layerResidual k₀ (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₀ (s z₂)‖ ^ 2)
        else 0) +
        (if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          (⟪y k₁, P.layerResidual k₁ (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₁ (s z₁)‖ ^ 2) -
            (⟪y k₁, P.layerResidual k₁ (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k₁ (s z₂)‖ ^ 2)
        else 0) := by
    let term := fun k : Fin (treeDepth G root - 1) ↦
      (⟪y k, P.layerResidual k (s z₁)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₁)‖ ^ 2) -
        (⟪y k, P.layerResidual k (s z₂)⟫_ℝ + (ρ / 2) * ‖P.layerResidual k (s z₂)‖ ^ 2)
    change ∑ k, term k = _
    by_cases h₀ : 0 < d.1 <;> by_cases h₁ : d.1 + 1 < treeDepth G root
    · let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      have hne : k₀ ≠ k₁ := by
        intro h; have := congrArg Fin.val h; simp [k₀, k₁] at this; omega
      rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ term (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, term k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        apply hk_other k
        · intro hc; apply hk.1; ext; simp [k₁]; omega
        · intro hs; apply hk.2.1; ext; simp [k₀]; omega
      simp only [hzero, add_zero, h₀, h₁, ↓reduceDIte]
      change term k₀ + term k₁ = term k₀ + term k₁
      rfl
    · let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [h₀, h₁, ↓reduceDIte, add_zero]; rfl
      · intro k _ hnk
        apply hk_other k
        · intro hc; have : k.1 < treeDepth G root - 1 := k.isLt; omega
        · intro hs; apply hnk; ext; simp [k₀]; omega
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      rw [Finset.sum_eq_single k₁]
      · simp only [h₀, h₁, ↓reduceDIte, zero_add]; rfl
      · intro k _ hnk
        apply hk_other k
        · intro hc; apply hnk; ext; simp [k₁]; omega
        · intro hs; omega
      · intro h; exact absurd (Finset.mem_univ k₁) h
    · simp only [h₀, h₁, ↓reduceDIte, add_zero]
      refine Finset.sum_eq_zero fun k _ ↦ hk_other k
        (fun hc ↦ h₁ (by have := k.isLt; omega))
        (fun hs ↦ h₀ (by omega))
  rw [hsum_k]
  have hRHS : (∑ v : LevelVertex G root d,
      (P.nodeSubObj ρ x xNext y v (nodeProj P.nodeDim G root v z₁) -
        P.nodeSubObj ρ x xNext y v (nodeProj P.nodeDim G root v z₂))) =
      (∑ v : LevelVertex G root d,
        (P.cost v.1 (nodeProj P.nodeDim G root v z₁) -
          P.cost v.1 (nodeProj P.nodeDim G root v z₂))) +
      (if h₀ : 0 < d.1 then
        let k₀ : Fin (treeDepth G root - 1) :=
          ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
        ∑ v : LevelVertex G root d,
          let w : LevelVertex G root k₀.succ :=
            ⟨v.1, v.2.trans (Nat.sub_add_cancel (Nat.succ_le_of_lt h₀)).symm⟩
          ((ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (nodeProj P.nodeDim G root v z₁) +
              P.parentQuery ρ xNext y w‖ ^ 2 -
            (ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin (nodeProj P.nodeDim G root v z₂) +
              P.parentQuery ρ xNext y w‖ ^ 2)
      else 0) +
      (if h₁ : d.1 + 1 < treeDepth G root then
        let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
        ∑ v : LevelVertex G root d,
          ((∑ w : LevelVertex G root k₁.succ,
            if hpar : (parentLevelVertex hG root w).1 = v.1 then
              (ρ / 2) * ‖(P.matA (edgeNonRoot w)).toEuclideanLin
                (WithLp.toLp 2 (fun j ↦ nodeProj P.nodeDim G root v z₁
                  (cast (congrArg (fun z ↦ Fin (P.nodeDim z))
                    ((parentOf_edgeNonRoot w).trans hpar)) j))) +
                P.childQuery ρ x y w‖ ^ 2
            else 0) -
           (∑ w : LevelVertex G root k₁.succ,
            if hpar : (parentLevelVertex hG root w).1 = v.1 then
              (ρ / 2) * ‖(P.matA (edgeNonRoot w)).toEuclideanLin
                (WithLp.toLp 2 (fun j ↦ nodeProj P.nodeDim G root v z₂
                  (cast (congrArg (fun z ↦ Fin (P.nodeDim z))
                    ((parentOf_edgeNonRoot w).trans hpar)) j))) +
                P.childQuery ρ x y w‖ ^ 2
            else 0))
      else 0) := by
    simp only [nodeSubObj]
    by_cases h₀ : 0 < d.1 <;> by_cases h₁ : d.1 + 1 < treeDepth G root <;>
      simp [h₀, h₁, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring
  rw [hRHS]
  by_cases h₀ : 0 < d.1 <;> by_cases h₁ : d.1 + 1 < treeDepth G root
  · simp only [h₀, ↓reduceDIte, h₁, hp_diff h₀, hc_diff h₁]; ring
  · simp only [h₀, ↓reduceDIte, h₁, hp_diff h₀]; ring
  · simp only [h₀, ↓reduceDIte, h₁, hc_diff h₁]; ring
  · simp only [h₀, ↓reduceDIte, h₁]; ring

/-- **Equivalence between level-wise forward pass `\eqref{eq:forward}` and distributed nodewise
minimization `Algorithm \ref{alg:hier}` (`\eqref{alg:root}`–`\eqref{alg:parent}`)** when `ρ ≠ 0`.
-/
theorem isForwardStep_iff_isDistributedForwardStep {ρ : ℝ} (hρ : ρ ≠ 0)
    (x xNext : P.PrimalVec) (y : P.DualVec) :
    P.IsForwardStep ρ x xNext y ↔ P.IsDistributedForwardStep ρ x xNext y := by
  constructor
  · intro hf d v u
    have hstep := hf d (updateNode P.nodeDim G root (xNext d) v u)
    rw [← sub_nonpos]
    have hdiff := P.augLagrangian_update_diff ρ hρ x xNext y d
      (xNext d) (updateNode P.nodeDim G root (xNext d) v u)
    have hle : P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d (xNext d)) y -
        P.augLagrangian ρ (Function.update (P.forwardPrefix x xNext d) d
          (updateNode P.nodeDim G root (xNext d) v u)) y ≤ 0 := sub_nonpos.mpr hstep
    rw [hdiff] at hle
    classical
    rw [Finset.sum_eq_single v] at hle
    · simpa only [P.primalAt_def, nodeProj_updateNode_self] using hle
    · intro v' _ hv'
      simp [nodeProj_updateNode_of_ne _ _ _ _ hv']
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro hd d z
    rw [← sub_nonpos, P.augLagrangian_update_diff ρ hρ x xNext y d (xNext d) z]
    refine Finset.sum_nonpos fun v _ ↦ ?_
    simpa only [P.primalAt_def] using sub_nonpos.mpr (hd d v (nodeProj P.nodeDim G root v z))

end HADMMOps

end HADMM

/-! ### 3. Distributed Stopping Criterion (Section 3.3) -/

section StoppingCriterion

variable (P : HierOptProblem V G hG root) [DecidableEq V]

/-- Dual residual on edge `w` at step `k → k+1`:
`s_{d,ij}^{k+1} = ρ A_{d,ij}ᵀ B_{d,ij} (x_{d+1,j}^{k+1} - x_{d+1,j}^k)`. -/
noncomputable def dualResidualEdge (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (x xNext : P.PrimalVec) :
    EuclideanSpace ℝ (Fin (P.nodeDim (parentOf hG root (edgeNonRoot w)))) :=
  ρ • ((P.matA (edgeNonRoot w))ᵀ * P.matB (edgeNonRoot w)).toEuclideanLin
    (P.primalAt xNext w - P.primalAt x w)

/-- Combined primal-dual residual at a node `u` at level `k.castSucc`:
`R_{d,i}^{k+1} = max(max_j ‖r_{d,ij}^{k+1}‖_∞, max_j ‖s_{d,ij}^{k+1}‖_∞)` (`0` at leaves). -/
noncomputable def nodeResidualR (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (u : LevelVertex G root k.castSucc) (x xNext : P.PrimalVec) : ℝ :=
  (((Finset.univ.filter fun w : LevelVertex G root k.succ ↦
      parentLevelVertex hG root w = u).sup fun w ↦
    Real.toNNReal (max ‖(P.edgeResidual w xNext).ofLp‖
      ‖(P.dualResidualEdge ρ w x xNext).ofLp‖) : NNReal) : ℝ)

/-- Every node residual `R_{d,i}^{k+1}` is nonnegative. -/
theorem nodeResidualR_nonneg (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (u : LevelVertex G root k.castSucc) (x xNext : P.PrimalVec) :
    0 ≤ P.nodeResidualR ρ u x xNext :=
  NNReal.coe_nonneg _

/-- Global stopping residual `R^{k+1} = max_{d ∈ N_{D-1}} max_{i ∈ P_d} R_{d,i}^{k+1}`
(`\eqref{eq:stop-criterion}`). -/
noncomputable def globalResidualR (ρ : ℝ) (x xNext : P.PrimalVec) : ℝ :=
  ((Finset.univ.sup fun k : Fin (treeDepth G root - 1) ↦
    Finset.univ.sup fun u : LevelVertex G root k.castSucc ↦
      Real.toNNReal (P.nodeResidualR ρ u x xNext) : NNReal) : ℝ)

/-- Distributed bottom-up maximum residual `\bar R_{d,i}^{k+1}` computed at any vertex `v : V`
(`main.tex:606`: `0` if `v` is a leaf, `max(R_v, max_{w ∈ Child v} \bar R_w)` otherwise). -/
noncomputable def subtreeMaxResidual (ρ : ℝ) (x xNext : P.PrimalVec) (v : V) : ℝ :=
  if h : G.dist root v + 1 < treeDepth G root then
    let k : Fin (treeDepth G root - 1) := ⟨G.dist root v, Nat.lt_pred_iff.mpr h⟩
    let u : LevelVertex G root k.castSucc := ⟨v, rfl⟩
    let childSup : NNReal :=
      (Finset.univ : Finset (ChildVertex hG root v)).sup fun w ↦
        Real.toNNReal (subtreeMaxResidual ρ x xNext w.1)
    max (P.nodeResidualR ρ u x xNext) (childSup : ℝ)
  else 0
termination_by maxTreeDist G root - G.dist root v
decreasing_by
  have hne : w.1 ≠ root := w.2.1
  have hpar : hG.rootParent root w.1 = v := w.2.2
  have hstep := hG.dist_rootParent_add_one hne
  rw [hpar, SimpleGraph.dist_comm (u := v) (v := root),
    SimpleGraph.dist_comm (u := w.1) (v := root)] at hstep
  have hle := dist_le_maxTreeDist G root w.1
  omega

/-- Every `subtreeMaxResidual` is nonnegative. -/
theorem subtreeMaxResidual_nonneg (ρ : ℝ) (x xNext : P.PrimalVec) (v : V) :
    0 ≤ P.subtreeMaxResidual ρ x xNext v := by
  unfold subtreeMaxResidual
  split_ifs
  · exact le_max_of_le_right (NNReal.coe_nonneg _)
  · exact le_rfl

private lemma nodeResidualR_congr (ρ : ℝ) (x xNext : P.PrimalVec)
    {k₁ k₂ : Fin (treeDepth G root - 1)} (hk : k₁ = k₂)
    (u₁ : LevelVertex G root k₁.castSucc) (u₂ : LevelVertex G root k₂.castSucc)
    (hu : u₁.1 = u₂.1) :
    P.nodeResidualR ρ u₁ x xNext = P.nodeResidualR ρ u₂ x xNext := by
  subst hk
  congr 1
  exact Subtype.ext hu

private lemma subtreeMaxResidual_le_of_dist (ρ : ℝ) (x xNext : P.PrimalVec)
    (m : ℕ) : ∀ v : V, maxTreeDist G root - G.dist root v = m →
    P.subtreeMaxResidual ρ x xNext v ≤ P.globalResidualR ρ x xNext := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hm
    conv_lhs => unfold subtreeMaxResidual
    split_ifs with h
    · refine max_le ?_ ?_
      · let k : Fin (treeDepth G root - 1) := ⟨G.dist root v, Nat.lt_pred_iff.mpr h⟩
        let u : LevelVertex G root k.castSucc := ⟨v, rfl⟩
        unfold globalResidualR
        have h1 : Real.toNNReal (P.nodeResidualR ρ u x xNext) ≤
            Finset.univ.sup fun k' : Fin (treeDepth G root - 1) ↦
              Finset.univ.sup fun u' : LevelVertex G root k'.castSucc ↦
                Real.toNNReal (P.nodeResidualR ρ u' x xNext) :=
          le_trans (Finset.le_sup (f := fun u' : LevelVertex G root k.castSucc ↦
              Real.toNNReal (P.nodeResidualR ρ u' x xNext)) (Finset.mem_univ u))
            (Finset.le_sup (f := fun k' : Fin (treeDepth G root - 1) ↦
              Finset.univ.sup fun u' : LevelVertex G root k'.castSucc ↦
                Real.toNNReal (P.nodeResidualR ρ u' x xNext)) (Finset.mem_univ k))
        have h1' := NNReal.coe_le_coe.mpr h1
        rwa [Real.coe_toNNReal _ (P.nodeResidualR_nonneg ρ u x xNext)] at h1'
      · have hR : 0 ≤ P.globalResidualR ρ x xNext := NNReal.coe_nonneg _
        rw [← Real.coe_toNNReal _ hR, NNReal.coe_le_coe]
        refine Finset.sup_le fun w _ ↦ ?_
        have hne : w.1 ≠ root := w.2.1
        have hpar : hG.rootParent root w.1 = v := w.2.2
        have hstep := hG.dist_rootParent_add_one hne
        rw [hpar, SimpleGraph.dist_comm (u := v) (v := root),
          SimpleGraph.dist_comm (u := w.1) (v := root)] at hstep
        have hle := dist_le_maxTreeDist G root w.1
        have hlt : maxTreeDist G root - G.dist root w.1 < m := by omega
        have hih := ih (maxTreeDist G root - G.dist root w.1) hlt w.1 rfl
        exact Real.toNNReal_le_toNNReal hih
    · exact NNReal.coe_nonneg _

private lemma nodeResidualR_le_subtreeMaxResidual_ancestor (ρ : ℝ) (x xNext : P.PrimalVec) :
    ∀ (d : ℕ) (k : Fin (treeDepth G root - 1)) (u : LevelVertex G root k.castSucc),
      k.1 = d →
      ∀ v : V, G.dist root v ≤ k.1 →
        (hG.rootParent root)^[k.1 - G.dist root v] u.1 = v →
        P.nodeResidualR ρ u x xNext ≤ P.subtreeMaxResidual ρ x xNext v := by
  intro d k u hkd v hdist hanc
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hdist
  have hdiff : k.1 - G.dist root v = m := by omega
  revert v hdist hanc hdiff
  induction m with
  | zero =>
    intro v hdist hanc _ hm
    have hvu : u.1 = v := by simpa [show k.1 - G.dist root v = 0 by omega] using hanc
    subst hvu
    have hlt : G.dist root u.1 + 1 < treeDepth G root := by
      have : G.dist root u.1 = k.1 := u.2
      omega
    conv_rhs => unfold subtreeMaxResidual
    simp only [hlt, ↓reduceDIte]
    have h1 : (⟨G.dist root u.1, Nat.lt_pred_iff.mpr hlt⟩ : Fin (treeDepth G root - 1)) = k :=
      Fin.ext u.2
    rw [P.nodeResidualR_congr ρ x xNext h1 ⟨u.1, rfl⟩ u rfl]
    exact le_max_left _ _
  | succ m ih =>
    intro v hdist hanc hdiff hm
    let c := (hG.rootParent root)^[m] u.1
    have hc_dist : G.dist root c = G.dist root v + 1 := by
      have hrec : ∀ t (z : V), t ≤ G.dist root z →
          G.dist root ((hG.rootParent root)^[t] z) + t = G.dist root z := by
        intro t
        induction t with
        | zero => intro z _; simp
        | succ t iht =>
          intro z htz
          have hz_ne : z ≠ root := by
            intro h; subst h; simp at htz
          have hstep := hG.dist_rootParent_add_one hz_ne
          rw [SimpleGraph.dist_comm (u := hG.rootParent root z) (v := root),
            SimpleGraph.dist_comm (u := z) (v := root)] at hstep
          rw [Function.iterate_succ_apply]
          have hsub : t ≤ G.dist root (hG.rootParent root z) := by omega
          have := iht (hG.rootParent root z) hsub
          omega
      have hu_dist : G.dist root u.1 = k.1 := u.2
      have hcm := hrec m u.1 (by omega)
      dsimp only [c]
      omega
    have hc_ne : c ≠ root := by
      intro hc; rw [hc, SimpleGraph.dist_self] at hc_dist; omega
    have hpar_c : hG.rootParent root c = v := by
      simpa [c, hdiff, Function.iterate_succ_apply'] using hanc
    have hle_c := ih c (by omega)
      (by rw [show k.1 - G.dist root c = m by omega]) (by omega) (by omega)
    have hv_lt : G.dist root v + 1 < treeDepth G root := by omega
    have hsub_le : P.subtreeMaxResidual ρ x xNext c ≤ P.subtreeMaxResidual ρ x xNext v := by
      conv_rhs => unfold subtreeMaxResidual
      simp only [hv_lt, ↓reduceDIte]
      refine le_max_of_le_right ?_
      have hmem : (⟨c, hc_ne, hpar_c⟩ : ChildVertex hG root v) ∈
          (Finset.univ : Finset (ChildVertex hG root v)) := Finset.mem_univ _
      have hsup := Finset.le_sup (f := fun w : ChildVertex hG root v ↦
        Real.toNNReal (P.subtreeMaxResidual ρ x xNext w.1)) hmem
      have hsup' := NNReal.coe_le_coe.mpr hsup
      rwa [Real.coe_toNNReal _ (P.subtreeMaxResidual_nonneg ρ x xNext c)] at hsup'
    exact hle_c.trans hsub_le

/-- Correctness of the distributed bottom-up stopping-criterion aggregation (`main.tex:606-607`):
`\bar R_{1,1}^{k+1} = R^{k+1}`. -/
theorem subtreeMaxResidual_root_eq (ρ : ℝ) (x xNext : P.PrimalVec) :
    P.subtreeMaxResidual ρ x xNext root = P.globalResidualR ρ x xNext := by
  refine le_antisymm (P.subtreeMaxResidual_le_of_dist ρ x xNext _ root rfl) ?_
  unfold globalResidualR
  rw [← Real.coe_toNNReal (P.subtreeMaxResidual ρ x xNext root)
    (P.subtreeMaxResidual_nonneg ρ x xNext root), NNReal.coe_le_coe]
  refine Finset.sup_le fun k _ ↦ Finset.sup_le fun u _ ↦ ?_
  rw [Real.toNNReal_le_iff_le_coe,
    Real.coe_toNNReal _ (P.subtreeMaxResidual_nonneg ρ x xNext root)]
  have hanc : (hG.rootParent root)^[k.1 - G.dist root root] u.1 = root := by
    have hrec : ∀ t (z : V), G.dist root z = t → (hG.rootParent root)^[t] z = root := by
      intro t
      induction t with
      | zero =>
        intro z hz
        rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hz with h | h
        · exact h.symm
        · exact absurd (hG.connected root z) h
      | succ t iht =>
        intro z hz
        have hne : z ≠ root := by intro h; subst h; simp at hz
        have hstep := hG.dist_rootParent_add_one hne
        rw [SimpleGraph.dist_comm (u := hG.rootParent root z) (v := root),
          SimpleGraph.dist_comm (u := z) (v := root)] at hstep
        rw [Function.iterate_succ_apply]
        exact iht (hG.rootParent root z) (by omega)
    rw [SimpleGraph.dist_self, Nat.sub_zero]
    exact hrec k.1 u.1 u.2
  exact P.nodeResidualR_le_subtreeMaxResidual_ancestor ρ x xNext k.1 k u rfl root
    (by simp) hanc

/-- Stopping criterion `\eqref{eq:stop-criterion}`: `R^{k+1} ≤ ε_abs`. -/
def SatisfiesStoppingCriterion (ρ ε_abs : ℝ) (x xNext : P.PrimalVec) : Prop :=
  P.globalResidualR ρ x xNext ≤ ε_abs

end StoppingCriterion

end HierOptProblem

/-! ### 4. Appendix A: General Nested ADMM (nADMM) -/

section NestedADMM

/-- Membership in the subtree rooted at `v` in `(G, root)`: `u` reaches `v` by iterating
`hG.rootParent root`. -/
def InSubtree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (root v u : V) : Prop :=
  ∃ m : ℕ, (hG.rootParent root)^[m] u = v

/-- Every vertex `u : V` belongs to the subtree of `root`. -/
theorem inSubtree_root {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (root u : V) :
    InSubtree hG root root u := by
  have hrec : ∀ t (z : V), G.dist root z = t → (hG.rootParent root)^[t] z = root := by
    intro t
    induction t with
    | zero =>
      intro z hz
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hz with h | h
      · exact h.symm
      · exact absurd (hG.connected root z) h
    | succ t iht =>
      intro z hz
      have hne : z ≠ root := by intro h; subst h; simp at hz
      have hstep := hG.dist_rootParent_add_one hne
      rw [SimpleGraph.dist_comm (u := hG.rootParent root z) (v := root),
        SimpleGraph.dist_comm (u := z) (v := root)] at hstep
      rw [Function.iterate_succ_apply]
      exact iht (hG.rootParent root z) (by omega)
  exact ⟨G.dist root u, hrec _ u rfl⟩

namespace HierOptProblem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root)

/-- Subtree variable index type `X_{d,i}` (`appendix.tex:6`) concatenating all node variables in
the subtree rooted at `v`. -/
abbrev SubtreeVarIdx (v : V) : Type _ :=
  Σ u : {u : V // InSubtree hG root v u}, Fin (P.nodeDim u.1)

/-- Subtree primal vector space for node `v`. -/
abbrev SubtreeSpace (v : V) : Type _ :=
  EuclideanSpace ℝ (P.SubtreeVarIdx v)

/-- Subtree aggregate objective function `F_{d,i}(X_{d,i}) = ∑_{u ∈ subtree(v)} f_u(x_u)`
(`appendix.tex:9`). -/
noncomputable def subtreeCost (v : V) (X : P.SubtreeSpace v) : ℝ :=
  let _ := Classical.propDecidable
  ∑ u : {u : V // InSubtree hG root v u},
    P.cost u.1 (WithLp.toLp 2 (fun j ↦ X ⟨u, j⟩))

/-- Augmented subtree single-node objective `\hat f_{d+1,j}(x; q)` (`\eqref{eq:nADMM-hatf}`). -/
noncomputable def subtreeHatCost (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (q : EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))))
    (u : EuclideanSpace ℝ (Fin (P.nodeDim w.1))) : ℝ :=
  P.cost w.1 u + (ρ / 2) * ‖(P.matB (edgeNonRoot w)).toEuclideanLin u - q‖ ^ 2

/-- Subtree constraint feasibility `\mathcal{T}_{d,i} X_{d,i} = \tau_{d,i}` (`appendix.tex:12`):
all parent-child edge equations whose parent lies in the subtree of `v`. -/
def IsSubtreeFeasible (v : V) (X : P.SubtreeSpace v) : Prop :=
  ∀ w : NonRootVertex V root,
    ∀ (hp : InSubtree hG root v (parentOf hG root w))
      (hw : InSubtree hG root v w.1),
      (P.matA w).toEuclideanLin (WithLp.toLp 2 (fun j ↦ X ⟨⟨parentOf hG root w, hp⟩, j⟩)) +
        (P.matB w).toEuclideanLin (WithLp.toLp 2 (fun j ↦ X ⟨⟨w.1, hw⟩, j⟩)) = P.rhsC w

/-- Parent-side target `v_{d,i}^k` in nADMM (`\eqref{eq:nADMM-v}`):
`v_{d,i}^k = -[B_{d,ij}]_{diag} [x_{d+1,j}^k] + c_{d,i} - ρ⁻¹ y_{d,i}^k` on child edge `w`. -/
noncomputable def nADMMTargetV (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (x : P.PrimalVec) (y : P.DualVec) :
    EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  -((P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w)) + P.rhsC (edgeNonRoot w) -
    ρ⁻¹ • P.dualAt y w

/-- Downward query `q_{d,ij}^{k+1}` in nADMM (`\eqref{eq:nADMM-q}`):
`q_{d,ij}^{k+1} = -A_{d,ij} x_{d,i}^{k+1} + c_{d,ij} - ρ⁻¹ y_{d,ij}^k`. -/
noncomputable def nADMMQueryQ (ρ : ℝ) {k : Fin (treeDepth G root - 1)}
    (w : LevelVertex G root k.succ) (xNext : P.PrimalVec) (y : P.DualVec) :
    EuclideanSpace ℝ (Fin (P.edgeDim (edgeNonRoot w))) :=
  -((P.matA (edgeNonRoot w)).toEuclideanLin (P.parentPrimalAt xNext w)) + P.rhsC (edgeNonRoot w) -
    ρ⁻¹ • P.dualAt y w

/-- Canonical flattening map from `P.PrimalVec` to the root subtree vector `P.SubtreeSpace root`.
-/
noncomputable def toRootSubtreeSpace (x : P.PrimalVec) : P.SubtreeSpace root :=
  WithLp.toLp 2 fun ⟨⟨u, _⟩, j⟩ ↦ x (nodeDepth G root u) ⟨⟨u, rfl⟩, j⟩

private lemma levelSpace_apply_eq_of_val {d₁ d₂ : Fin (treeDepth G root)} (hd : d₁.1 = d₂.1)
    (v₁ : LevelVertex G root d₁) (v₂ : LevelVertex G root d₂) (hv : v₁.1 = v₂.1)
    (j₁ : Fin (P.nodeDim v₁.1)) (j₂ : Fin (P.nodeDim v₂.1))
    (hj : cast (congrArg (fun z ↦ Fin (P.nodeDim z)) hv) j₁ = j₂)
    (x : P.PrimalVec) :
    x d₁ ⟨v₁, j₁⟩ = x d₂ ⟨v₂, j₂⟩ := by
  have hdeq : d₁ = d₂ := Fin.ext hd
  subst hdeq
  have hveq : v₁ = v₂ := Subtype.ext hv
  subst hveq
  cases hj
  rfl

private lemma toRootSubtreeSpace_apply_congr (x : P.PrimalVec) {d : Fin (treeDepth G root)}
    (v : LevelVertex G root d) {u : V} (hu : u = v.1) (hv : InSubtree hG root root u)
    (j₁ : Fin (P.nodeDim u)) (j₂ : Fin (P.nodeDim v.1))
    (hj : cast (congrArg (fun z ↦ Fin (P.nodeDim z)) hu) j₁ = j₂) :
    P.toRootSubtreeSpace x ⟨⟨u, hv⟩, j₁⟩ = x d ⟨v, j₂⟩ := by
  unfold toRootSubtreeSpace
  exact P.levelSpace_apply_eq_of_val (hu.symm ▸ v.2) ⟨u, rfl⟩ v hu j₁ j₂ hj x

private lemma levelVertex_sigma_ext {d₁ d₂ : Fin (treeDepth G root)} (hd : d₁ = d₂)
    (v₁ : LevelVertex G root d₁) (v₂ : LevelVertex G root d₂) (hv : v₁.1 = v₂.1) :
    (⟨d₁, v₁⟩ : Σ d : Fin (treeDepth G root), LevelVertex G root d) = ⟨d₂, v₂⟩ := by
  subst hd
  congr 1
  exact Subtype.ext hv

/-- `subtreeCost` at the root on `P.toRootSubtreeSpace x` equals `P.totalObj x`. -/
theorem subtreeCost_root_eq_totalObj (x : P.PrimalVec) :
    P.subtreeCost root (P.toRootSubtreeSpace x) = P.totalObj x := by
  classical
  unfold subtreeCost
  rw [P.totalObj_def]
  simp_rw [P.levelCost_def]
  have hL : (∑ u : {u : V // InSubtree hG root root u},
      P.cost u.1 (WithLp.toLp 2 (fun j ↦ (P.toRootSubtreeSpace x) ⟨u, j⟩))) =
      ∑ u : V, P.cost u (WithLp.toLp 2 (fun j ↦ x (nodeDepth G root u) ⟨⟨u, rfl⟩, j⟩)) := by
    refine Finset.sum_equiv ⟨Subtype.val, fun u ↦ ⟨u, inSubtree_root hG root u⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ (by simp) fun u _ ↦ ?_
    rfl
  have hR : (∑ d : Fin (treeDepth G root), ∑ v : LevelVertex G root d,
      P.cost v.1 (nodeProj P.nodeDim G root v (x d))) =
      ∑ p : (Σ d : Fin (treeDepth G root), LevelVertex G root d),
        P.cost p.2.1 (nodeProj P.nodeDim G root p.2 (x p.1)) :=
    (Fintype.sum_sigma' (fun d v ↦ P.cost v.1 (nodeProj P.nodeDim G root v (x d)))).symm
  rw [hL, hR]
  have hleft_inv : ∀ p : (Σ d : Fin (treeDepth G root), LevelVertex G root d),
      (⟨nodeDepth G root p.2.1, ⟨p.2.1, rfl⟩⟩ :
        Σ d : Fin (treeDepth G root), LevelVertex G root d) = p :=
    fun ⟨_, v⟩ ↦ levelVertex_sigma_ext (Fin.ext v.2) ⟨v.1, rfl⟩ v rfl
  refine Finset.sum_equiv
    ⟨fun u ↦ ⟨nodeDepth G root u, ⟨u, rfl⟩⟩, fun p ↦ p.2.1,
      fun _ ↦ rfl, hleft_inv⟩ (by simp) fun u _ ↦ ?_
  congr 1
  ext j
  exact (nodeProj_apply P.nodeDim G root (⟨u, rfl⟩ : LevelVertex G root (nodeDepth G root u))
    (x (nodeDepth G root u)) j).symm

/-- Root subtree constraint feasibility `\mathcal{T}_{1,1} X_{1,1} = \tau_{1,1}` matches
`P.IsNodeFeasible x` (`\eqref{eq:nADMM-X1:constraint}`). -/
theorem isSubtreeFeasible_root_iff [DecidableEq V] (x : P.PrimalVec) :
    P.IsSubtreeFeasible root (P.toRootSubtreeSpace x) ↔ P.IsNodeFeasible x := by
  rw [P.isNodeFeasible_iff_edge]
  constructor
  · intro h k w
    have hw := h (edgeNonRoot w) (inSubtree_root hG root _) (inSubtree_root hG root _)
    have hA : (WithLp.toLp 2 fun j ↦ (P.toRootSubtreeSpace x)
        ⟨⟨parentOf hG root (edgeNonRoot w), inSubtree_root hG root _⟩, j⟩) =
        P.parentPrimalAt x w := by
      ext j
      unfold parentPrimalAt
      exact P.toRootSubtreeSpace_apply_congr x (parentLevelVertex hG root w)
        (parentOf_edgeNonRoot w) (inSubtree_root hG root _) j _ rfl
    have hB : (WithLp.toLp 2 fun j ↦ (P.toRootSubtreeSpace x)
        ⟨⟨(edgeNonRoot w).1, inSubtree_root hG root _⟩, j⟩) = P.primalAt x w := by
      ext j
      exact (P.toRootSubtreeSpace_apply_congr x w (edgeNonRoot_val w)
        (inSubtree_root hG root _) j j rfl).trans (P.primalAt_apply x w j).symm
    rwa [hA, hB] at hw
  · intro h w hp hw
    have hne : w.1 ≠ root := w.2
    let k : Fin (treeDepth G root - 1) := ⟨G.dist root w.1 - 1, by
      have hpos := dist_pos_of_ne hG hne
      have hlt := dist_lt_treeDepth G root w.1
      omega⟩
    have hw_lv : G.dist root w.1 = k.succ.1 := by
      have hpos := dist_pos_of_ne hG hne
      simp [k]; omega
    let wl : LevelVertex G root k.succ := ⟨w.1, hw_lv⟩
    have hwk := h k wl
    have hA : (WithLp.toLp 2 fun j ↦ (P.toRootSubtreeSpace x)
        ⟨⟨parentOf hG root w, hp⟩, j⟩) = P.parentPrimalAt x wl := by
      ext j
      unfold parentPrimalAt
      exact P.toRootSubtreeSpace_apply_congr x (parentLevelVertex hG root wl)
        (parentOf_edgeNonRoot wl) hp j _ rfl
    have hB : (WithLp.toLp 2 fun j ↦ (P.toRootSubtreeSpace x)
        ⟨⟨w.1, hw⟩, j⟩) = P.primalAt x wl := by
      ext j
      exact (P.toRootSubtreeSpace_apply_congr x wl rfl hw j j rfl).trans
        (P.primalAt_apply x wl j).symm
    rw [hA, hB]
    exact hwk

end HierOptProblem

end NestedADMM

end Papers.arxiv_2609_09361
