module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Lexing Ying,
   "Variational inference and density estimation with non-negative tensor of hierarchical tucker
   format", arXiv:2606.23949 (v1), https://arxiv.org/abs/2606.23949v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2606_23949.Prerequisites.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Gauge
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Messages
public import Papers.arxiv_2606_23949.BinaryTreeHT

/-!
# Edge-Cut Unfolding Bounds, Seven-Vertex TTN Witness, Pivot Skeletons, and SVD Gauges

Formalization of the edge-cut unfolding rank bounds (Section 2.1), the seven-vertex tree tensor
network witness with a degree-2 external vertex (Appendix A, Figure 2), rooted tree parent
orientation, edge pivot skeletons, and SVD edge gauge factorizations from Xun Tang, Haoxuan Chen,
and Lexing Ying, *Variational inference and density estimation with non-negative tensor of
hierarchical tucker format* (`arXiv:2606.23949v1`, `main.tex` and
`ht_diagram.tex`), proved under standard Lean axioms.

## Main declarations

* **Edge-cut unfolding & rank bounds (`Papers.arxiv_2606_23949`)**: `ttnEdgeUnfolding`,
  `ttnEdgeUnfolding_eval`, `rank_ttnEdgeUnfolding_eval_le`, `binaryEdgeUnfolding`,
  `rank_binaryEdgeUnfolding_evalTensor_le`.
* **Seven-vertex TTN witness (`Papers.arxiv_2606_23949`)**: `figSevenTree`,
  `isTree_figSevenTree`, `figSevenExt`, `card_figSevenExt`, `zero_notMem_figSevenExt`,
  `one_notMem_figSevenExt`, `three_mem_figSevenExt_and_degree_two`,
  `not_exists_binaryLeaf_degree_two`, `figSevenWitness`, `eval_figSevenWitness_pos`,
  `eval_figSevenWitness_at_three`.
* **Rooted tree orientation, pivot skeletons & SVD gauges (`Papers.arxiv_2606_23949`)**:
  `isTreeParent`, `not_isTreeParent_root`, `isTreeParent_iff_not_symm`,
  `existsUnique_isTreeParent_of_ne`, `isTreeParent_binaryParent`,
  `isTreeParent_completeBinaryTree_iff`, `EdgePivots`, `pivotSkeleton`,
  `transpose_pivotSkeleton`, `svdLeafFactor`, `svdRootFactor`,
  `svdLeafFactor_mem_orthogonalGroup`, `svdLeafFactor_mul_transpose_svdRootFactor`,
  `svdFactors_transpose`, `svdEdgeFactor`, `svdEdgeFactor_of_isTreeParent`,
  `svdEdgeFactor_of_not_isTreeParent`, `svdEdgeFactor_congr`, `canonicalEdgeFactor`,
  `canonicalEdgeFactor_def`, `svdEdgeFactor_mul_transpose`, `canonicalEdgeFactor_mul_transpose`,
  `isUnit_det_svdEdgeFactor`, `isUnit_det_canonicalEdgeFactor`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`) and
`ht_diagram.tex`:
* Section 2.1 (`\label{sec: HT}`, lines 163–166): `ttnEdgeUnfolding`,
  `ttnEdgeUnfolding_eval`, `rank_ttnEdgeUnfolding_eval_le`, `binaryEdgeUnfolding`,
  `rank_binaryEdgeUnfolding_evalTensor_le`.
* Appendix A (`\label{sec: appendix TTNS}`, lines 504–536, and `\HTTTNSFigure` in `ht_diagram.tex`,
  lines 146–164): `figSevenTree`, `isTree_figSevenTree`, `figSevenExt`,
  `three_mem_figSevenExt_and_degree_two`, `not_exists_binaryLeaf_degree_two`, `figSevenWitness`,
  `eval_figSevenWitness_pos`, `eval_figSevenWitness_at_three`.
* Section 2.1 (`\label{eqn: Z def}`, lines 180–187) and Appendix A (lines 504–506, 538–541):
  `isTreeParent`, `EdgePivots`, `pivotSkeleton`, `svdLeafFactor`, `svdRootFactor`,
  `svdEdgeFactor`, `canonicalEdgeFactor`, `svdEdgeFactor_mul_transpose`,
  `canonicalEdgeFactor_mul_transpose`.

## Formalization Notes

None in this module; see `Papers/arxiv_2606_23949/StageOneWitnesses.lean` and
`README.md#formalization-notes` for the Stage-1 root-side SVD transpose discrepancy (`main.tex`
Section 2.1 line 186 and Appendix A line 540).
-/

public section

namespace Papers.arxiv_2606_23949

open TreeTensorNetwork
open scoped Matrix

/-! ### 1. Edge-Cut Unfolding Matrix and Bond-Rank Bounds -/

section EdgeUnfolding

/-- Edge-cut unfolding matrix of a tensor `P : ((w : ext) → Fin (phys w)) → R` across a tree
edge `hadj : T.Adj u v`, indexed by `u`-side vs `v`-side external multi-indices. -/
noncomputable def ttnEdgeUnfolding {V R : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (ext : Finset V) (phys : ext → ℕ) {u v : V} (hadj : T.Adj u v)
    (P : ((w : ext) → Fin (phys w)) → R) :
    Matrix ((w : sideExt T ext u v) → Fin (phys w.1))
      ((w : sideExt T ext v u) → Fin (phys w.1)) R :=
  Matrix.of fun i_u i_v ↦ P (spliceSide hT hadj i_u i_v)

/-- Definitional expansion of `ttnEdgeUnfolding`. -/
theorem ttnEdgeUnfolding_def {V R : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (ext : Finset V) (phys : ext → ℕ) {u v : V} (hadj : T.Adj u v)
    (P : ((w : ext) → Fin (phys w)) → R) :
    ttnEdgeUnfolding hT ext phys hadj P =
      Matrix.of fun i_u i_v ↦ P (spliceSide hT hadj i_u i_v) := by rfl

/-- Entrywise evaluation of `ttnEdgeUnfolding`. -/
@[simp, grind =] theorem ttnEdgeUnfolding_apply {V R : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (ext : Finset V) (phys : ext → ℕ) {u v : V} (hadj : T.Adj u v)
    (P : ((w : ext) → Fin (phys w)) → R) (i_u : (w : sideExt T ext u v) → Fin (phys w.1))
    (i_v : (w : sideExt T ext v u) → Fin (phys w.1)) :
    ttnEdgeUnfolding hT ext phys hadj P i_u i_v = P (spliceSide hT hadj i_u i_v) := by rfl

/-- For any tree tensor `C`, the edge-cut unfolding of `C.eval` across `hadj : T.Adj u v` factors
as the product of the two `subtreeEval` matrices over `Fin (rank ⟨s(u, v), hadj⟩)`. -/
theorem ttnEdgeUnfolding_eval {V R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} [CommSemiring R] (C : TreeTensor T ext phys rank R)
    {u v : V} (hadj : T.Adj u v) :
    ttnEdgeUnfolding hT ext phys hadj C.eval =
      (Matrix.of fun i_u (γ : Fin (rank ⟨s(u, v), hadj⟩)) ↦
        C.subtreeEval u v hadj γ i_u) *
      (Matrix.of fun i_v (γ : Fin (rank ⟨s(u, v), hadj⟩)) ↦
        C.subtreeEval v u hadj.symm (adjEdgeCast rank hadj γ) i_v)ᵀ := by
  ext i_u i_v
  rw [ttnEdgeUnfolding_apply, C.eval_eq_sum_subtreeEval hT hadj,
    restrictSide_spliceSide_left hT hadj, restrictSide_spliceSide_right hT hadj, Matrix.mul_apply]
  rfl

/-- **TTN Edge-Cut Unfolding Rank Bound**: over any commutative ring satisfying
`StrongRankCondition` (including `ℝ` and every field), the unfolding matrix of `C.eval` across
`hadj : T.Adj u v` has matrix rank at most `rank ⟨s(u, v), hadj⟩`. -/
theorem rank_ttnEdgeUnfolding_eval_le {V R : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} [CommRing R] [StrongRankCondition R]
    (C : TreeTensor T ext phys rank R) {u v : V} (hadj : T.Adj u v) :
    (ttnEdgeUnfolding hT ext phys hadj C.eval).rank ≤ rank ⟨s(u, v), hadj⟩ := by
  rw [ttnEdgeUnfolding_eval]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))

/-- Dyadic bipartition unfolding matrix of an order-`2 ^ L` tensor `P : (Fin (2 ^ L) → Fin n) → R`
at a non-root node `q` (`0 < q.1.1`), separating `dyadicBlock L q.1 q.2` from its complement. -/
def binaryEdgeUnfolding {L n : ℕ} {R : Type*} (q : BinaryTreeNode L)
    (P : (Fin (2 ^ L) → Fin n) → R) :
    Matrix (dyadicBlock L q.1 q.2 → Fin n)
      ((Finset.univ \ dyadicBlock L q.1 q.2 : Finset (Fin (2 ^ L))) → Fin n) R :=
  Matrix.of fun i_q i_f ↦ P fun j ↦
    if hj : j ∈ dyadicBlock L q.1 q.2 then i_q ⟨j, hj⟩
    else i_f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Definitional expansion of `binaryEdgeUnfolding`. -/
theorem binaryEdgeUnfolding_def {L n : ℕ} {R : Type*} (q : BinaryTreeNode L)
    (P : (Fin (2 ^ L) → Fin n) → R) :
    binaryEdgeUnfolding q P = Matrix.of fun i_q i_f ↦ P fun j ↦
      if hj : j ∈ dyadicBlock L q.1 q.2 then i_q ⟨j, hj⟩
      else i_f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩ := by rfl

/-- Entrywise evaluation of `binaryEdgeUnfolding`. -/
@[simp, grind =] theorem binaryEdgeUnfolding_apply {L n : ℕ} {R : Type*} (q : BinaryTreeNode L)
    (P : (Fin (2 ^ L) → Fin n) → R) (i_q : dyadicBlock L q.1 q.2 → Fin n)
    (i_f : (Finset.univ \ dyadicBlock L q.1 q.2 : Finset (Fin (2 ^ L))) → Fin n) :
    binaryEdgeUnfolding q P i_q i_f = P fun j ↦
      if hj : j ∈ dyadicBlock L q.1 q.2 then i_q ⟨j, hj⟩
      else i_f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩ := by rfl

/-- **Complete Binary HT Unfolding Rank Bound**: for any `C : CompleteBinaryHT L n rank R` over a
commutative ring satisfying `StrongRankCondition` and any non-root node `q` (`0 < q.1.1`), the
dyadic unfolding of `C.evalTensor` has matrix rank at most `rank (parentEdge q hq)`. -/
theorem rank_binaryEdgeUnfolding_evalTensor_le {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} {R : Type*} [CommRing R] [StrongRankCondition R]
    (C : CompleteBinaryHT L n rank R) (q : BinaryTreeNode L) (hq : 0 < q.1.1) :
    (binaryEdgeUnfolding q C.evalTensor).rank ≤ rank (parentEdge q hq) := by
  let hT := isTree_completeBinaryTree L
  let hadj := (adj_binaryParent q hq).symm
  let eL : sideExt (completeBinaryTree L) (binaryLeaves L) q (binaryParent q hq) ≃
      dyadicBlock L q.1 q.2 :=
    { toFun := fun w ↦ ⟨binaryLeafEquiv L w.1,
        (mem_splitSide_parent_leaf_iff hq w.1).mp ((mem_edgeSide_iff_mem_splitSide hT hadj).mp w.2)⟩
      invFun := fun j ↦ ⟨(binaryLeafEquiv L).symm j.1, by
        rw [mem_sideExt, mem_edgeSide_iff_mem_splitSide hT hadj, mem_splitSide_parent_leaf_iff hq,
          (binaryLeafEquiv L).apply_symm_apply]
        exact j.2⟩
      left_inv := fun w ↦ Subtype.ext ((binaryLeafEquiv L).symm_apply_apply w.1)
      right_inv := fun j ↦ Subtype.ext ((binaryLeafEquiv L).apply_symm_apply j.1) }
  let eR : sideExt (completeBinaryTree L) (binaryLeaves L) (binaryParent q hq) q ≃
      (Finset.univ \ dyadicBlock L q.1 q.2 : Finset (Fin (2 ^ L))) :=
    { toFun := fun w ↦ ⟨binaryLeafEquiv L w.1,
        (mem_parent_splitSide_leaf_iff hq w.1).mp
          ((mem_edgeSide_iff_mem_splitSide hT hadj.symm).mp w.2)⟩
      invFun := fun j ↦ ⟨(binaryLeafEquiv L).symm j.1, by
        rw [mem_sideExt, mem_edgeSide_iff_mem_splitSide hT hadj.symm,
          mem_parent_splitSide_leaf_iff hq, (binaryLeafEquiv L).apply_symm_apply]
        exact j.2⟩
      left_inv := fun w ↦ Subtype.ext ((binaryLeafEquiv L).symm_apply_apply w.1)
      right_inv := fun j ↦ Subtype.ext ((binaryLeafEquiv L).apply_symm_apply j.1) }
  have hre : binaryEdgeUnfolding q C.evalTensor =
      (ttnEdgeUnfolding hT (binaryLeaves L) (fun _ ↦ n) hadj C.eval).reindex
        (Equiv.arrowCongr eL (Equiv.refl (Fin n)))
        (Equiv.arrowCongr eR (Equiv.refl (Fin n))) := by
    ext i_q i_f
    simp only [binaryEdgeUnfolding_apply, CompleteBinaryHT.evalTensor_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, ttnEdgeUnfolding_apply]
    congr 1; funext w
    by_cases hw : w.1 ∈ (completeBinaryTree L).edgeSide q (binaryParent q hq)
    · have hj : binaryLeafEquiv L w ∈ dyadicBlock L q.1 q.2 :=
        (mem_splitSide_parent_leaf_iff hq w).mp ((mem_edgeSide_iff_mem_splitSide hT hadj).mp hw)
      rw [dite_eq_left hj, spliceSide_of_mem hT hadj _ _ hw]; rfl
    · have hj : binaryLeafEquiv L w ∉ dyadicBlock L q.1 q.2 :=
        mt (fun h ↦ (mem_edgeSide_iff_mem_splitSide hT hadj).mpr
          ((mem_splitSide_parent_leaf_iff hq w).mpr h)) hw
      rw [dite_eq_right fun h ↦ (hj h).elim, spliceSide_of_notMem hT hadj _ _ hw]; rfl
  have hedge : (⟨s(q, binaryParent q hq), hadj⟩ : (completeBinaryTree L).edgeSet) =
      parentEdge q hq := Subtype.ext Sym2.eq_swap
  rw [hre, Matrix.rank_reindex]
  exact (rank_ttnEdgeUnfolding_eval_le hT C hadj).trans_eq (congrArg rank hedge)

end EdgeUnfolding

/-! ### 2. Seven-Vertex Tree Tensor Network Witness -/

section FigSevenWitness

/-- Explicit 7-vertex tree on `Fin 7` with internal root `0`, internal hub `1`, degree-2 external
vertex `3`, and degree-1 external leaves `2, 4, 5, 6`. -/
@[expose] def figSevenTree : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨
    (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Definitional expansion of adjacency in `figSevenTree`. -/
theorem figSevenTree_def (u v : Fin 7) :
    figSevenTree.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨
      (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6) := by exact Iff.rfl

/-- Decidability of adjacency in `figSevenTree`. -/
instance instDecidableRelFigSevenTreeAdj : DecidableRel figSevenTree.Adj := fun u v ↦ by
  dsimp [figSevenTree]; infer_instance

/-- `figSevenTree` is a finite tree on `Fin 7`. -/
theorem isTree_figSevenTree : figSevenTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hr : ∀ u : Fin 7, figSevenTree.Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (v := 3) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact ⟨⟨fun u v ↦ (hr u).symm.trans (hr v)⟩, by decide⟩

/-- External vertex finset `{2, 3, 4, 5, 6}` of `figSevenTree`, carrying five physical legs. -/
@[expose] def figSevenExt : Finset (Fin 7) := {2, 3, 4, 5, 6}

/-- Definitional expansion of `figSevenExt`. -/
theorem figSevenExt_def : figSevenExt = ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by rfl

/-- `figSevenExt` contains exactly `5` external vertices. -/
@[simp] theorem card_figSevenExt : figSevenExt.card = 5 := by decide

/-- Root vertex `0` is internal (`0 ∉ figSevenExt`). -/
theorem zero_notMem_figSevenExt : (0 : Fin 7) ∉ figSevenExt := by decide

/-- Hub vertex `1` is internal (`1 ∉ figSevenExt`). -/
theorem one_notMem_figSevenExt : (1 : Fin 7) ∉ figSevenExt := by decide

/-- Vertex `3` belongs to `figSevenExt` while having degree `2` in `figSevenTree` (two tree bonds
and one physical leg). -/
theorem three_mem_figSevenExt_and_degree_two :
    (3 : Fin 7) ∈ figSevenExt ∧ figSevenTree.degree 3 = 2 := by decide

/-- In contrast to `figSevenTree`, no external vertex in `binaryLeaves L` has degree `2` in
`completeBinaryTree L`. -/
theorem not_exists_binaryLeaf_degree_two (L : ℕ) :
    ¬ ∃ q ∈ binaryLeaves L, (completeBinaryTree L).degree q = 2 := by
  rintro ⟨q, hq, hdeg⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hq0 : q = binaryRoot 0 := eq_binaryRoot_iff.mpr (by have := q.1.isLt; omega)
    rw [hq0, degree_binaryRoot_zero] at hdeg; omega
  · rw [degree_leaf hL hq] at hdeg; omega

/-- Concrete strictly positive rank-2 tree tensor network on `figSevenTree` with binary physical
and bond indices. -/
def figSevenWitness : TreeTensor figSevenTree figSevenExt (fun _ ↦ 2) (fun _ ↦ 2) ℝ :=
  TreeTensor.ofExtInt
    (fun q s β ↦ if ∀ e : figSevenTree.incidenceSet q.1, β e = s then 2 else 1)
    (fun q β ↦ if ∀ e : figSevenTree.incidenceSet q.1, β e = 0 then 2 else 1)

/-- Definitional expansion of `figSevenWitness`. -/
theorem figSevenWitness_def :
    figSevenWitness = TreeTensor.ofExtInt
      (fun q s β ↦ if ∀ e : figSevenTree.incidenceSet q.1, β e = s then 2 else 1)
      (fun q β ↦ if ∀ e : figSevenTree.incidenceSet q.1, β e = 0 then 2 else 1) := by rfl

/-- Every global tensor entry of `figSevenWitness.eval` is strictly positive. -/
theorem eval_figSevenWitness_pos (i : (q : figSevenExt) → Fin 2) : 0 < figSevenWitness.eval i := by
  refine TreeTensor.eval_pos (fun q p β ↦ ?_) (fun _ ↦ Nat.zero_lt_two) i
  by_cases hq : q ∈ figSevenExt
  · rw [figSevenWitness_def, TreeTensor.core_ofExtInt_of_mem _ _ hq]
    split_ifs <;> norm_num
  · rw [figSevenWitness_def, TreeTensor.core_ofExtInt_of_notMem _ _ hq]
    split_ifs <;> norm_num

/-- Node contraction identity for `figSevenWitness` at the degree-2 external vertex `3`, factoring
`figSevenWitness.eval i` through `extSlice 3` and the subtree contractions from `0` and `6`. -/
theorem eval_figSevenWitness_at_three (i : (q : figSevenExt) → Fin 2) :
    figSevenWitness.eval i =
      ∑ β : figSevenTree.incidenceSet 3 → Fin 2,
        figSevenWitness.extSlice 3 (by decide) (i ⟨3, by decide⟩) β *
          (figSevenWitness.subtreeEval 0 3 (by decide : figSevenTree.Adj 0 3)
              (β ⟨s(3, 0), by decide, Sym2.mem_mk_left 3 0⟩)
              (restrictSide (T := figSevenTree) (Vext := figSevenExt) 0 3 i) *
            figSevenWitness.subtreeEval 6 3 (by decide : figSevenTree.Adj 6 3)
              (β ⟨s(3, 6), by decide, Sym2.mem_mk_left 3 6⟩)
              (restrictSide (T := figSevenTree) (Vext := figSevenExt) 6 3 i)) := by
  rw [figSevenWitness.eval_eq_sum_node_prod_subtreeEval_neighbor isTree_figSevenTree 3 i]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcore : figSevenWitness.nodeCoreEval 3 i β =
      figSevenWitness.extSlice 3 (by decide) (i ⟨3, by decide⟩) β := by
    simp [TreeTensor.nodeCoreEval_apply,
      restrictNodePhys_of_mem (by decide : (3 : Fin 7) ∈ figSevenExt)]
  let v0 : figSevenTree.neighborSet 3 := ⟨0, by decide⟩
  let v6 : figSevenTree.neighborSet 3 := ⟨6, by decide⟩
  have huniv : (Finset.univ : Finset (figSevenTree.neighborSet 3)) = {v0, v6} := by
    ext ⟨v, hv⟩; rw [SimpleGraph.mem_neighborSet, figSevenTree_def] at hv
    fin_cases v <;> simp_all [v0, v6]
  rw [hcore, huniv, Finset.prod_pair (by decide : v0 ≠ v6)]
  rfl

end FigSevenWitness

/-! ### 3. Rooted Tree Orientation, Edge Pivot Skeletons, and SVD Edge Gauges -/

section OrientationAndGauges

/-- In a tree `T` (`hT : T.IsTree`) oriented by a prescribed root `r₀ : V`, vertex `p` is the
parent of `q` when `T.Adj p q` and `r₀` lies on the `p`-side `hT.splitSide p q`. -/
def isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ p q : V) : Prop :=
  T.Adj p q ∧ r₀ ∈ hT.splitSide p q

/-- Definitional expansion of `isTreeParent`. -/
theorem isTreeParent_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ p q : V) :
    isTreeParent hT r₀ p q ↔ T.Adj p q ∧ r₀ ∈ hT.splitSide p q := by exact Iff.rfl

/-- Simplification characterization of `isTreeParent`. -/
@[simp, grind =] theorem isTreeParent_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ p q : V) : isTreeParent hT r₀ p q ↔ T.Adj p q ∧ r₀ ∈ hT.splitSide p q := by exact Iff.rfl

/-- The prescribed root `r₀` has no parent in `T`. -/
theorem not_isTreeParent_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ p : V) :
    ¬ isTreeParent hT r₀ p r₀ :=
  fun ⟨hadj, hr⟩ ↦ hT.notMem_splitSide_of_adj hadj hr

/-- Exact edge orientation dichotomy: across any edge `hadj : T.Adj u v`, `u` is the parent of `v`
if and only if `v` is not the parent of `u`. -/
theorem isTreeParent_iff_not_symm {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {u v : V} (hadj : T.Adj u v) :
    isTreeParent hT r₀ u v ↔ ¬ isTreeParent hT r₀ v u := by
  simp only [isTreeParent_iff, hadj, hadj.symm, true_and, ← hT.compl_splitSide hadj,
    Set.mem_compl_iff, not_not]

/-- Every non-root vertex `q ≠ r₀` in a tree `T` has a unique parent relative to `r₀`. -/
theorem existsUnique_isTreeParent_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r₀ q : V} (hq : q ≠ r₀) : ∃! p : V, isTreeParent hT r₀ p q := by
  obtain ⟨p, ⟨⟨hpq, _⟩, hr⟩, huniq⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := q) (u := q) (v := r₀)).mp
      ⟨hT.isAncestor_root q r₀, hq.symm⟩
  exact ⟨p, ⟨hpq.symm, hr⟩, fun p' ⟨hp'q, hr'⟩ ↦
    huniq p' ⟨⟨hp'q.symm, hT.isAncestor_root q p'⟩, hr'⟩⟩

/-- On `completeBinaryTree L` with root `binaryRoot L`, `binaryParent q hq` satisfies
`isTreeParent` for every non-root node `q` (`0 < q.1.1`). -/
theorem isTreeParent_binaryParent {L : ℕ} (q : BinaryTreeNode L) (hq : 0 < q.1.1) :
    isTreeParent (isTree_completeBinaryTree L) (binaryRoot L) (binaryParent q hq) q := by
  refine ⟨adj_binaryParent q hq, ?_⟩
  rw [← (isTree_completeBinaryTree L).compl_splitSide (adj_binaryParent q hq).symm,
    Set.mem_compl_iff, mem_splitSide_parent_iff hq]
  simp only [binaryRoot_level, nonpos_iff_eq_zero]
  omega

/-- On `completeBinaryTree L`, `isTreeParent` at a non-root node `q` (`0 < q.1.1`) uniquely
selects `binaryParent q hq`. -/
theorem isTreeParent_completeBinaryTree_iff {L : ℕ} {p q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    isTreeParent (isTree_completeBinaryTree L) (binaryRoot L) p q ↔ p = binaryParent q hq := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ isTreeParent_binaryParent q hq⟩
  have hne : q ≠ binaryRoot L := fun heq ↦ by rw [heq, binaryRoot_level] at hq; omega
  exact (existsUnique_isTreeParent_of_ne (isTree_completeBinaryTree L) hne).unique hp
    (isTreeParent_binaryParent q hq)

/-- Directed edge-pivot selection data on a tree `T`, assigning `rank ⟨s(q, v), hadj⟩` branch
multi-indices `w^{(q → v)}_s` on `sideExt T ext q v` to each directed edge `hadj : T.Adj q v`. -/
structure EdgePivots {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (ext : Finset V)
    (phys : ext → ℕ) (rank : T.edgeSet → ℕ) where
  /-- Selected branch pivots on `sideExt T ext q v` along `hadj : T.Adj q v`. -/
  pivots : ∀ {q v : V} (hadj : T.Adj q v),
    Fin (rank ⟨s(q, v), hadj⟩) → (w : sideExt T ext q v) → Fin (phys w.1)

/-- Edge skeleton matrix `Z_{(q, v)}` obtained by evaluating `P` on pairs of `q`-side and `v`-side
pivots across `hadj : T.Adj q v`. -/
noncomputable def pivotSkeleton {V R : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    {q v : V} (hadj : T.Adj q v) :
    Matrix (Fin (rank ⟨s(q, v), hadj⟩)) (Fin (rank ⟨s(q, v), hadj⟩)) R :=
  Matrix.of fun s t ↦ P (spliceSide hT hadj (piv.pivots hadj s)
    (piv.pivots hadj.symm (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) t)))

/-- Definitional expansion of `pivotSkeleton`. -/
theorem pivotSkeleton_def {V R : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    {q v : V} (hadj : T.Adj q v) :
    pivotSkeleton P piv hadj = Matrix.of fun s t ↦
      P (spliceSide hT hadj (piv.pivots hadj s)
        (piv.pivots hadj.symm (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) t))) := by rfl

/-- Entrywise evaluation of `pivotSkeleton`. -/
@[simp, grind =] theorem pivotSkeleton_apply {V R : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    {q v : V} (hadj : T.Adj q v) (s t : Fin (rank ⟨s(q, v), hadj⟩)) :
    pivotSkeleton P piv hadj s t = P (spliceSide hT hadj (piv.pivots hadj s)
      (piv.pivots hadj.symm (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) t))) := by rfl

private lemma spliceSide_symm {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {ext : Finset V} {Y : ext → Type*} {u v : V} (hadj : T.Adj u v)
    (i_u : (w : sideExt T ext u v) → Y w.1) (i_v : (w : sideExt T ext v u) → Y w.1) :
    spliceSide hT hadj i_u i_v = spliceSide hT hadj.symm i_v i_u := by
  funext w; by_cases hw : w.1 ∈ T.edgeSide u v
  · rw [spliceSide_of_mem hT hadj _ _ hw,
      spliceSide_of_notMem hT hadj.symm _ _ fun h ↦ (mem_edgeSide_swap_iff_notMem hT hadj).mp h hw]
  · rw [spliceSide_of_notMem hT hadj _ _ hw,
      spliceSide_of_mem hT hadj.symm _ _ ((mem_edgeSide_swap_iff_notMem hT hadj).mpr hw)]

/-- Reversing the edge direction `(q, v) ↔ (v, q)` transposes `pivotSkeleton` up to `finCongr`
along `Sym2.eq_swap`. -/
theorem transpose_pivotSkeleton {V R : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    {q v : V} (hadj : T.Adj q v) :
    let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
      (⟨s(v, q), hadj.symm⟩ : T.edgeSet) = ⟨s(q, v), hadj⟩))
    (pivotSkeleton P piv hadj)ᵀ = (pivotSkeleton P piv hadj.symm).reindex iso iso := by
  intro iso; ext s t
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    pivotSkeleton_apply, spliceSide_symm hT hadj]
  rfl

/-- Leaf-toward-root `(pivot × bond)` factor `A_{q → v} := D.U` extracted from a square `FullSVD`
`D` of `Z_{(q, v)}` when `v` is the parent of `q`. -/
def svdLeafFactor {r : ℕ} (D : Matrix.FullSVD r r) : Matrix (Fin r) (Fin r) ℝ := D.U

/-- Definitional expansion of `svdLeafFactor`. -/
theorem svdLeafFactor_def {r : ℕ} (D : Matrix.FullSVD r r) : svdLeafFactor D = D.U := by rfl

/-- Root-toward-leaf `(pivot × bond)` factor `A_{v → q} := D.V * D.sigmaMatrixᵀ` (`W Σ`)
extracted from a square `FullSVD` `D` of `Z_{(q, v)}` when `v` is the parent of `q`. -/
def svdRootFactor {r : ℕ} (D : Matrix.FullSVD r r) : Matrix (Fin r) (Fin r) ℝ :=
  D.V * D.sigmaMatrixᵀ

/-- Definitional expansion of `svdRootFactor`. -/
theorem svdRootFactor_def {r : ℕ} (D : Matrix.FullSVD r r) :
    svdRootFactor D = D.V * D.sigmaMatrixᵀ := by rfl

/-- For any full SVD `D` of `Z`, `svdLeafFactor D` is orthogonal and has orthonormal columns. -/
theorem svdLeafFactor_mem_orthogonalGroup {r : ℕ} {D : Matrix.FullSVD r r}
    {Z : Matrix (Fin r) (Fin r) ℝ} (hD : D.IsFullSVD Z) :
    svdLeafFactor D ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ (svdLeafFactor D).IsOrthonormalCols := by
  have hU := (Matrix.FullSVD.isFullSVD_iff D Z).mp hD |>.1
  exact ⟨hU, Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU)⟩

/-- Consistent `(pivot × bond)` factorization `svdLeafFactor D * (svdRootFactor D)ᵀ = Z`. -/
theorem svdLeafFactor_mul_transpose_svdRootFactor {r : ℕ} {D : Matrix.FullSVD r r}
    {Z : Matrix (Fin r) (Fin r) ℝ} (hD : D.IsFullSVD Z) :
    svdLeafFactor D * (svdRootFactor D)ᵀ = Z := by
  have hZ := (Matrix.FullSVD.isFullSVD_iff D Z).mp hD |>.2.2.2.2
  rw [svdLeafFactor_def, svdRootFactor_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc, ← Matrix.FullSVD.eval_def, ← hZ]

/-- Orientation symmetry of `svdLeafFactor` and `svdRootFactor` under `D.transpose`: when `(q, v)`
is swapped (`q` parent of `v`), `D.transpose` yields `D.V` (`W`) and
`D.U * D.sigmaMatrix` (`U Σ`). -/
theorem svdFactors_transpose {r : ℕ} (D : Matrix.FullSVD r r) :
    svdLeafFactor D.transpose = D.V ∧ svdRootFactor D.transpose = D.U * D.sigmaMatrix :=
  ⟨by rfl, by
    rw [svdRootFactor_def, Matrix.FullSVD.transpose_V, Matrix.FullSVD.transpose_sigmaMatrix,
      Matrix.transpose_transpose]⟩

/-- Root-oriented `(pivot × bond)` edge factor `A_{u → v}` across any directed edge
`hadj : T.Adj u v` given a family of square `FullSVD`s `svd`, absorbing `Σ` into the
root-toward-leaf factor. -/
noncomputable def svdEdgeFactor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) :
    Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) ℝ := by
  classical
  exact if isTreeParent hT r₀ v u then svdLeafFactor (svd hadj)
    else
      let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
        (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
      (svdRootFactor (svd hadj.symm)).reindex iso iso

/-- Reduction of `svdEdgeFactor` on a leaf-toward-parent edge (`isTreeParent hT r₀ v u`). -/
theorem svdEdgeFactor_of_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) (hp : isTreeParent hT r₀ v u) :
    svdEdgeFactor hT r₀ svd hadj = svdLeafFactor (svd hadj) := by
  dsimp only [svdEdgeFactor]; exact ite_eq_left hp

/-- Reduction of `svdEdgeFactor` on a parent-toward-leaf edge (`¬ isTreeParent hT r₀ v u`). -/
theorem svdEdgeFactor_of_not_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) (hnp : ¬ isTreeParent hT r₀ v u) :
    svdEdgeFactor hT r₀ svd hadj =
      let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
        (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
      (svdRootFactor (svd hadj.symm)).reindex iso iso := by
  dsimp only [svdEdgeFactor]; exact ite_eq_right fun h ↦ (hnp h).elim

/-- Congruence of `svdEdgeFactor` when two SVD families agree on every directed edge. -/
theorem svdEdgeFactor_congr {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {rank : T.edgeSet → ℕ}
    {svd₁ svd₂ : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)}
    (h : ∀ {q v : V} (hadj : T.Adj q v), svd₁ hadj = svd₂ hadj)
    {u v : V} (hadj : T.Adj u v) :
    svdEdgeFactor hT r₀ svd₁ hadj = svdEdgeFactor hT r₀ svd₂ hadj := by
  by_cases hp : isTreeParent hT r₀ v u
  · rw [svdEdgeFactor_of_isTreeParent hT r₀ svd₁ hadj hp,
      svdEdgeFactor_of_isTreeParent hT r₀ svd₂ hadj hp, h hadj]
  · rw [svdEdgeFactor_of_not_isTreeParent hT r₀ svd₁ hadj hp,
      svdEdgeFactor_of_not_isTreeParent hT r₀ svd₂ hadj hp, h hadj.symm]

/-- Canonical Stage-1 edge factor `A_{u → v}` obtained from `Matrix.canonicalFullSVD` applied to
each child-to-parent skeleton `pivotSkeleton P piv`. -/
noncomputable def canonicalEdgeFactor {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {u v : V} (hadj : T.Adj u v) :
    Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) ℝ :=
  svdEdgeFactor hT r₀ (fun h ↦ Matrix.canonicalFullSVD (pivotSkeleton P piv h)) hadj

/-- Definitional expansion of `canonicalEdgeFactor`. -/
theorem canonicalEdgeFactor_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {u v : V} (hadj : T.Adj u v) :
    canonicalEdgeFactor hT r₀ P piv hadj =
      svdEdgeFactor hT r₀ (fun h ↦ Matrix.canonicalFullSVD (pivotSkeleton P piv h)) hadj := by rfl

/-- Across **every** directed edge `hadj : T.Adj u v` (in both leaf-toward-root and root-toward-leaf
directions), `svdEdgeFactor` factors `pivotSkeleton P piv hadj` as `A_{u → v} * A_{v → u}ᵀ`. -/
theorem svdEdgeFactor_mul_transpose {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)}
    (hsvd : ∀ {q v : V} (h : T.Adj q v),
      isTreeParent hT r₀ v q → (svd h).IsFullSVD (pivotSkeleton P piv h))
    {u v : V} (hadj : T.Adj u v) :
    let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
      (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
    svdEdgeFactor hT r₀ svd hadj * ((svdEdgeFactor hT r₀ svd hadj.symm).reindex iso iso)ᵀ =
      pivotSkeleton P piv hadj := by
  classical
  intro iso
  by_cases hp : isTreeParent hT r₀ v u
  · have hnp : ¬ isTreeParent hT r₀ u v := (isTreeParent_iff_not_symm hT r₀ hadj).not.mpr (by simpa)
    have h1 : svdEdgeFactor hT r₀ svd hadj = svdLeafFactor (svd hadj) :=
      svdEdgeFactor_of_isTreeParent hT r₀ svd hadj hp
    have h2 : (svdEdgeFactor hT r₀ svd hadj.symm).reindex iso iso = svdRootFactor (svd hadj) := by
      rw [svdEdgeFactor_of_not_isTreeParent hT r₀ svd hadj.symm hnp]; ext a b; rfl
    rw [h1, h2]; exact svdLeafFactor_mul_transpose_svdRootFactor (hsvd hadj hp)
  · have hp' : isTreeParent hT r₀ u v := (isTreeParent_iff_not_symm hT r₀ hadj).mpr hp
    have h1 : svdEdgeFactor hT r₀ svd hadj = (svdRootFactor (svd hadj.symm)).reindex iso iso :=
      svdEdgeFactor_of_not_isTreeParent hT r₀ svd hadj hp
    have h2 : svdEdgeFactor hT r₀ svd hadj.symm = svdLeafFactor (svd hadj.symm) :=
      svdEdgeFactor_of_isTreeParent hT r₀ svd hadj.symm hp'
    have htr := congrArg Matrix.transpose (svdLeafFactor_mul_transpose_svdRootFactor
      (hsvd hadj.symm hp'))
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_pivotSkeleton P piv hadj.symm] at htr
    rw [h1, h2]
    ext a b
    have hentry := congrFun (congrFun htr (iso.symm a)) (iso.symm b)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply] at hentry ⊢
    exact (Fintype.sum_equiv iso _ _ fun x ↦ by simp [iso]).symm.trans hentry

/-- Across every directed edge `hadj : T.Adj u v`, `canonicalEdgeFactor` satisfies
`A_{u → v} * A_{v → u}ᵀ = pivotSkeleton P piv hadj`. -/
theorem canonicalEdgeFactor_mul_transpose {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {u v : V} (hadj : T.Adj u v) :
    let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
      (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
    canonicalEdgeFactor hT r₀ P piv hadj *
        ((canonicalEdgeFactor hT r₀ P piv hadj.symm).reindex iso iso)ᵀ =
      pivotSkeleton P piv hadj :=
  svdEdgeFactor_mul_transpose hT r₀ P piv
    (fun h _ ↦ Matrix.isFullSVD_canonicalFullSVD (pivotSkeleton P piv h)) hadj

/-- Whenever `pivotSkeleton P piv hadj` is nonsingular (`IsUnit det`), `svdEdgeFactor` is
invertible (`IsUnit det`). -/
theorem isUnit_det_svdEdgeFactor {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)}
    (hsvd : ∀ {q v : V} (h : T.Adj q v),
      isTreeParent hT r₀ v q → (svd h).IsFullSVD (pivotSkeleton P piv h))
    {u v : V} (hadj : T.Adj u v) (hdet : IsUnit (pivotSkeleton P piv hadj).det) :
    IsUnit (svdEdgeFactor hT r₀ svd hadj).det := by
  have hmul := congrArg Matrix.det (svdEdgeFactor_mul_transpose hT r₀ P piv hsvd hadj)
  rw [Matrix.det_mul] at hmul
  have hne : (svdEdgeFactor hT r₀ svd hadj).det *
      ((svdEdgeFactor hT r₀ svd hadj.symm).reindex _ _)ᵀ.det ≠ 0 :=
    hmul.symm ▸ isUnit_iff_ne_zero.mp hdet
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).1

/-- Whenever `pivotSkeleton P piv hadj` is nonsingular, `canonicalEdgeFactor` is invertible. -/
theorem isUnit_det_canonicalEdgeFactor {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → ℝ) (piv : EdgePivots T hT ext phys rank)
    {u v : V} (hadj : T.Adj u v) (hdet : IsUnit (pivotSkeleton P piv hadj).det) :
    IsUnit (canonicalEdgeFactor hT r₀ P piv hadj).det :=
  isUnit_det_svdEdgeFactor hT r₀ P piv
    (fun h _ ↦ Matrix.isFullSVD_canonicalFullSVD (pivotSkeleton P piv h)) hadj hdet

end OrientationAndGauges

end Papers.arxiv_2606_23949
