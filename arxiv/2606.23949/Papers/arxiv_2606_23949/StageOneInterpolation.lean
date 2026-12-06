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

public import Papers.arxiv_2606_23949.StageOneUnfolding

/-!
# Hierarchical Tucker and Tree Tensor Network Stage-One Interpolation Solver

Formalization of the Stage-1 local node pivot linear systems, general TTN Stage-1 solver and
uniqueness, exact Stage-1 recovery under nonsingular edge pivot skeletons, and the complete binary
HT specialization (`IsStageOneMiddleSolution`, `IsStageOneLeafSolution`, `IsStageOneRootSolution`,
`stageOneBinaryHTOfSVD`, `stageOneBinaryHT`) from Section 2.1 and Appendix A
of Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with
non-negative tensor of hierarchical tucker format* (`arXiv:2606.23949v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* **General TTN Stage-1 system & recovery (`Papers.arxiv_2606_23949`)**: `glueNodeExtIdx`,
  `restrictNodePhys_glueNodeExtIdx`, `glueNodeExtIdx_of_mem_edgeSide`, `ttnPivotRHS`,
  `branchPivotMatrix`, `branchPivotMatrix_mul_transpose`, `ttnPivotRHS_eval`,
  `IsStageOneNodeSolution`, `stageOneTTNOfEdgeFactors`, `core_stageOneTTNOfEdgeFactors`,
  `stageOneTTN`, `stageOneTTNOfEdgeFactors_solves`, `stageOneTTNOfEdgeFactors_unique`,
  `stageOneTTN_solves`, `eval_stageOneTTNOfEdgeFactors_eq`, `eval_stageOneTTN_eq`.
* **Complete binary HT specialization & bridge (`Papers.arxiv_2606_23949`)**: `toDyadicIdx`,
  `evalTensor_comp_binaryLeafEquiv`, `middlePivotRHS`, `leafPivotRHS`, `rootPivotRHS`,
  `IsStageOneMiddleSolution`, `IsStageOneLeafSolution`, `IsStageOneRootSolution`,
  `isStageOneMiddleSolution_of_isStageOneNodeSolution`,
  `isStageOneLeafSolution_of_isStageOneNodeSolution`,
  `isStageOneRootSolution_of_isStageOneNodeSolution`, `stageOneBinaryHTOfSVD`,
  `stageOneBinaryHT`, `stageOneBinaryHTOfSVD_solves`, `evalTensor_stageOneBinaryHTOfSVD_eq`,
  `stageOneBinaryHT_solves`, `evalTensor_stageOneBinaryHT_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* Section 2.1 (`\label{eqn: B def}`,
  lines 188–218): `toDyadicIdx`, `middlePivotRHS`, `leafPivotRHS`, `rootPivotRHS`,
  `IsStageOneMiddleSolution`, `IsStageOneLeafSolution`, `IsStageOneRootSolution`,
  `stageOneBinaryHTOfSVD`, `stageOneBinaryHT`, `stageOneBinaryHT_solves`,
  `evalTensor_stageOneBinaryHT_eq`.
* Appendix A (`\label{eqn: ttns B def}`, lines 541–560):
  `glueNodeExtIdx`, `ttnPivotRHS`, `branchPivotMatrix`, `ttnPivotRHS_eval`,
  `IsStageOneNodeSolution`, `stageOneTTNOfEdgeFactors`, `stageOneTTN`,
  `stageOneTTNOfEdgeFactors_solves`, `stageOneTTNOfEdgeFactors_unique`, `stageOneTTN_solves`,
  `eval_stageOneTTNOfEdgeFactors_eq`, `eval_stageOneTTN_eq`.

## Formalization Notes

None in this module (using the consistent `svdRootFactor D = D.V * D.sigmaMatrixᵀ`); see
`Papers/arxiv_2606_23949/StageOneWitnesses.lean` and `README.md#formalization-notes` for the
root-side transpose counterexample (`main.tex` Section 2.1 line 186 and Appendix A line 540).
-/

public section

namespace Papers.arxiv_2606_23949

open TreeTensorNetwork
open scoped Matrix

/-! ### 1. General TTN Node Pivot Linear Systems, Stage-One Solver, and Exact Recovery -/

section StageOneSystemAndRecovery

private lemma reindex_mul_self {m n : Type*} [Fintype m] [Fintype n] {R : Type*} [Semiring R]
    (e : m ≃ n) (A B : Matrix m m R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm
    (fun x : n ↦ A (e.symm i) (e.symm x) * B (e.symm x) (e.symm j))
    (fun y : m ↦ A (e.symm i) y * B y (e.symm j)) fun _ ↦ rfl).symm

/-- Assemble a global physical multi-index on `ext` around vertex `q` from local physical index
`p : NodePhys ext phys q` and incoming branch pivots `α e` across `e : T.incidenceSet q`. -/
noncomputable def glueNodeExtIdx {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (ext : Finset V) (phys : ext → ℕ) {rank : T.edgeSet → ℕ}
    (piv : EdgePivots T hT ext phys rank) (q : V) (p : NodePhys ext phys q)
    (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) (w : ext) : Fin (phys w) :=
  if hw : w.1 = q then
    let hq : q ∈ ext := hw ▸ w.2
    Fin.cast (congrArg phys (Subtype.ext hw.symm)) (nodePhysEquivOfMem hq p)
  else
    let h := existsUnique_neighbor_mem_edgeSide hT hw
    let v := Classical.choose h
    let e := (incidenceEquivNeighbor q).symm v
    let he : (⟨s(q, v.1), v.2⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩ :=
      Subtype.ext (incidenceEquivNeighbor_symm_apply_val q v).symm
    piv.pivots v.2.symm
      (Fin.cast (congrArg rank (he.trans (Subtype.ext Sym2.eq_swap))) (α e))
      ⟨w, (Classical.choose_spec h).1⟩

/-- Evaluation of `glueNodeExtIdx` at the vertex `q` itself (`hq : q ∈ ext`). -/
theorem glueNodeExtIdx_of_self {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (ext : Finset V) (phys : ext → ℕ) {rank : T.edgeSet → ℕ}
    (piv : EdgePivots T hT ext phys rank) {q : V} (hq : q ∈ ext) (p : NodePhys ext phys q)
    (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    glueNodeExtIdx hT ext phys piv q p α ⟨q, hq⟩ = nodePhysEquivOfMem hq p := by
  dsimp only [glueNodeExtIdx]; rw [dite_eq_left rfl]; exact Fin.ext rfl

/-- Restricting `glueNodeExtIdx` at `q` recovers the local physical index `p`. -/
theorem restrictNodePhys_glueNodeExtIdx {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (ext : Finset V) (phys : ext → ℕ) {rank : T.edgeSet → ℕ}
    (piv : EdgePivots T hT ext phys rank) (q : V) (p : NodePhys ext phys q)
    (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    restrictNodePhys ext phys q (glueNodeExtIdx hT ext phys piv q p α) = p := by
  by_cases hq : q ∈ ext
  · rw [restrictNodePhys_of_mem hq, glueNodeExtIdx_of_self, Equiv.symm_apply_apply]
  · rw [restrictNodePhys_of_notMem hq]
    exact (nodePhys_subsingleton_of_notMem hq).elim _ p

/-- On every neighbor branch `sideExt T ext v.1 q` (`v : T.neighborSet q`), `glueNodeExtIdx`
restricts to the selected pivot on `v → q` indexed by `α ((incidenceEquivNeighbor q).symm v)`. -/
theorem glueNodeExtIdx_of_mem_edgeSide {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (ext : Finset V) (phys : ext → ℕ)
    {rank : T.edgeSet → ℕ} (piv : EdgePivots T hT ext phys rank) (q : V) (p : NodePhys ext phys q)
    (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) (v : T.neighborSet q)
    (w : sideExt T ext v.1 q) :
    let e := (incidenceEquivNeighbor q).symm v
    let he : (⟨s(q, v.1), v.2⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩ :=
      Subtype.ext (incidenceEquivNeighbor_symm_apply_val q v).symm
    glueNodeExtIdx hT ext phys piv q p α w.1 =
      piv.pivots v.2.symm
        (Fin.cast (congrArg rank (he.trans (Subtype.ext Sym2.eq_swap))) (α e)) w := by
  intro e he
  have hne : w.1.1 ≠ q := fun hq ↦ by
    have hm := w.2; rw [mem_sideExt, hq, mem_edgeSide_iff_mem_splitSide hT v.2.symm] at hm
    exact hT.notMem_splitSide_of_adj v.2.symm hm
  dsimp only [glueNodeExtIdx]; rw [dite_eq_right fun h ↦ (hne h).elim]
  have hv : Classical.choose (existsUnique_neighbor_mem_edgeSide hT hne) = v :=
    ((Classical.choose_spec (existsUnique_neighbor_mem_edgeSide hT hne)).2 v w.2).symm
  have hgen : ∀ (v' : T.neighborSet q) (hv' : v' = v) (hw' : w.1 ∈ sideExt T ext v'.1 q),
      let e' := (incidenceEquivNeighbor q).symm v'
      let he' : (⟨s(q, v'.1), v'.2⟩ : T.edgeSet) = ⟨e'.1, e'.2.1⟩ :=
        Subtype.ext (incidenceEquivNeighbor_symm_apply_val q v').symm
      piv.pivots v'.2.symm
          (Fin.cast (congrArg rank (he'.trans (Subtype.ext Sym2.eq_swap))) (α e')) ⟨w.1, hw'⟩ =
        piv.pivots v.2.symm
          (Fin.cast (congrArg rank (he.trans (Subtype.ext Sym2.eq_swap))) (α e)) w := by
    rintro _ rfl _; rfl
  exact hgen _ hv _

/-- General TTN node pivot right-hand side `B_q` evaluating `P` at local physical index `p` and
one branch pivot per incident edge of `q`. -/
noncomputable def ttnPivotRHS {V R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    (q : V) (p : NodePhys ext phys q) (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    R :=
  P (glueNodeExtIdx hT ext phys piv q p α)

/-- Definitional expansion of `ttnPivotRHS`. -/
theorem ttnPivotRHS_def {V R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    (q : V) (p : NodePhys ext phys q) (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    ttnPivotRHS P piv q p α = P (glueNodeExtIdx hT ext phys piv q p α) := by rfl

/-- Entrywise evaluation of `ttnPivotRHS`. -/
@[simp, grind =] theorem ttnPivotRHS_apply {V R : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
    (P : ((w : ext) → Fin (phys w)) → R) (piv : EdgePivots T hT ext phys rank)
    (q : V) (p : NodePhys ext phys q) (α : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    ttnPivotRHS P piv q p α = P (glueNodeExtIdx hT ext phys piv q p α) := by rfl

/-- Branch pivot evaluation matrix `Φ_{u → v}(s, γ)` along a directed edge `hadj : T.Adj u v`. -/
noncomputable def branchPivotMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} [CommSemiring R] (C : TreeTensor T ext phys rank R)
    (piv : EdgePivots T hT ext phys rank) {u v : V} (hadj : T.Adj u v) :
    Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R :=
  Matrix.of fun s γ ↦ C.subtreeEval u v hadj γ (piv.pivots hadj s)

/-- Across any directed edge `hadj : T.Adj u v`, `branchPivotMatrix` factors the edge skeleton of
`C.eval` as `Φ_{u → v} * Φ_{v → u}ᵀ`. -/
theorem branchPivotMatrix_mul_transpose {V R : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} [CommSemiring R]
    (C : TreeTensor T ext phys rank R) (piv : EdgePivots T hT ext phys rank)
    {u v : V} (hadj : T.Adj u v) :
    let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
      (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
    branchPivotMatrix C piv hadj * ((branchPivotMatrix C piv hadj.symm).reindex iso iso)ᵀ =
      pivotSkeleton C.eval piv hadj := by
  intro iso; ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    branchPivotMatrix, Matrix.of_apply, pivotSkeleton_apply, C.eval_eq_sum_subtreeEval hT hadj,
    restrictSide_spliceSide_left, restrictSide_spliceSide_right]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hγ : iso.symm γ = adjEdgeCast rank hadj γ := Fin.ext rfl
  have ht : iso.symm t = Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) t := Fin.ext rfl
  rw [hγ, ht]

/-- For an exact `TreeTensor` `C`, `ttnPivotRHS C.eval piv q p` equals the multilinear contraction
of the true core `C.core q p` by the incoming branch pivot matrices `branchPivotMatrix C piv`. -/
theorem ttnPivotRHS_eval {V R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} [CommSemiring R] (C : TreeTensor T ext phys rank R)
    (piv : EdgePivots T hT ext phys rank) (q : V) (p : NodePhys ext phys q) :
    ttnPivotRHS C.eval piv q p =
      Matrix.multilinearContract (edgeGaugeMatrixByDir (branchPivotMatrix C piv) q)
        (C.core q p) := by
  ext α
  rw [ttnPivotRHS_apply, C.eval_eq_sum_node_prod_subtreeEval_neighbor hT q,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcore : C.nodeCoreEval q (glueNodeExtIdx hT ext phys piv q p α) β = C.core q p β := by
    rw [TreeTensor.nodeCoreEval_apply, restrictNodePhys_glueNodeExtIdx]
  rw [hcore, mul_comm]
  congr 1
  rw [← (incidenceEquivNeighbor q).symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let e := (incidenceEquivNeighbor q).symm v
  have hv_eq : otherVertex q e = v := (incidenceEquivNeighbor q).apply_symm_apply v
  have hres : restrictSide (T := T) (Vext := ext) v.1 q
      (glueNodeExtIdx hT ext phys piv q p α) =
      piv.pivots v.2.symm
        (Fin.cast (congrArg rank ((Subtype.ext (incidenceEquivNeighbor_symm_apply_val q v).symm :
          (⟨s(q, v.1), v.2⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩).trans (Subtype.ext Sym2.eq_swap)))
          (α e)) :=
    funext fun w ↦ glueNodeExtIdx_of_mem_edgeSide hT ext phys piv q p α v w
  rw [hres, edgeGaugeMatrixByDir_apply]
  have hgen : ∀ (w : T.neighborSet q) (hw : w = v) (x : Fin (rank ⟨s(v.1, q), v.2.symm⟩))
      (hx : x.1 = (α e).1) (y : Fin (rank ⟨s(v.1, q), v.2.symm⟩)) (hy : y.1 = (β e).1)
      (h1 : (⟨s(w.1, q), w.2.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩),
      C.subtreeEval v.1 q v.2.symm y (piv.pivots v.2.symm x) =
        ((branchPivotMatrix C piv w.2.symm).reindex
          (finCongr (congrArg rank h1)) (finCongr (congrArg rank h1))) (α e) (β e) := by
    rintro w rfl x hx y hy h1
    dsimp only [branchPivotMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    congr 1
    · exact Fin.ext hy
    · exact congrArg (piv.pivots w.2.symm) (Fin.ext hx)
  exact hgen (otherVertex q e) hv_eq _ (Fin.val_cast _ _) _ (Fin.val_cast _ _)
    (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))

/-- Predicate asserting that `F` solves the Stage-1 node linear system `A_q F_q = B_q` at vertex
`q` for incoming edge factors `A`. -/
def IsStageOneNodeSolution {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (F : TreeTensor T ext phys rank ℝ) (q : V) : Prop :=
  ∀ p : NodePhys ext phys q,
    Matrix.multilinearContract (edgeGaugeMatrixByDir A q) (F.core q p) = ttnPivotRHS P piv q p

/-- Definitional expansion of `IsStageOneNodeSolution`. -/
theorem isStageOneNodeSolution_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (F : TreeTensor T ext phys rank ℝ) (q : V) :
    IsStageOneNodeSolution P piv A F q ↔
      ∀ p : NodePhys ext phys q,
        Matrix.multilinearContract (edgeGaugeMatrixByDir A q) (F.core q p) =
          ttnPivotRHS P piv q p := Iff.rfl

/-- Stage-1 TTN interpolant assembled from incoming edge factors `A_{v → q}` by applying
`(A_{v → q})⁻¹` to `ttnPivotRHS P piv q p` at every vertex `q`. -/
noncomputable def stageOneTTNOfEdgeFactors {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ) :
    TreeTensor T ext phys rank ℝ :=
  TreeTensor.ofCore fun q p ↦
    Matrix.multilinearContract (edgeGaugeMatrixByDir (fun h ↦ (A h)⁻¹) q) (ttnPivotRHS P piv q p)

/-- Definitional expansion of `stageOneTTNOfEdgeFactors`. -/
theorem stageOneTTNOfEdgeFactors_def {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ) :
    stageOneTTNOfEdgeFactors P piv A = TreeTensor.ofCore fun q p ↦
      Matrix.multilinearContract (edgeGaugeMatrixByDir (fun h ↦ (A h)⁻¹) q)
        (ttnPivotRHS P piv q p) := by rfl

/-- Core slice evaluation of `stageOneTTNOfEdgeFactors`. -/
@[simp] theorem core_stageOneTTNOfEdgeFactors {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (q : V) (p : NodePhys ext phys q) :
    (stageOneTTNOfEdgeFactors P piv A).core q p =
      Matrix.multilinearContract (edgeGaugeMatrixByDir (fun h ↦ (A h)⁻¹) q)
        (ttnPivotRHS P piv q p) := by
  ext β; rw [stageOneTTNOfEdgeFactors_def, TreeTensor.core_ofCore]

/-- Canonical Stage-1 TTN interpolant using `canonicalEdgeFactor hT r₀ P piv`. -/
noncomputable def stageOneTTN {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank) :
    TreeTensor T ext phys rank ℝ :=
  stageOneTTNOfEdgeFactors P piv (canonicalEdgeFactor hT r₀ P piv)

/-- Definitional expansion of `stageOneTTN`. -/
theorem stageOneTTN_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank) :
    stageOneTTN hT r₀ P piv = stageOneTTNOfEdgeFactors P piv (canonicalEdgeFactor hT r₀ P piv) := by
  rfl

/-- Whenever every edge factor `A h` is invertible, `stageOneTTNOfEdgeFactors` solves the Stage-1
node linear system at every vertex `q`. -/
theorem stageOneTTNOfEdgeFactors_solves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    {A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    (hA : ∀ {u v : V} (h : T.Adj u v), IsUnit (A h).det) (q : V) :
    IsStageOneNodeSolution P piv A (stageOneTTNOfEdgeFactors P piv A) q := by
  intro p
  rw [core_stageOneTTNOfEdgeFactors, Matrix.multilinearContract_multilinearContract]
  have h1 : (fun e : T.incidenceSet q ↦
      edgeGaugeMatrixByDir A q e * edgeGaugeMatrixByDir (fun h ↦ (A h)⁻¹) q e) = fun _ ↦ 1 := by
    funext e; rw [edgeGaugeMatrixByDir_apply, edgeGaugeMatrixByDir_apply, ← reindex_mul_self,
      Matrix.mul_nonsing_inv _ (hA _)]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [h1, Matrix.multilinearContract_one]

/-- Uniqueness of the Stage-1 node solution whenever every incoming edge factor is invertible. -/
theorem stageOneTTNOfEdgeFactors_unique {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree} {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    {A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    (hA : ∀ {u v : V} (h : T.Adj u v), IsUnit (A h).det)
    {F : TreeTensor T ext phys rank ℝ} (hF : ∀ q, IsStageOneNodeSolution P piv A F q) :
    F = stageOneTTNOfEdgeFactors P piv A := by
  refine TreeTensor.core_ext fun q p β ↦ ?_
  rw [core_stageOneTTNOfEdgeFactors, ← hF q p, Matrix.multilinearContract_multilinearContract]
  have h1 : (fun e : T.incidenceSet q ↦
      edgeGaugeMatrixByDir (fun h ↦ (A h)⁻¹) q e * edgeGaugeMatrixByDir A q e) = fun _ ↦ 1 := by
    funext e; rw [edgeGaugeMatrixByDir_apply, edgeGaugeMatrixByDir_apply, ← reindex_mul_self,
      Matrix.nonsing_inv_mul _ (hA _)]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [h1, Matrix.multilinearContract_one]

/-- Whenever every edge pivot skeleton `pivotSkeleton P piv h` is nonsingular (`IsUnit det`),
`stageOneTTN` solves the Stage-1 node linear system at every vertex `q`. -/
theorem stageOneTTN_solves {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (P : ((w : ext) → Fin (phys w)) → ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (hdet : ∀ {u v : V} (h : T.Adj u v), IsUnit (pivotSkeleton P piv h).det) (q : V) :
    IsStageOneNodeSolution P piv (canonicalEdgeFactor hT r₀ P piv) (stageOneTTN hT r₀ P piv) q :=
  stageOneTTNOfEdgeFactors_solves P piv
    (fun h ↦ isUnit_det_canonicalEdgeFactor hT r₀ P piv h (hdet h)) q

/-- **Exact Stage-One Interpolation Recovery Theorem (general edge factors)**: if `P = C.eval`,
every pivot skeleton `pivotSkeleton P piv h` is nonsingular, and `A` satisfies
`A_{u → v} * A_{v → u}ᵀ = pivotSkeleton P piv h`, then `stageOneTTNOfEdgeFactors` is an
invertible directed edge gauge of `C` and recovers `(stageOneTTNOfEdgeFactors P piv A).eval = P`. -/
theorem eval_stageOneTTNOfEdgeFactors_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {ext : Finset V}
    {phys : ext → ℕ} {rank : T.edgeSet → ℕ} (C : TreeTensor T ext phys rank ℝ)
    (piv : EdgePivots T hT ext phys rank)
    {A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    (hA : ∀ {u v : V} (h : T.Adj u v),
      let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
        (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩))
      A h * ((A h.symm).reindex iso iso)ᵀ = pivotSkeleton C.eval piv h)
    (hdet : ∀ {u v : V} (h : T.Adj u v), IsUnit (pivotSkeleton C.eval piv h).det) :
    (∀ {u v : V} (h : T.Adj u v), IsUnit (A h).det) ∧
      (∀ q, IsStageOneNodeSolution C.eval piv A (stageOneTTNOfEdgeFactors C.eval piv A) q) ∧
      (stageOneTTNOfEdgeFactors C.eval piv A).eval = C.eval := by
  have hA_unit : ∀ {u v : V} (h : T.Adj u v), IsUnit (A h).det := fun h ↦ by
    have hmul := congrArg Matrix.det (hA h)
    rw [Matrix.det_mul] at hmul
    have hne : (A h).det * ((A h.symm).reindex _ _)ᵀ.det ≠ 0 :=
      hmul.symm ▸ isUnit_iff_ne_zero.mp (hdet h)
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).1
  have hΦ_unit : ∀ {u v : V} (h : T.Adj u v), IsUnit (branchPivotMatrix C piv h).det := fun h ↦ by
    have hmul := congrArg Matrix.det (branchPivotMatrix_mul_transpose C piv h)
    rw [Matrix.det_mul] at hmul
    have hne : (branchPivotMatrix C piv h).det *
        ((branchPivotMatrix C piv h.symm).reindex _ _)ᵀ.det ≠ 0 :=
      hmul.symm ▸ isUnit_iff_ne_zero.mp (hdet h)
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).1
  let G : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ :=
    fun h ↦ (A h)⁻¹ * branchPivotMatrix C piv h
  have hgauge : stageOneTTNOfEdgeFactors C.eval piv A = C.gaugeByDir G := by
    refine TreeTensor.core_ext fun q p β ↦ ?_
    rw [core_stageOneTTNOfEdgeFactors, ttnPivotRHS_eval,
      Matrix.multilinearContract_multilinearContract, TreeTensor.gaugeByDir_core]
    refine congrFun (congrArg (fun M ↦ Matrix.multilinearContract M (C.core q p)) ?_) β
    funext e
    rw [edgeGaugeMatrixByDir_apply, edgeGaugeMatrixByDir_apply, edgeGaugeMatrixByDir_apply]
    exact (reindex_mul_self _ _ _).symm
  refine ⟨hA_unit, stageOneTTNOfEdgeFactors_solves C.eval piv hA_unit, ?_⟩
  rw [hgauge]
  refine C.eval_gaugeByDir_eq hT G fun {u v} h ↦ ?_
  let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
    (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩))
  let Φ₁ := branchPivotMatrix C piv h
  let Φ₂ := (branchPivotMatrix C piv h.symm).reindex iso iso
  let A₁ := A h
  let A₂ := (A h.symm).reindex iso iso
  have hPhi1T : IsUnit Φ₁ᵀ.det := by rw [Matrix.det_transpose]; exact hΦ_unit h
  have hPhi2 : IsUnit Φ₂.det := by
    dsimp only [Φ₂]; rw [Matrix.det_reindex_self]; exact hΦ_unit h.symm
  have h1 : A₁ * A₂ᵀ = Φ₁ * Φ₂ᵀ := (hA h).trans (branchPivotMatrix_mul_transpose C piv h).symm
  have h2 : A₂ * A₁ᵀ = Φ₂ * Φ₁ᵀ := by
    have ht := congrArg Matrix.transpose h1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  have hstep : Φ₁ᵀ * (A₁ᵀ⁻¹ * A₂⁻¹) * Φ₂ = 1 := by
    calc Φ₁ᵀ * (A₁ᵀ⁻¹ * A₂⁻¹) * Φ₂
      _ = Φ₁ᵀ * (A₂ * A₁ᵀ)⁻¹ * Φ₂ := by rw [Matrix.mul_inv_rev]
      _ = Φ₁ᵀ * (Φ₂ * Φ₁ᵀ)⁻¹ * Φ₂ := by rw [h2]
      _ = (Φ₁ᵀ * Φ₁ᵀ⁻¹) * (Φ₂⁻¹ * Φ₂) := by
          rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Φ₁ᵀ]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv Φ₁ᵀ hPhi1T, Matrix.nonsing_inv_mul Φ₂ hPhi2, Matrix.mul_one]
  have hA2_inv : ((A h.symm)⁻¹).reindex iso iso = A₂⁻¹ := by
    have hA2_unit : IsUnit A₂.det := by
      dsimp only [A₂]; rw [Matrix.det_reindex_self]; exact hA_unit h.symm
    have hmul1 : A₂ * ((A h.symm)⁻¹).reindex iso iso = 1 := by
      dsimp only [A₂]; rw [← reindex_mul_self, Matrix.mul_nonsing_inv _ (hA_unit h.symm)]
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    calc ((A h.symm)⁻¹).reindex iso iso
      _ = 1 * ((A h.symm)⁻¹).reindex iso iso := (Matrix.one_mul _).symm
      _ = (A₂⁻¹ * A₂) * ((A h.symm)⁻¹).reindex iso iso := by rw [Matrix.nonsing_inv_mul _ hA2_unit]
      _ = A₂⁻¹ * (A₂ * ((A h.symm)⁻¹).reindex iso iso) := Matrix.mul_assoc _ _ _
      _ = A₂⁻¹ := by rw [hmul1, Matrix.mul_one]
  dsimp only [G]
  rw [reindex_mul_self, hA2_inv]
  change (A₁⁻¹ * Φ₁)ᵀ * (A₂⁻¹ * Φ₂) = 1
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc,
    ← Matrix.mul_assoc A₁ᵀ⁻¹, ← Matrix.mul_assoc Φ₁ᵀ, hstep]

/-- **Exact Stage-One Interpolation Recovery Theorem (canonical SVD)**: if `P = C.eval` and
every pivot skeleton `pivotSkeleton P piv h` is nonsingular (`IsUnit det`), then `stageOneTTN`
uniquely solves the Stage-1 node linear system at every vertex and recovers
`(stageOneTTN hT r₀ P piv).eval = P`. -/
theorem eval_stageOneTTN_eq {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r₀ : V) {ext : Finset V} {phys : ext → ℕ}
    {rank : T.edgeSet → ℕ} (C : TreeTensor T ext phys rank ℝ)
    (piv : EdgePivots T hT ext phys rank)
    (hdet : ∀ {u v : V} (h : T.Adj u v), IsUnit (pivotSkeleton C.eval piv h).det) :
    (∀ {u v : V} (h : T.Adj u v), IsUnit (canonicalEdgeFactor hT r₀ C.eval piv h).det) ∧
      (∀ q, IsStageOneNodeSolution C.eval piv (canonicalEdgeFactor hT r₀ C.eval piv)
        (stageOneTTN hT r₀ C.eval piv) q) ∧
      (stageOneTTN hT r₀ C.eval piv).eval = C.eval :=
  eval_stageOneTTNOfEdgeFactors_eq hT C piv
    (canonicalEdgeFactor_mul_transpose hT r₀ C.eval piv) hdet

end StageOneSystemAndRecovery

/-! ### 2. Complete Binary HT Specialization, Bridges, and Exact Recovery -/

section CompleteBinaryStageOne

private lemma edgeGaugeMatrixByDir_eq_of_other {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {rank : T.edgeSet → ℕ} {R : Type*}
    (A : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    {q v : V} (e : T.incidenceSet q) (hv : (otherVertex q e).1 = v) (hadj : T.Adj q v)
    (a b : Fin (rank ⟨e.1, e.2.1⟩)) (heq : (⟨s(v, q), hadj.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩) :
    edgeGaugeMatrixByDir A q e a b =
      A hadj.symm (Fin.cast (congrArg rank heq.symm) a)
        (Fin.cast (congrArg rank heq.symm) b) := by
  rw [edgeGaugeMatrixByDir_apply]
  have hgen : ∀ (w : T.neighborSet q) (hw : w.1 = v)
      (h1 : (⟨s(w.1, q), w.2.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩),
      ((A w.2.symm).reindex (finCongr (congrArg rank h1)) (finCongr (congrArg rank h1))) a b =
        A hadj.symm (Fin.cast (congrArg rank heq.symm) a)
          (Fin.cast (congrArg rank heq.symm) b) := by
    rintro ⟨w', hw'⟩ rfl h1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  exact hgen (otherVertex q e) hv
    (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))

/-- Convert a leaf-indexed multi-index `i' : (w : binaryLeaves L) → Fin n` into a dyadic
multi-index `Fin (2 ^ L) → Fin n` along `(binaryLeafEquiv L).symm`. -/
def toDyadicIdx {L n : ℕ} (i' : (w : binaryLeaves L) → Fin n) (j : Fin (2 ^ L)) : Fin n :=
  i' ((binaryLeafEquiv L).symm j)

/-- Definitional expansion of `toDyadicIdx`. -/
theorem toDyadicIdx_def {L n : ℕ} (i' : (w : binaryLeaves L) → Fin n) (j : Fin (2 ^ L)) :
    toDyadicIdx i' j = i' ((binaryLeafEquiv L).symm j) := by rfl

/-- Converting `C.evalTensor` to a leaf-indexed tensor recovers `C.eval`. -/
theorem evalTensor_comp_binaryLeafEquiv {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} {R : Type*} [CommSemiring R]
    (C : CompleteBinaryHT L n rank R) :
    (fun i' : (w : binaryLeaves L) → Fin n ↦ C.evalTensor (toDyadicIdx i')) = C.eval := by
  ext i'
  rw [CompleteBinaryHT.evalTensor_apply]
  congr 1; funext w
  simp [toDyadicIdx_def]

/-- Middle-node pivot right-hand side `B_q(α, β, γ)` on `CompleteBinaryHT` at `q`
(`0 < q.1.1` and `q.1.1 < L`), evaluating `P` at child pivots `α, β` and parent pivot `γ`. -/
noncomputable def middlePivotRHS {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) : ℝ :=
  ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv q
    ((nodePhysEquivOfNotMem (n := fun _ ↦ n) (notMem_binaryLeaves_iff.mpr hL)).symm PUnit.unit)
    (CompleteBinaryHT.middleBond q h0 hL α β γ)

/-- Definitional expansion of `middlePivotRHS`. -/
theorem middlePivotRHS_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) :
    middlePivotRHS P piv q h0 hL α β γ =
      ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv q
        ((nodePhysEquivOfNotMem (n := fun _ ↦ n) (notMem_binaryLeaves_iff.mpr hL)).symm PUnit.unit)
        (CompleteBinaryHT.middleBond q h0 hL α β γ) := by rfl

/-- Leaf-node pivot right-hand side `B_q(s, γ)` on `CompleteBinaryHT` at `q ∈ binaryLeaves L`
(`1 ≤ L`), evaluating `P` at physical index `s` at `q` and parent pivot `γ`. -/
noncomputable def leafPivotRHS {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) (s : Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) : ℝ :=
  ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv q ((nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s)
    (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (by
      have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
        (otherVertex q e).1).mpr (otherVertex q e).2
      rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
      rw [parentEdge_val, Sym2.eq_swap, ← hw, ← incidentEdge_val,
        incidentEdge_otherVertex])).symm) γ)

/-- Definitional expansion of `leafPivotRHS`. -/
theorem leafPivotRHS_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) (s : Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) :
    leafPivotRHS P piv q hL hq s γ =
      ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv q
        ((nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s)
        (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (by
          have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
            (otherVertex q e).1).mpr (otherVertex q e).2
          rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
          rw [parentEdge_val, Sym2.eq_swap, ← hw, ← incidentEdge_val,
            incidentEdge_otherVertex])).symm) γ) := by rfl

/-- Root-node pivot right-hand side `B_r(α, β)` on `CompleteBinaryHT` (`1 ≤ L`), evaluating `P`
at left-child pivot `α` and right-child pivot `β`. -/
noncomputable def rootPivotRHS {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) : ℝ :=
  ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv (binaryRoot L)
    ((nodePhysEquivOfNotMem (n := fun _ ↦ n)
      (by rw [notMem_binaryLeaves_iff]; simp; omega)).symm PUnit.unit)
    (CompleteBinaryHT.rootBond hL α β)

/-- Definitional expansion of `rootPivotRHS`. -/
theorem rootPivotRHS_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) :
    rootPivotRHS P piv hL α β =
      ttnPivotRHS (fun i' ↦ P (toDyadicIdx i')) piv (binaryRoot L)
        ((nodePhysEquivOfNotMem (n := fun _ ↦ n)
          (by rw [notMem_binaryLeaves_iff]; simp; omega)).symm PUnit.unit)
        (CompleteBinaryHT.rootBond hL α β) := by rfl

/-- Stage-1 middle-node linear system `(A_a ⊗ A_b ⊗ A_f) F_q = B_q` on `CompleteBinaryHT`. -/
def IsStageOneMiddleSolution {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (F : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    Prop :=
  let ca : Fin (rank (leftChildEdge q hL)) ≃
      Fin (rank ⟨s(binaryLeftChild q hL, q), (adj_binaryLeftChild q hL).symm⟩) :=
    finCongr (congrArg rank (Subtype.ext ((leftChildEdge_val q hL).trans Sym2.eq_swap)))
  let cb : Fin (rank (rightChildEdge q hL)) ≃
      Fin (rank ⟨s(binaryRightChild q hL, q), (adj_binaryRightChild q hL).symm⟩) :=
    finCongr (congrArg rank (Subtype.ext ((rightChildEdge_val q hL).trans Sym2.eq_swap)))
  ∀ (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))),
    ∑ α' : Fin (rank (leftChildEdge q hL)), ∑ β' : Fin (rank (rightChildEdge q hL)),
      ∑ γ' : Fin (rank (parentEdge q h0)),
        A (adj_binaryLeftChild q hL).symm (ca α) (ca α') *
          A (adj_binaryRightChild q hL).symm (cb β) (cb β') *
          A (adj_binaryParent q h0) γ γ' * F.middleCore q h0 hL α' β' γ' =
      middlePivotRHS P piv q h0 hL α β γ

/-- Stage-1 leaf-node linear system `A_f F_q = B_q` on `CompleteBinaryHT`. -/
def IsStageOneLeafSolution {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (F : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L) : Prop :=
  let h0 : 0 < q.1.1 := by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  ∀ (s : Fin n) (γ : Fin (rank (parentEdge q h0))),
    ∑ γ' : Fin (rank (parentEdge q h0)),
      A (adj_binaryParent q h0) γ γ' * F.leafCore q hL hq s γ' =
    leafPivotRHS P piv q hL hq s γ

/-- Stage-1 root-node linear system `(A_a ⊗ A_b) F_r = B_r` on `CompleteBinaryHT`. -/
def IsStageOneRootSolution {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ)
    (F : CompleteBinaryHT L n rank ℝ) (hL : 1 ≤ L) : Prop :=
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  let ca : Fin (rank (leftChildEdge (binaryRoot L) hL')) ≃
      Fin (rank ⟨s(binaryLeftChild (binaryRoot L) hL', binaryRoot L),
        (adj_binaryLeftChild (binaryRoot L) hL').symm⟩) :=
    finCongr (congrArg rank (Subtype.ext
      ((leftChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap)))
  let cb : Fin (rank (rightChildEdge (binaryRoot L) hL')) ≃
      Fin (rank ⟨s(binaryRightChild (binaryRoot L) hL', binaryRoot L),
        (adj_binaryRightChild (binaryRoot L) hL').symm⟩) :=
    finCongr (congrArg rank (Subtype.ext
      ((rightChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap)))
  ∀ (α : Fin (rank (leftChildEdge (binaryRoot L) hL')))
    (β : Fin (rank (rightChildEdge (binaryRoot L) hL'))),
    ∑ α' : Fin (rank (leftChildEdge (binaryRoot L) hL')),
      ∑ β' : Fin (rank (rightChildEdge (binaryRoot L) hL')),
        A (adj_binaryLeftChild (binaryRoot L) hL').symm (ca α) (ca α') *
          A (adj_binaryRightChild (binaryRoot L) hL').symm (cb β) (cb β') *
          F.rootCore hL α' β' =
      rootPivotRHS P piv hL α β

/-- Bridge from general `IsStageOneNodeSolution` at a middle node `q` (`0 < q.1.1`, `q.1.1 < L`)
to the 3-way `CompleteBinaryHT` linear system `IsStageOneMiddleSolution`. -/
theorem isStageOneMiddleSolution_of_isStageOneNodeSolution {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} {P : (Fin (2 ^ L) → Fin n) → ℝ}
    {piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank}
    {A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    {F : CompleteBinaryHT L n rank ℝ} {q : BinaryTreeNode L} (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (hsol : IsStageOneNodeSolution (fun i' ↦ P (toDyadicIdx i')) piv A F q) :
    IsStageOneMiddleSolution P piv A F q h0 hL := by
  intro α β γ
  have hnot : q ∉ binaryLeaves L := notMem_binaryLeaves_iff.mpr hL
  let p := (nodePhysEquivOfNotMem (n := fun _ ↦ n) hnot).symm PUnit.unit
  have heq := congr_fun (hsol p) (CompleteBinaryHT.middleBond q h0 hL α β γ)
  rw [Matrix.multilinearContract_apply,
    ← (CompleteBinaryHT.middleBondEquiv q h0 hL).sum_comp] at heq
  simp_rw [Fintype.sum_prod_type] at heq
  rw [middlePivotRHS_def, ← heq]
  refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦
    Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [← (CompleteBinaryHT.middleIncEquiv q h0 hL).prod_comp, Fin.prod_univ_three,
    CompleteBinaryHT.middleIncEquiv_zero, CompleteBinaryHT.middleIncEquiv_one,
    CompleteBinaryHT.middleIncEquiv_two, CompleteBinaryHT.middleBondEquiv_apply]
  let ca : Fin (rank (leftChildEdge q hL)) ≃
      Fin (rank ⟨s(binaryLeftChild q hL, q), (adj_binaryLeftChild q hL).symm⟩) :=
    finCongr (congrArg rank (Subtype.ext ((leftChildEdge_val q hL).trans Sym2.eq_swap)))
  let cb : Fin (rank (rightChildEdge q hL)) ≃
      Fin (rank ⟨s(binaryRightChild q hL, q), (adj_binaryRightChild q hL).symm⟩) :=
    finCongr (congrArg rank (Subtype.ext ((rightChildEdge_val q hL).trans Sym2.eq_swap)))
  have h0_eq : edgeGaugeMatrixByDir A q (CompleteBinaryHT.leftIncEdge q hL)
      (CompleteBinaryHT.middleBond q h0 hL α β γ (CompleteBinaryHT.leftIncEdge q hL))
      (CompleteBinaryHT.middleBond q h0 hL α' β' γ' (CompleteBinaryHT.leftIncEdge q hL)) =
      A (adj_binaryLeftChild q hL).symm (ca α) (ca α') := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.leftIncEdge q hL)
      (CompleteBinaryHT.otherVertex_leftIncEdge q hL) (adj_binaryLeftChild q hL)]
    · rw [CompleteBinaryHT.middleBond_of_left h0 hL α β γ
          (CompleteBinaryHT.otherVertex_leftIncEdge q hL),
        CompleteBinaryHT.middleBond_of_left h0 hL α' β' γ'
          (CompleteBinaryHT.otherVertex_leftIncEdge q hL)]
      congr 1
    · exact Subtype.ext ((leftChildEdge_val q hL).trans Sym2.eq_swap).symm
  have h1_eq : edgeGaugeMatrixByDir A q (CompleteBinaryHT.rightIncEdge q hL)
      (CompleteBinaryHT.middleBond q h0 hL α β γ (CompleteBinaryHT.rightIncEdge q hL))
      (CompleteBinaryHT.middleBond q h0 hL α' β' γ' (CompleteBinaryHT.rightIncEdge q hL)) =
      A (adj_binaryRightChild q hL).symm (cb β) (cb β') := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.rightIncEdge q hL)
      (CompleteBinaryHT.otherVertex_rightIncEdge q hL) (adj_binaryRightChild q hL)]
    · rw [CompleteBinaryHT.middleBond_of_right h0 hL α β γ
          (CompleteBinaryHT.otherVertex_rightIncEdge q hL),
        CompleteBinaryHT.middleBond_of_right h0 hL α' β' γ'
          (CompleteBinaryHT.otherVertex_rightIncEdge q hL)]
      congr 1
    · exact Subtype.ext ((rightChildEdge_val q hL).trans Sym2.eq_swap).symm
  have h2_eq : edgeGaugeMatrixByDir A q (CompleteBinaryHT.parentIncEdge q h0)
      (CompleteBinaryHT.middleBond q h0 hL α β γ (CompleteBinaryHT.parentIncEdge q h0))
      (CompleteBinaryHT.middleBond q h0 hL α' β' γ' (CompleteBinaryHT.parentIncEdge q h0)) =
      A (adj_binaryParent q h0) γ γ' := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.parentIncEdge q h0)
      (CompleteBinaryHT.otherVertex_parentIncEdge q h0) (adj_binaryParent q h0).symm]
    · rw [CompleteBinaryHT.middleBond_of_parent h0 hL α β γ
          (CompleteBinaryHT.otherVertex_parentIncEdge q h0),
        CompleteBinaryHT.middleBond_of_parent h0 hL α' β' γ'
          (CompleteBinaryHT.otherVertex_parentIncEdge q h0)]
      congr 1
    · exact Subtype.ext (parentEdge_val q h0).symm
  rw [h0_eq, h1_eq, h2_eq, CompleteBinaryHT.middleCore_def, TreeTensor.intSlice_apply]

/-- Bridge from general `IsStageOneNodeSolution` at a leaf `q ∈ binaryLeaves L` (`1 ≤ L`) to
the 2-way `CompleteBinaryHT` linear system `IsStageOneLeafSolution`. -/
theorem isStageOneLeafSolution_of_isStageOneNodeSolution {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} {P : (Fin (2 ^ L) → Fin n) → ℝ}
    {piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank}
    {A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    {F : CompleteBinaryHT L n rank ℝ} {q : BinaryTreeNode L} (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L)
    (hsol : IsStageOneNodeSolution (fun i' ↦ P (toDyadicIdx i')) piv A F q) :
    IsStageOneLeafSolution P piv A F q hL hq := by
  intro s γ
  have h0 : 0 < q.1.1 := by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  let p := (nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s
  have heq := congr_fun (hsol p) (CompleteBinaryHT.leafBondEquiv q hL hq γ)
  rw [Matrix.multilinearContract_apply,
    ← (CompleteBinaryHT.leafBondEquiv q hL hq).sum_comp] at heq
  rw [leafPivotRHS_def]
  have hγ'_eq : ∀ θ : Fin (rank (parentEdge q h0)),
      CompleteBinaryHT.leafBondEquiv q hL hq θ = fun e ↦
        Fin.cast (congrArg rank (Subtype.ext (by
          have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
            (otherVertex q e).1).mpr (otherVertex q e).2
          rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
          rw [parentEdge_val, Sym2.eq_swap, ← hw, ← incidentEdge_val,
            incidentEdge_otherVertex])).symm) θ :=
    fun θ ↦ funext fun e ↦ CompleteBinaryHT.leafBondEquiv_apply q hL hq θ e
  rw [← hγ'_eq γ, ← heq]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  have huniv : ∀ e : (completeBinaryTree L).incidenceSet q,
      e = CompleteBinaryHT.parentIncEdge q h0 := fun e ↦ by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (otherVertex q e).1).mpr (otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    exact Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
      (by rw [incidentEdge_val, hw, Sym2.eq_swap]; exact (parentEdge_val q h0).symm))
  rw [Finset.prod_eq_single (CompleteBinaryHT.parentIncEdge q h0)
    (fun e _ he ↦ absurd (huniv e) he) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  have hf_eq : edgeGaugeMatrixByDir A q (CompleteBinaryHT.parentIncEdge q h0)
      (CompleteBinaryHT.leafBondEquiv q hL hq γ (CompleteBinaryHT.parentIncEdge q h0))
      (CompleteBinaryHT.leafBondEquiv q hL hq γ' (CompleteBinaryHT.parentIncEdge q h0)) =
      A (adj_binaryParent q h0) γ γ' := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.parentIncEdge q h0)
      (CompleteBinaryHT.otherVertex_parentIncEdge q h0) (adj_binaryParent q h0).symm]
    · rw [CompleteBinaryHT.leafBondEquiv_apply, CompleteBinaryHT.leafBondEquiv_apply]
      congr 1
    · exact Subtype.ext (parentEdge_val q h0).symm
  rw [hf_eq, CompleteBinaryHT.leafCore_def, TreeTensor.extSlice_apply, hγ'_eq γ']

/-- Bridge from general `IsStageOneNodeSolution` at `binaryRoot L` (`1 ≤ L`) to the 2-way
`CompleteBinaryHT` linear system `IsStageOneRootSolution`. -/
theorem isStageOneRootSolution_of_isStageOneNodeSolution {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} {P : (Fin (2 ^ L) → Fin n) → ℝ}
    {piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank}
    {A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ}
    {F : CompleteBinaryHT L n rank ℝ} (hL : 1 ≤ L)
    (hsol : IsStageOneNodeSolution (fun i' ↦ P (toDyadicIdx i')) piv A F (binaryRoot L)) :
    IsStageOneRootSolution P piv A F hL := by
  intro α β
  have hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  have hnot : binaryRoot L ∉ binaryLeaves L := by rw [notMem_binaryLeaves_iff]; simp; omega
  let p := (nodePhysEquivOfNotMem (n := fun _ ↦ n) hnot).symm PUnit.unit
  have heq := congr_fun (hsol p) (CompleteBinaryHT.rootBond hL α β)
  rw [Matrix.multilinearContract_apply, ← (CompleteBinaryHT.rootBondEquiv hL).sum_comp] at heq
  simp_rw [Fintype.sum_prod_type] at heq
  rw [rootPivotRHS_def, ← heq]
  refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  rw [← (CompleteBinaryHT.rootIncEquiv hL).prod_comp, Fin.prod_univ_two,
    CompleteBinaryHT.rootIncEquiv_zero, CompleteBinaryHT.rootIncEquiv_one,
    CompleteBinaryHT.rootBondEquiv_apply]
  let ca : Fin (rank (leftChildEdge (binaryRoot L) hL')) ≃
      Fin (rank ⟨s(binaryLeftChild (binaryRoot L) hL', binaryRoot L),
        (adj_binaryLeftChild (binaryRoot L) hL').symm⟩) :=
    finCongr (congrArg rank (Subtype.ext
      ((leftChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap)))
  let cb : Fin (rank (rightChildEdge (binaryRoot L) hL')) ≃
      Fin (rank ⟨s(binaryRightChild (binaryRoot L) hL', binaryRoot L),
        (adj_binaryRightChild (binaryRoot L) hL').symm⟩) :=
    finCongr (congrArg rank (Subtype.ext
      ((rightChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap)))
  have h0_eq :
      edgeGaugeMatrixByDir A (binaryRoot L) (CompleteBinaryHT.leftIncEdge (binaryRoot L) hL')
      (CompleteBinaryHT.rootBond hL α β (CompleteBinaryHT.leftIncEdge (binaryRoot L) hL'))
      (CompleteBinaryHT.rootBond hL α' β' (CompleteBinaryHT.leftIncEdge (binaryRoot L) hL')) =
      A (adj_binaryLeftChild (binaryRoot L) hL').symm (ca α) (ca α') := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.leftIncEdge (binaryRoot L) hL')
      (CompleteBinaryHT.otherVertex_leftIncEdge (binaryRoot L) hL')
      (adj_binaryLeftChild (binaryRoot L) hL')]
    · rw [CompleteBinaryHT.rootBond_of_left hL α β
          (CompleteBinaryHT.otherVertex_leftIncEdge (binaryRoot L) hL'),
        CompleteBinaryHT.rootBond_of_left hL α' β'
          (CompleteBinaryHT.otherVertex_leftIncEdge (binaryRoot L) hL')]
      congr 1
    · exact Subtype.ext ((leftChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap).symm
  have h1_eq : edgeGaugeMatrixByDir A (binaryRoot L)
      (CompleteBinaryHT.rightIncEdge (binaryRoot L) hL')
      (CompleteBinaryHT.rootBond hL α β (CompleteBinaryHT.rightIncEdge (binaryRoot L) hL'))
      (CompleteBinaryHT.rootBond hL α' β' (CompleteBinaryHT.rightIncEdge (binaryRoot L) hL')) =
      A (adj_binaryRightChild (binaryRoot L) hL').symm (cb β) (cb β') := by
    rw [edgeGaugeMatrixByDir_eq_of_other A (CompleteBinaryHT.rightIncEdge (binaryRoot L) hL')
      (CompleteBinaryHT.otherVertex_rightIncEdge (binaryRoot L) hL')
      (adj_binaryRightChild (binaryRoot L) hL')]
    · rw [CompleteBinaryHT.rootBond_of_right hL α β
          (CompleteBinaryHT.otherVertex_rightIncEdge (binaryRoot L) hL'),
        CompleteBinaryHT.rootBond_of_right hL α' β'
          (CompleteBinaryHT.otherVertex_rightIncEdge (binaryRoot L) hL')]
      congr 1
    · exact Subtype.ext ((rightChildEdge_val (binaryRoot L) hL').trans Sym2.eq_swap).symm
  rw [h0_eq, h1_eq, CompleteBinaryHT.rootCore_def, TreeTensor.intSlice_apply]

/-- Stage-1 `CompleteBinaryHT` interpolant given a family of square `FullSVD`s `svd` on the
pivot skeletons of `P`. -/
noncomputable def stageOneBinaryHTOfSVD {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)) :
    CompleteBinaryHT L n rank ℝ :=
  stageOneTTNOfEdgeFactors (fun i' ↦ P (toDyadicIdx i')) piv
    (svdEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd)

/-- Definitional expansion of `stageOneBinaryHTOfSVD`. -/
theorem stageOneBinaryHTOfSVD_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)) :
    stageOneBinaryHTOfSVD P piv svd =
      stageOneTTNOfEdgeFactors (fun i' ↦ P (toDyadicIdx i')) piv
        (svdEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd) := by rfl

/-- Canonical Stage-1 `CompleteBinaryHT` interpolant using `Matrix.canonicalFullSVD`. -/
noncomputable def stageOneBinaryHT {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank) :
    CompleteBinaryHT L n rank ℝ :=
  stageOneTTN (isTree_completeBinaryTree L) (binaryRoot L) (fun i' ↦ P (toDyadicIdx i')) piv

/-- Definitional expansion of `stageOneBinaryHT`. -/
theorem stageOneBinaryHT_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank) :
    stageOneBinaryHT P piv =
      stageOneTTN (isTree_completeBinaryTree L) (binaryRoot L)
        (fun i' ↦ P (toDyadicIdx i')) piv := by rfl

/-- When `svdEdgeFactor` is nonsingular on every edge, `stageOneBinaryHTOfSVD` solves all middle,
leaf, and root `CompleteBinaryHT` Stage-1 linear systems (`IsStageOneMiddleSolution`,
`IsStageOneLeafSolution`, `IsStageOneRootSolution`). -/
theorem stageOneBinaryHTOfSVD_solves {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    (hA : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      IsUnit (svdEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd h).det) :
    let A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ :=
      svdEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd
    let F := stageOneBinaryHTOfSVD P piv svd
    (∀ q h0 hL, IsStageOneMiddleSolution P piv A F q h0 hL) ∧
      (∀ q hL hq, IsStageOneLeafSolution P piv A F q hL hq) ∧
      (∀ hL, IsStageOneRootSolution P piv A F hL) := by
  intro A F
  have hsol : ∀ q, IsStageOneNodeSolution (fun i' ↦ P (toDyadicIdx i')) piv A F q := by
    intro q; dsimp only [A, F]; rw [stageOneBinaryHTOfSVD_def]
    exact stageOneTTNOfEdgeFactors_solves (fun i' ↦ P (toDyadicIdx i')) piv hA q
  exact ⟨fun q h0 hL ↦ isStageOneMiddleSolution_of_isStageOneNodeSolution h0 hL (hsol q),
    fun q hL hq ↦ isStageOneLeafSolution_of_isStageOneNodeSolution hL hq (hsol q),
    fun hL ↦ isStageOneRootSolution_of_isStageOneNodeSolution hL (hsol (binaryRoot L))⟩

/-- **Exact Stage-One Recovery Theorem on `CompleteBinaryHT` (general `FullSVD` family)**: if
`P = C.evalTensor`, `svd` gives full SVDs on child-to-parent edges, and every pivot skeleton is
nonsingular, then `stageOneBinaryHTOfSVD` solves all middle/leaf/root Stage-1 linear systems and
recovers `C.evalTensor` identically. -/
theorem evalTensor_stageOneBinaryHTOfSVD_eq {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (C : CompleteBinaryHT L n rank ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    (hsvd : ∀ {q v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj q v),
      isTreeParent (isTree_completeBinaryTree L) (binaryRoot L) v q →
        (svd h).IsFullSVD (pivotSkeleton C.eval piv h))
    (hdet : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      IsUnit (pivotSkeleton C.eval piv h).det) :
    let A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ :=
      svdEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd
    let F := stageOneBinaryHTOfSVD C.evalTensor piv svd
    (∀ q h0 hL, IsStageOneMiddleSolution C.evalTensor piv A F q h0 hL) ∧
      (∀ q hL hq, IsStageOneLeafSolution C.evalTensor piv A F q hL hq) ∧
      (∀ hL, IsStageOneRootSolution C.evalTensor piv A F hL) ∧
      F.evalTensor = C.evalTensor := by
  intro A F
  have h1 := eval_stageOneTTNOfEdgeFactors_eq (isTree_completeBinaryTree L) C piv
    (svdEdgeFactor_mul_transpose (isTree_completeBinaryTree L) (binaryRoot L) C.eval piv hsvd) hdet
  have hsol : ∀ q, IsStageOneNodeSolution (fun i' ↦ C.evalTensor (toDyadicIdx i')) piv A F q := by
    intro q; dsimp only [A, F]
    rw [stageOneBinaryHTOfSVD_def, evalTensor_comp_binaryLeafEquiv C]
    exact h1.2.1 q
  refine ⟨fun q h0 hL ↦ isStageOneMiddleSolution_of_isStageOneNodeSolution h0 hL (hsol q),
    fun q hL hq ↦ isStageOneLeafSolution_of_isStageOneNodeSolution hL hq (hsol q),
    fun hL ↦ isStageOneRootSolution_of_isStageOneNodeSolution hL (hsol (binaryRoot L)), ?_⟩
  ext i
  have h2 := h1.2.2
  rw [show F = stageOneTTNOfEdgeFactors C.eval piv A by
    dsimp only [A, F]; rw [stageOneBinaryHTOfSVD_def, evalTensor_comp_binaryLeafEquiv]]
  rw [CompleteBinaryHT.evalTensor_apply]
  exact congr_fun h2 (fun w ↦ i (binaryLeafEquiv L w))

/-- When every edge pivot skeleton of `P` is nonsingular (`IsUnit det`), `stageOneBinaryHT P piv`
solves all middle, leaf, and root `CompleteBinaryHT` Stage-1 linear systems. -/
theorem stageOneBinaryHT_solves {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (hdet : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      IsUnit (pivotSkeleton (fun i' ↦ P (toDyadicIdx i')) piv h).det) :
    let A : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) ℝ :=
      canonicalEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L)
        (fun i' ↦ P (toDyadicIdx i')) piv
    let F := stageOneBinaryHT P piv
    (∀ q h0 hL, IsStageOneMiddleSolution P piv A F q h0 hL) ∧
      (∀ q hL hq, IsStageOneLeafSolution P piv A F q hL hq) ∧
      (∀ hL, IsStageOneRootSolution P piv A F hL) := by
  intro A F
  have hsol : ∀ q, IsStageOneNodeSolution (fun i' ↦ P (toDyadicIdx i')) piv A F q := by
    intro q; dsimp only [A, F]; rw [stageOneBinaryHT_def, stageOneTTN_def]
    exact stageOneTTN_solves (isTree_completeBinaryTree L) (binaryRoot L)
      (fun i' ↦ P (toDyadicIdx i')) piv hdet q
  exact ⟨fun q h0 hL ↦ isStageOneMiddleSolution_of_isStageOneNodeSolution h0 hL (hsol q),
    fun q hL hq ↦ isStageOneLeafSolution_of_isStageOneNodeSolution hL hq (hsol q),
    fun hL ↦ isStageOneRootSolution_of_isStageOneNodeSolution hL (hsol (binaryRoot L))⟩

/-- **Exact Stage-One Recovery Theorem on `CompleteBinaryHT`**: if `P = C.evalTensor` and every
edge pivot skeleton of `P` is nonsingular (`IsUnit det`), then `(stageOneBinaryHT P piv).evalTensor
= P` identically. -/
theorem evalTensor_stageOneBinaryHT_eq {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (C : CompleteBinaryHT L n rank ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (hdet : ∀ {u v : BinaryTreeNode L} (h : (completeBinaryTree L).Adj u v),
      IsUnit (pivotSkeleton C.eval piv h).det) :
    (stageOneBinaryHT C.evalTensor piv).evalTensor = C.evalTensor := by
  ext i
  have h1 := eval_stageOneTTN_eq (isTree_completeBinaryTree L) (binaryRoot L) C piv hdet
  have h2 := h1.2.2
  rw [stageOneBinaryHT_def, stageOneTTN_def, evalTensor_comp_binaryLeafEquiv]
  rw [CompleteBinaryHT.evalTensor_apply]
  exact congr_fun h2 (fun w ↦ i (binaryLeafEquiv L w))

end CompleteBinaryStageOne

end Papers.arxiv_2606_23949
