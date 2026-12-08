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

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Messages
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Recovery

/-!
# Tree Tensor Network Edge Gauges, Frobenius Norm Preservation, and Weighted Procrustes

Directed invertible and symmetric orthogonal edge-gauge transformations for finite tree tensor
networks (`TreeTensorNetwork.TreeTensor`), bridge to neighbor-indexed `TreeTensor.gaugeTransform`,
single-edge and all-edge contraction invariance, subtree branch covariance
(`TreeTensor.subtreeEval`), local core Frobenius-norm preservation, Cholesky-weighted orthogonal
Procrustes expansion and SVD optimality, rotated-frame multilinear conjugation preserving symmetry
and positive semidefiniteness, and concrete `quartetWitness` / `Fin 2` witnesses.

## Main declarations

- **Edge-gauge transformations (`TreeTensorNetwork`)**: `TreeTensorNetwork.edgeGaugeMatrixAlongAdj`,
  `TreeTensorNetwork.edgeGaugeMatrixByDir`, `TreeTensorNetwork.edgeGaugeMatrixByDir_apply`,
  `TreeTensorNetwork.TreeTensor.edgeGaugeApply`, `TreeTensorNetwork.TreeTensor.edgeGaugeApply_one`,
  `TreeTensorNetwork.TreeTensor.edgeGaugeApply_edgeGaugeApply`,
  `TreeTensorNetwork.TreeTensor.gaugeAlongAdj`, `TreeTensorNetwork.TreeTensor.gaugeByDir`,
  `TreeTensorNetwork.TreeTensor.gaugeByDir_eq_gaugeTransform`,
  `TreeTensorNetwork.TreeTensor.orthogonalGauge`,
  `TreeTensorNetwork.TreeTensor.orthogonalGauge_eq_gaugeByDir`.
- **Gauge invariance, norm preservation & branch covariance (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.TreeTensor.subtreeEval_gaugeAlongAdj_right`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_gaugeAlongAdj_left`,
  `TreeTensorNetwork.TreeTensor.eval_gaugeAlongAdj_eq`,
  `TreeTensorNetwork.TreeTensor.eval_gaugeByDir_eq`,
  `TreeTensorNetwork.TreeTensor.eval_orthogonalGauge_eq`,
  `TreeTensorNetwork.instDecidableEqNodeAxis`,
  `TreeTensorNetwork.TreeTensor.frobeniusNorm_coreTensor_orthogonalGauge`,
  `TreeTensorNetwork.TreeTensor.orthogonalGauge_inv`,
  `TreeTensorNetwork.TreeTensor.orthogonalGauge_transpose_inv`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_gaugeByDir`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_orthogonalGauge`.
- **Weighted Procrustes, SVD optimality & Cholesky absorption (`Matrix`, `TreeTensorNetwork`)**:
  `Matrix.weightedProcrustesObjective`, `Matrix.weightedProcrustesObjective_eq`,
  `Matrix.weightedProcrustesObjective_reindex`, `Matrix.weightedProcrustesObjective_one_eq`,
  `Matrix.weightedProcrustesObjective_one_eq_frobenius_sq`,
  `Matrix.isLeast_procrustes_orthogonal`, `Matrix.procrustes_svd_minimizer`,
  `Matrix.frobeniusInner_modeEndo_eq_trace_matricize`,
  `Matrix.inactiveModeMap`, `Matrix.frobeniusInner_multilinearContract_eq_weightedProcrustes`,
  `Matrix.exists_isUpperTriangular_cholesky_family`,
  `Matrix.exists_cholesky_weightedProcrustesObjective`,
  `TreeTensorNetwork.TreeTensor.exists_cholesky_weightedProcrustes_coreTensor`.
- **Rotated-frame conjugation (`Matrix`)**:
  `Matrix.rotatedModeMatrix`, `Matrix.isSymm_rotatedModeMatrix`,
  `Matrix.posSemidef_rotatedModeMatrix`, `Matrix.multilinearContract_conjugated`,
  `Matrix.multilinearContract_conjugated_posSemidef`.
- **Concrete non-vacuity witnesses (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.quartetGivensGauge`, `TreeTensorNetwork.eval_quartetWitness_givens`,
  `TreeTensorNetwork.frobeniusNorm_coreTensor_quartetWitness_givens`,
  `TreeTensorNetwork.core_quartetWitness_givens_ne`, `TreeTensorNetwork.procrustesWitnessX`,
  `TreeTensorNetwork.procrustesWitnessZ`, `TreeTensorNetwork.isLeast_procrustes_witness_fin_two`,
  `TreeTensorNetwork.procrustes_witness_givens_lt_one`.
-/

@[expose] public section

namespace TreeTensorNetwork

open scoped Matrix

/-! ### 1. Directed Invertible and Orthogonal Edge-Gauge Transformations -/

section ReindexHelpers

private lemma edge_swap {V : Type*} {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    (⟨s(u, v), h⟩ : T.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap

private lemma reindex_finCongr_eq_of_eq {E : Type*} {r : E → ℕ} {R : Type*}
    (Q : (e : E) → Matrix (Fin (r e)) (Fin (r e)) R) {e₁ e₂ : E} (he : e₁ = e₂) :
    (Q e₁).reindex (finCongr (congrArg r he)) (finCongr (congrArg r he)) = Q e₂ := by
  subst he; simp

private lemma transpose_reindex_mul_eq_one {a b : ℕ} (h : a = b) {R : Type*} [CommSemiring R]
    {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R}
    (hAB : Aᵀ * B.reindex (finCongr h.symm) (finCongr h.symm) = 1) :
    (A.reindex (finCongr h) (finCongr h))ᵀ * B = 1 := by subst h; simpa using hAB

end ReindexHelpers

section EdgeGaugeMatrixHelpers
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {rank : T.edgeSet → ℕ} {R : Type*}

/-- Incident bond matrix family modifying only `u` (by `C₁`) and `v` (by `C₂`) along
`hadj : T.Adj u v`, leaving all other vertices and incident edges as `1`. -/
def edgeGaugeMatrixAlongAdj [Semiring R] {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    (q : V) (e : T.incidenceSet q) : Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R :=
  if he : e.1 = s(u, v) then
    let iso := finCongr (congrArg rank (Subtype.ext he.symm))
    if q = u then C₁.reindex iso iso else if q = v then C₂.reindex iso iso else 1
  else 1

/-- Definitional expansion of `TreeTensorNetwork.edgeGaugeMatrixAlongAdj`. -/
theorem edgeGaugeMatrixAlongAdj_def [Semiring R] {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    (q : V) (e : T.incidenceSet q) :
    edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ q e =
      if he : e.1 = s(u, v) then
        let iso := finCongr (congrArg rank (Subtype.ext he.symm))
        if q = u then C₁.reindex iso iso else if q = v then C₂.reindex iso iso else 1
      else 1 := rfl

/-- On any edge other than `s(u, v)`, `edgeGaugeMatrixAlongAdj` equals `1`. -/
@[simp, grind =] theorem edgeGaugeMatrixAlongAdj_of_ne_edge [Semiring R] {u v : V}
    (hadj : T.Adj u v) (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    {q : V} {e : T.incidenceSet q} (he : e.1 ≠ s(u, v)) :
    edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ q e = 1 := by
  simp [edgeGaugeMatrixAlongAdj_def, he]

/-- At any vertex `q ∉ {u, v}`, `edgeGaugeMatrixAlongAdj` equals `1` on every incident edge. -/
@[simp, grind =] theorem edgeGaugeMatrixAlongAdj_of_ne_vertex [Semiring R] {u v : V}
    (hadj : T.Adj u v) (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    {q : V} (hqu : q ≠ u) (hqv : q ≠ v) (e : T.incidenceSet q) :
    edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ q e = 1 := by
  rw [edgeGaugeMatrixAlongAdj_def]; split_ifs <;> simp_all

/-- At endpoint `u` on edge `s(u, v)`, `edgeGaugeMatrixAlongAdj` equals `C₁` up to `finCongr`. -/
theorem edgeGaugeMatrixAlongAdj_fst [Semiring R] {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    {e : T.incidenceSet u} (he : e.1 = s(u, v)) :
    edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ u e =
      C₁.reindex (finCongr (congrArg rank (Subtype.ext he.symm)))
        (finCongr (congrArg rank (Subtype.ext he.symm))) := by
  simp [edgeGaugeMatrixAlongAdj_def, he]

/-- At endpoint `v` on edge `s(u, v)`, `edgeGaugeMatrixAlongAdj` equals `C₂` up to `finCongr`. -/
theorem edgeGaugeMatrixAlongAdj_snd [Semiring R] {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    {e : T.incidenceSet v} (he : e.1 = s(u, v)) :
    edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ v e =
      C₂.reindex (finCongr (congrArg rank (Subtype.ext he.symm)))
        (finCongr (congrArg rank (Subtype.ext he.symm))) := by
  simp [edgeGaugeMatrixAlongAdj_def, he, hadj.ne.symm]

/-- Incident bond matrix family induced by directed edge matrices `C` (`v → q`), applying
`C (otherVertex q e).2.symm` along each `e : T.incidenceSet q`. -/
def edgeGaugeMatrixByDir
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (q : V) (e : T.incidenceSet q) :
    Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R :=
  let v := otherVertex q e
  have he : (⟨s(v.1, q), v.2.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩ :=
    Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e))
  (C v.2.symm).reindex (finCongr (congrArg rank he)) (finCongr (congrArg rank he))

/-- Definitional expansion of `TreeTensorNetwork.edgeGaugeMatrixByDir`. -/
theorem edgeGaugeMatrixByDir_def
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (q : V) (e : T.incidenceSet q) :
    edgeGaugeMatrixByDir (rank := rank) C q e =
      (C (otherVertex q e).2.symm).reindex
        (finCongr (congrArg rank
          (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))))
        (finCongr (congrArg rank
          (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e))))) := rfl

/-- Matrix-level simplification of `TreeTensorNetwork.edgeGaugeMatrixByDir`. -/
@[simp, grind =] theorem edgeGaugeMatrixByDir_apply
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (q : V) (e : T.incidenceSet q) :
    edgeGaugeMatrixByDir (rank := rank) C q e =
      (C (otherVertex q e).2.symm).reindex
        (finCongr (congrArg rank
          (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))))
        (finCongr (congrArg rank
          (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e))))) := rfl

private lemma edgeGaugeMatrixByDir_eq_of_other {q v : V} {e : T.incidenceSet q}
    (C : ∀ {a b : V} (h : T.Adj a b), Matrix (Fin (rank ⟨s(a, b), h⟩)) (Fin (rank ⟨s(a, b), h⟩)) R)
    (hv : (otherVertex q e).1 = v) (hadj : T.Adj q v)
    (heq : (⟨s(v, q), hadj.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩) :
    edgeGaugeMatrixByDir (rank := rank) C q e =
      (C hadj.symm).reindex (finCongr (congrArg rank heq)) (finCongr (congrArg rank heq)) := by
  rw [edgeGaugeMatrixByDir_def]
  have hgen : ∀ (x : T.neighborSet q) (hx : x.1 = v)
      (h1 : (⟨s(x.1, q), x.2.symm⟩ : T.edgeSet) = ⟨e.1, e.2.1⟩),
      (C x.2.symm).reindex (finCongr (congrArg rank h1)) (finCongr (congrArg rank h1)) =
        (C hadj.symm).reindex (finCongr (congrArg rank heq)) (finCongr (congrArg rank heq)) := by
    intro ⟨w, hw⟩ hxv h1; dsimp at hxv; subst hxv; rfl
  exact hgen (otherVertex q e) hv (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))

end EdgeGaugeMatrixHelpers

section EdgeGaugeDefs
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
  {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*} [CommSemiring R]

/-- Apply a vertex-and-incidence family of bond matrices `C` to every node core of `N` via
`Matrix.multilinearContract`. -/
def TreeTensor.edgeGaugeApply (N : TreeTensor T ext n rank R)
    (C : ∀ (q : V) (e : T.incidenceSet q),
      Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R) :
    TreeTensor T ext n rank R :=
  TreeTensor.ofCore fun q p ↦ Matrix.multilinearContract (C q) (N.core q p)

/-- Definitional expansion of `TreeTensorNetwork.TreeTensor.edgeGaugeApply`. -/
theorem TreeTensor.edgeGaugeApply_def (N : TreeTensor T ext n rank R)
    (C : ∀ (q : V) (e : T.incidenceSet q),
      Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R) :
    N.edgeGaugeApply C =
      TreeTensor.ofCore fun q p ↦ Matrix.multilinearContract (C q) (N.core q p) := rfl

/-- Core-level simplification of `TreeTensorNetwork.TreeTensor.edgeGaugeApply`. -/
@[simp, grind =] theorem TreeTensor.edgeGaugeApply_core (N : TreeTensor T ext n rank R)
    (C : ∀ (q : V) (e : T.incidenceSet q),
      Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R) (q : V)
    (p : NodePhys ext n q) :
    (N.edgeGaugeApply C).core q p = Matrix.multilinearContract (C q) (N.core q p) :=
  funext fun β ↦ TreeTensor.core_ofCore _ q p β

/-- Applying identity gauge matrices at all vertices and incident edges leaves `N` unchanged. -/
@[simp] theorem TreeTensor.edgeGaugeApply_one (N : TreeTensor T ext n rank R) :
    N.edgeGaugeApply (fun _ _ ↦ 1) = N :=
  TreeTensor.core_ext fun q p β ↦ by
    rw [TreeTensor.edgeGaugeApply_core, Matrix.multilinearContract_one]

/-- Sequential composition of `TreeTensor.edgeGaugeApply` multiplies the incident bond matrices at
each vertex and edge. -/
theorem TreeTensor.edgeGaugeApply_edgeGaugeApply (N : TreeTensor T ext n rank R)
    (C D : ∀ (q : V) (e : T.incidenceSet q),
      Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R) :
    (N.edgeGaugeApply C).edgeGaugeApply D = N.edgeGaugeApply (fun q e ↦ D q e * C q e) :=
  TreeTensor.core_ext fun q p β ↦ by
    rw [TreeTensor.edgeGaugeApply_core, TreeTensor.edgeGaugeApply_core,
      TreeTensor.edgeGaugeApply_core, Matrix.multilinearContract_multilinearContract]

/-- Directed single-edge gauge transformation applying `C₁` at `u` and `C₂` at `v` along
`hadj : T.Adj u v`. -/
def TreeTensor.gaugeAlongAdj (N : TreeTensor T ext n rank R) {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R) :
    TreeTensor T ext n rank R := N.edgeGaugeApply (edgeGaugeMatrixAlongAdj hadj C₁ C₂)

/-- Definitional expansion of `TreeTensorNetwork.TreeTensor.gaugeAlongAdj`. -/
theorem TreeTensor.gaugeAlongAdj_def (N : TreeTensor T ext n rank R) {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R) :
    N.gaugeAlongAdj hadj C₁ C₂ = N.edgeGaugeApply (edgeGaugeMatrixAlongAdj hadj C₁ C₂) := rfl

/-- Core-level simplification of `TreeTensorNetwork.TreeTensor.gaugeAlongAdj`. -/
@[simp, grind =] theorem TreeTensor.gaugeAlongAdj_core (N : TreeTensor T ext n rank R) {u v : V}
    (hadj : T.Adj u v) (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    (q : V) (p : NodePhys ext n q) :
    (N.gaugeAlongAdj hadj C₁ C₂).core q p =
      Matrix.multilinearContract (edgeGaugeMatrixAlongAdj hadj C₁ C₂ q) (N.core q p) :=
  N.edgeGaugeApply_core _ q p

/-- `TreeTensor.gaugeAlongAdj` leaves cores at every vertex `q ∉ {u, v}` unchanged. -/
theorem TreeTensor.gaugeAlongAdj_core_ne (N : TreeTensor T ext n rank R) {u v : V}
    (hadj : T.Adj u v) (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    {q : V} (hqu : q ≠ u) (hqv : q ≠ v) (p : NodePhys ext n q) :
    (N.gaugeAlongAdj hadj C₁ C₂).core q p = N.core q p := by
  have h1 : edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ q = fun _ ↦ 1 :=
    funext fun e ↦ edgeGaugeMatrixAlongAdj_of_ne_vertex hadj C₁ C₂ hqu hqv e
  rw [TreeTensor.gaugeAlongAdj_core, h1, Matrix.multilinearContract_one]

/-- Symmetry of `TreeTensor.gaugeAlongAdj` under swapping `(u, C₁)` and `(v, C₂)`. -/
theorem TreeTensor.gaugeAlongAdj_symm (N : TreeTensor T ext n rank R) {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R) :
    let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
      (⟨s(u, v), hadj⟩ : T.edgeSet) = ⟨s(v, u), hadj.symm⟩))
    N.gaugeAlongAdj hadj C₁ C₂ =
      N.gaugeAlongAdj hadj.symm (C₂.reindex iso iso) (C₁.reindex iso iso) := by
  intro iso; apply TreeTensor.core_ext; intro q p β
  rw [TreeTensor.gaugeAlongAdj_core, TreeTensor.gaugeAlongAdj_core]; congr 1; funext e
  by_cases he : e.1 = s(u, v)
  · have he' : e.1 = s(v, u) := he.trans Sym2.eq_swap
    by_cases hqu : q = u
    · subst hqu; rw [edgeGaugeMatrixAlongAdj_fst hadj C₁ C₂ he,
        edgeGaugeMatrixAlongAdj_snd hadj.symm _ _ he']; ext a b; rfl
    · by_cases hqv : q = v
      · subst hqv; rw [edgeGaugeMatrixAlongAdj_snd hadj C₁ C₂ he,
          edgeGaugeMatrixAlongAdj_fst hadj.symm _ _ he']; ext a b; rfl
      · rw [edgeGaugeMatrixAlongAdj_of_ne_vertex hadj C₁ C₂ hqu hqv,
          edgeGaugeMatrixAlongAdj_of_ne_vertex hadj.symm _ _ hqv hqu]
  · rw [edgeGaugeMatrixAlongAdj_of_ne_edge hadj C₁ C₂ he,
      edgeGaugeMatrixAlongAdj_of_ne_edge hadj.symm _ _ fun h ↦ he (h.trans Sym2.eq_swap)]

/-- All-edge directed gauge transformation `N.gaugeByDir C`, applying `C (otherVertex q e).2.symm`
at every vertex `q` and incident edge `e`. -/
def TreeTensor.gaugeByDir (N : TreeTensor T ext n rank R)
    (C : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R) :
    TreeTensor T ext n rank R := N.edgeGaugeApply (edgeGaugeMatrixByDir C)

/-- Definitional expansion of `TreeTensorNetwork.TreeTensor.gaugeByDir`. -/
theorem TreeTensor.gaugeByDir_def (N : TreeTensor T ext n rank R)
    (C : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R) :
    N.gaugeByDir C = N.edgeGaugeApply (edgeGaugeMatrixByDir C) := rfl

/-- Core-level simplification of `TreeTensorNetwork.TreeTensor.gaugeByDir`. -/
@[simp, grind =] theorem TreeTensor.gaugeByDir_core (N : TreeTensor T ext n rank R)
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (q : V) (p : NodePhys ext n q) :
    (N.gaugeByDir C).core q p =
      Matrix.multilinearContract (edgeGaugeMatrixByDir C q) (N.core q p) :=
  N.edgeGaugeApply_core _ q p

private def neighborBondEquivIncidence (q : V) :
    ((v : T.neighborSet q) → Fin (rank ⟨s(q, v.1), v.2⟩)) ≃
      ((e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) where
  toFun δ e := Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e)))
    (δ (otherVertex q e))
  invFun θ v := θ ((incidenceEquivNeighbor q).symm v)
  left_inv δ := funext fun v ↦ Fin.ext
    (congrArg (fun x ↦ (δ x).1) ((incidenceEquivNeighbor q).apply_symm_apply v))
  right_inv θ := funext fun e ↦ Fin.ext
    (congrArg (fun x ↦ (θ x).1) ((incidenceEquivNeighbor q).symm_apply_apply e))

private lemma multilinearContract_edgeGaugeMatrixByDir_eq (q : V)
    (C : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (f : ((v : T.neighborSet q) → Fin (rank ⟨s(q, v.1), v.2⟩)) → R)
    (α : (v : T.neighborSet q) → Fin (rank ⟨s(q, v.1), v.2⟩)) :
    Matrix.multilinearContract (edgeGaugeMatrixByDir C q)
        (fun θ ↦ f (fun v ↦ θ ((incidenceEquivNeighbor q).symm v)))
        (neighborBondEquivIncidence q α) =
      Matrix.multilinearContract
        (fun v : T.neighborSet q ↦ (C v.2.symm).reindex
          (finCongr (congrArg rank (edge_swap v.2.symm)))
          (finCongr (congrArg rank (edge_swap v.2.symm)))) f α := by
  rw [Matrix.multilinearContract_apply, Matrix.multilinearContract_apply,
    ← (neighborBondEquivIncidence (rank := rank) q).sum_comp]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hf : (fun v ↦ neighborBondEquivIncidence q δ ((incidenceEquivNeighbor q).symm v)) = δ :=
    (neighborBondEquivIncidence (rank := rank) q).left_inv δ
  rw [hf]; congr 1
  rw [← (incidenceEquivNeighbor q).symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let e := (incidenceEquivNeighbor q).symm v
  have hov : otherVertex q e = v := (incidenceEquivNeighbor q).apply_symm_apply v
  have hα : neighborBondEquivIncidence q α e = α v :=
    congr_fun ((neighborBondEquivIncidence (rank := rank) q).left_inv α) v
  have hδ : neighborBondEquivIncidence q δ e = δ v :=
    congr_fun ((neighborBondEquivIncidence (rank := rank) q).left_inv δ) v
  change edgeGaugeMatrixByDir C q e (neighborBondEquivIncidence q α e)
      (neighborBondEquivIncidence q δ e) = _
  rw [edgeGaugeMatrixByDir_eq_of_other C (congrArg Subtype.val hov) v.2 (edge_swap v.2.symm),
    hα, hδ]; rfl

/-- Bridge identifying incidence-indexed `TreeTensor.gaugeByDir` with neighbor-indexed
`TreeTensor.gaugeTransform`. -/
theorem TreeTensor.gaugeByDir_eq_gaugeTransform (N : TreeTensor T ext n rank R)
    (C : ∀ {u v : V} (h : T.Adj u v),
      Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R) :
    N.gaugeByDir C =
      N.gaugeTransform (fun u v h ↦
        (C h.symm).reindex
          (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
            (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩)))
          (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
            (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩)))) := by
  apply TreeTensor.core_ext; intro q p β
  rw [TreeTensor.gaugeByDir_core]
  by_cases hq : q ∈ ext
  · have hc : N.core q p =
        fun θ ↦ N.extCore ⟨q, hq⟩ (nodePhysEquivOfMem hq p)
          (fun v ↦ θ ((incidenceEquivNeighbor q).symm v)) :=
      funext fun θ ↦ dite_eq_left hq
    have hβ : β = neighborBondEquivIncidence q (fun v ↦ β ((incidenceEquivNeighbor q).symm v)) :=
      ((neighborBondEquivIncidence (rank := rank) q).right_inv β).symm
    rw [TreeTensor.core_def, dite_eq_left hq, TreeTensor.gaugeTransform_extCore]
    conv_lhs => rw [hc, hβ]
    exact multilinearContract_edgeGaugeMatrixByDir_eq q C _ _
  · have hc : N.core q p =
        fun θ ↦ N.intCore ⟨q, hq⟩ (fun v ↦ θ ((incidenceEquivNeighbor q).symm v)) :=
      funext fun θ ↦ dite_eq_right hq
    have hβ : β = neighborBondEquivIncidence q (fun v ↦ β ((incidenceEquivNeighbor q).symm v)) :=
      ((neighborBondEquivIncidence (rank := rank) q).right_inv β).symm
    rw [TreeTensor.core_def, dite_eq_right hq, TreeTensor.gaugeTransform_intCore]
    conv_lhs => rw [hc, hβ]
    exact multilinearContract_edgeGaugeMatrixByDir_eq q C _ _

/-- Symmetric orthogonal edge gauge transformation `N.orthogonalGauge Q`, contracting every
incident edge `e` at both endpoints with `Q e`. -/
def TreeTensor.orthogonalGauge (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R) :
    TreeTensor T ext n rank R := N.edgeGaugeApply (fun _ e ↦ Q ⟨e.1, e.2.1⟩)

/-- Definitional expansion of `TreeTensorNetwork.TreeTensor.orthogonalGauge`. -/
theorem TreeTensor.orthogonalGauge_def (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R) :
    N.orthogonalGauge Q = N.edgeGaugeApply (fun _ e ↦ Q ⟨e.1, e.2.1⟩) := rfl

/-- Core-level simplification of `TreeTensorNetwork.TreeTensor.orthogonalGauge`. -/
@[simp, grind =] theorem TreeTensor.orthogonalGauge_core (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (q : V) (p : NodePhys ext n q) :
    (N.orthogonalGauge Q).core q p =
      Matrix.multilinearContract (fun e : T.incidenceSet q ↦ Q ⟨e.1, e.2.1⟩) (N.core q p) :=
  N.edgeGaugeApply_core _ q p

/-- Every `TreeTensor.orthogonalGauge` coincides with `TreeTensor.gaugeByDir` along
`h ↦ Q ⟨s(u, v), h⟩`. -/
theorem TreeTensor.orthogonalGauge_eq_gaugeByDir (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R) :
    N.orthogonalGauge Q = N.gaugeByDir (fun {u v} h ↦ Q ⟨s(u, v), h⟩) :=
  TreeTensor.core_ext fun q p β ↦ by
    rw [TreeTensor.orthogonalGauge_core, TreeTensor.gaugeByDir_core]; congr 1; funext e
    rw [edgeGaugeMatrixByDir_def]
    exact (reindex_finCongr_eq_of_eq Q
      (Subtype.ext (Sym2.eq_swap.trans (incidentEdge_otherVertex q e)))).symm

end EdgeGaugeDefs

/-! ### 2. Single-Edge, All-Edge, and Subtree Gauge Invariance -/

section GlueHelpers
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {rank : T.edgeSet → ℕ}

private lemma glueIncidenceBond_update_swap {u v : V} (hadj : T.Adj u v)
    (γ γ' : Fin (rank ⟨s(u, v), hadj⟩))
    (δ : (w : {w : V // w ∈ T.neighborSet v \ {u}}) →
      Fin (rank ⟨s(w.1, v), ((T.mem_neighborSet v w.1).mp w.2.1).symm⟩)) :
    let e_v : T.incidenceSet v := ⟨s(u, v), hadj, Sym2.mem_mk_right u v⟩
    Function.update (glueIncidenceBond hadj.symm (adjEdgeCast rank hadj γ) δ) e_v γ' =
      glueIncidenceBond hadj.symm (adjEdgeCast rank hadj γ') δ := by
  intro e_v; funext e; by_cases he : e = e_v
  · subst he; apply Fin.ext; rw [Function.update_self]
    exact (glueIncidenceBond_bridge hadj.symm (adjEdgeCast rank hadj γ') δ Sym2.eq_swap).symm
  · rw [Function.update_of_ne he]
    have hwq : (otherVertex v e).1 ≠ u := fun h ↦ he (Subtype.ext
      ((incidentEdge_otherVertex v e).symm.trans (by rw [incidentEdge_val, h]; exact Sym2.eq_swap)))
    exact Fin.ext ((glueIncidenceBond_child_val hadj.symm _ δ hwq).trans
      (glueIncidenceBond_child_val hadj.symm _ δ hwq).symm)

private lemma sum_mul_sum_eq_of_transpose_mul {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {C₁ C₂ : Matrix ι ι R} (hC : C₁ᵀ * C₂ = 1) (f g : ι → R) :
    (∑ γ : ι, (∑ θ₁ : ι, C₁ γ θ₁ * f θ₁) * (∑ θ₂ : ι, C₂ γ θ₂ * g θ₂)) = ∑ θ : ι, f θ * g θ := by
  have hexp :
      (∑ γ : ι, (∑ θ₁ : ι, C₁ γ θ₁ * f θ₁) * (∑ θ₂ : ι, C₂ γ θ₂ * g θ₂)) =
      ∑ θ₁ : ι, ∑ θ₂ : ι, (∑ γ : ι, C₁ γ θ₁ * C₂ γ θ₂) * (f θ₁ * g θ₂) := by
    calc _ = ∑ γ : ι, ∑ θ₁ : ι, ∑ θ₂ : ι, (C₁ γ θ₁ * f θ₁) * (C₂ γ θ₂ * g θ₂) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ₁ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ θ₁ : ι, ∑ θ₂ : ι, ∑ γ : ι, (C₁ γ θ₁ * C₂ γ θ₂) * (f θ₁ * g θ₂) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
          exact Finset.sum_congr rfl fun γ _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦
            (Finset.sum_mul _ _ _).symm
  rw [hexp]; refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
  have hmat : ∀ θ₂, (∑ γ : ι, C₁ γ θ₁ * C₂ γ θ₂) = (1 : Matrix ι ι R) θ₁ θ₂ := fun θ₂ ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hC θ₁) θ₂
  simp_rw [hmat, Matrix.one_apply]
  rw [Finset.sum_eq_single θ₁ (fun θ₂ _ hne ↦ by simp [hne.symm])
    (fun h ↦ (h (Finset.mem_univ θ₁)).elim)]
  simp

private lemma sum_branch_contraction_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ} {R : Type*} [CommSemiring R]
    (A B : (u : ι) → Matrix (Fin (r u)) (Fin (r u)) R) (hAB : ∀ u, (A u)ᵀ * B u = 1)
    (f g : ((u : ι) → Fin (r u)) → R) :
    (∑ δ : (u : ι) → Fin (r u),
      (∑ δ' : (u : ι) → Fin (r u), (∏ u, A u (δ u) (δ' u)) * f δ') *
        (∑ θ : (u : ι) → Fin (r u), (∏ u, B u (δ u) (θ u)) * g θ)) =
      ∑ δ' : (u : ι) → Fin (r u), f δ' * g δ' := by
  have hexp :
      (∑ δ : (u : ι) → Fin (r u),
        (∑ δ' : (u : ι) → Fin (r u), (∏ u, A u (δ u) (δ' u)) * f δ') *
          (∑ θ : (u : ι) → Fin (r u), (∏ u, B u (δ u) (θ u)) * g θ)) =
      ∑ δ' : (u : ι) → Fin (r u), ∑ θ : (u : ι) → Fin (r u),
        (∑ δ : (u : ι) → Fin (r u), ∏ u, A u (δ u) (δ' u) * B u (δ u) (θ u)) * (f δ' * g θ) := by
    calc _ = ∑ δ : (u : ι) → Fin (r u), ∑ δ' : (u : ι) → Fin (r u), ∑ θ : (u : ι) → Fin (r u),
          ((∏ u, A u (δ u) (δ' u)) * f δ') * ((∏ u, B u (δ u) (θ u)) * g θ) := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun δ' _ ↦ Finset.mul_sum _ _ _
      _ = ∑ δ' : (u : ι) → Fin (r u), ∑ θ : (u : ι) → Fin (r u), ∑ δ : (u : ι) → Fin (r u),
          (∏ u, A u (δ u) (δ' u) * B u (δ u) (θ u)) * (f δ' * g θ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
          refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
          refine Finset.sum_congr rfl fun δ' _ ↦ Finset.sum_congr rfl fun θ _ ↦
            (Finset.sum_mul _ _ _).symm
  rw [hexp]; refine Finset.sum_congr rfl fun δ' _ ↦ ?_
  have horth : ∀ θ : (u : ι) → Fin (r u),
      (∑ δ : (u : ι) → Fin (r u), ∏ u, A u (δ u) (δ' u) * B u (δ u) (θ u)) =
        if δ' = θ then 1 else 0 := fun θ ↦ by
    have hps := (Fintype.prod_sum fun (u : ι) (δu : Fin (r u)) ↦
      A u δu (δ' u) * B u δu (θ u)).symm
    rw [hps]
    have hfac : ∀ u : ι, (∑ δu : Fin (r u), A u δu (δ' u) * B u δu (θ u)) =
        if δ' u = θ u then 1 else 0 := fun u ↦ by
      have h1 := congrFun (congrFun (hAB u) (δ' u)) (θ u)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
    simp_rw [hfac]
    by_cases hEq : δ' = θ
    · subst hEq; simp
    · obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hEq
      simp only [hEq, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])
  simp_rw [horth]
  rw [Finset.sum_eq_single δ' (fun θ _ hne ↦ by simp only [hne.symm, ↓reduceIte, zero_mul])
    (fun h ↦ (h (Finset.mem_univ δ')).elim)]
  simp

end GlueHelpers

section EdgeGaugeInvariance
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
  {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*} [CommSemiring R]

/-- Applying `N.gaugeAlongAdj hadj C₁ C₂` acts on the `v`-side contraction
`subtreeEval v u hadj.symm` by matrix-vector multiplication with `C₂`. -/
theorem TreeTensor.subtreeEval_gaugeAlongAdj_right (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    (γ : Fin (rank ⟨s(u, v), hadj⟩)) (i_sub : (w : sideExt T ext v u) → Fin (n w.1)) :
    (N.gaugeAlongAdj hadj C₁ C₂).subtreeEval v u hadj.symm (adjEdgeCast rank hadj γ) i_sub =
      ∑ γ' : Fin (rank ⟨s(u, v), hadj⟩),
        C₂ γ γ' * N.subtreeEval v u hadj.symm (adjEdgeCast rank hadj γ') i_sub := by
  conv_lhs => rw [TreeTensor.subtreeEval_eq_sum_prod _ hT hadj.symm]
  let e_v : T.incidenceSet v := ⟨s(u, v), hadj, Sym2.mem_mk_right u v⟩
  have hev_eq : edgeGaugeMatrixAlongAdj (rank := rank) hadj C₁ C₂ v =
      Matrix.singleModeEndo e_v C₂ := by
    funext e; by_cases he : e = e_v
    · subst he; rw [edgeGaugeMatrixAlongAdj_snd hadj C₁ C₂ rfl, Matrix.singleModeEndo_same]
      ext a b; rfl
    · rw [edgeGaugeMatrixAlongAdj_of_ne_edge hadj C₁ C₂ (fun h ↦ he (Subtype.ext h)),
        Matrix.singleModeEndo_ne _ _ he]
  have hprod_eq : ∀ (δ : (w : {w : V // w ∈ T.neighborSet v \ {u}}) →
        Fin (rank ⟨s(w.1, v), ((T.mem_neighborSet v w.1).mp w.2.1).symm⟩)),
      (∏ w : {w : V // w ∈ T.neighborSet v \ {u}},
        (N.gaugeAlongAdj hadj C₁ C₂).subtreeEval w.1 v ((T.mem_neighborSet v w.1).mp w.2.1).symm
          (δ w) (fun z ↦ i_sub ⟨z.1, edgeSide_subset_of_adj hT hadj w.2.1 w.2.2 z.2⟩)) =
      ∏ w : {w : V // w ∈ T.neighborSet v \ {u}},
        N.subtreeEval w.1 v ((T.mem_neighborSet v w.1).mp w.2.1).symm (δ w)
          (fun z ↦ i_sub ⟨z.1, edgeSide_subset_of_adj hT hadj w.2.1 w.2.2 z.2⟩) := fun δ ↦ by
    refine Finset.prod_congr rfl fun w _ ↦
      TreeTensor.subtreeEval_eq_of_core_eqOn _ (fun z hz ↦ ?_) _ _
    have hzw : z ∈ T.edgeSide v u := edgeSide_subset_of_adj hT hadj w.2.1 w.2.2 hz
    have hzu : z ≠ u := fun h ↦ notMem_edgeSide_of_adj hT hadj.symm (h ▸ hzw)
    have hzv : z ≠ v := fun h ↦ notMem_edgeSide_of_adj hT
      ((T.mem_neighborSet v w.1).mp w.2.1).symm (h ▸ hz)
    exact funext fun p ↦ N.gaugeAlongAdj_core_ne hadj C₁ C₂ hzu hzv p
  have hnode_eq : ∀ (δ : (w : {w : V // w ∈ T.neighborSet v \ {u}}) →
        Fin (rank ⟨s(w.1, v), ((T.mem_neighborSet v w.1).mp w.2.1).symm⟩)),
      (N.gaugeAlongAdj hadj C₁ C₂).core v
          (restrictSideNodePhys ext n v (T.self_mem_edgeSide v u) i_sub)
          (glueIncidenceBond hadj.symm (adjEdgeCast rank hadj γ) δ) =
        ∑ γ' : Fin (rank ⟨s(u, v), hadj⟩),
          C₂ γ γ' * N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v u) i_sub)
            (glueIncidenceBond hadj.symm (adjEdgeCast rank hadj γ') δ) := fun δ ↦ by
    simp only [TreeTensor.gaugeAlongAdj_core, hev_eq, ← Matrix.modeEndo_def, Matrix.modeEndo_apply]
    refine Finset.sum_congr rfl fun γ' _ ↦ ?_
    have hbr : glueIncidenceBond hadj.symm (adjEdgeCast rank hadj γ) δ e_v = γ :=
      Fin.ext (glueIncidenceBond_bridge hadj.symm (adjEdgeCast rank hadj γ) δ Sym2.eq_swap)
    rw [hbr, glueIncidenceBond_update_swap]
  simp_rw [hprod_eq, hnode_eq, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [TreeTensor.subtreeEval_eq_sum_prod _ hT hadj.symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ _ ↦ mul_assoc _ _ _

/-- Applying `N.gaugeAlongAdj hadj C₁ C₂` acts on the `u`-side contraction `subtreeEval u v hadj`
by matrix-vector multiplication with `C₁`. -/
theorem TreeTensor.subtreeEval_gaugeAlongAdj_left (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v)
    (C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R)
    (γ : Fin (rank ⟨s(u, v), hadj⟩)) (i_sub : (w : sideExt T ext u v) → Fin (n w.1)) :
    (N.gaugeAlongAdj hadj C₁ C₂).subtreeEval u v hadj γ i_sub =
      ∑ γ' : Fin (rank ⟨s(u, v), hadj⟩), C₁ γ γ' * N.subtreeEval u v hadj γ' i_sub := by
  let iso := finCongr (congrArg rank (edge_swap hadj))
  have hcast : adjEdgeCast rank hadj.symm (iso γ) = γ := Fin.ext rfl
  have hcast' : ∀ γ' : Fin (rank ⟨s(v, u), hadj.symm⟩),
      adjEdgeCast rank hadj.symm γ' = iso.symm γ' := fun _ ↦ Fin.ext rfl
  rw [N.gaugeAlongAdj_symm hadj C₁ C₂]
  conv_lhs => rw [← hcast]
  rw [TreeTensor.subtreeEval_gaugeAlongAdj_right _ hT hadj.symm]
  refine Fintype.sum_equiv iso.symm _ _ fun γ' ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hcast']
  congr 1

/-- **Single-Edge Gauge Invariance**: if `C₁ᵀ * C₂ = 1` across `hadj : T.Adj u v`, then
`(N.gaugeAlongAdj hadj C₁ C₂).eval = N.eval`. -/
theorem TreeTensor.eval_gaugeAlongAdj_eq (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v)
    {C₁ C₂ : Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) R}
    (hC : C₁ᵀ * C₂ = 1) :
    (N.gaugeAlongAdj hadj C₁ C₂).eval = N.eval := by
  funext i
  rw [(N.gaugeAlongAdj hadj C₁ C₂).eval_eq_sum_subtreeEval hT hadj i,
    N.eval_eq_sum_subtreeEval hT hadj i]
  have hrhs : (∑ α_e : Fin (rank ⟨s(u, v), hadj⟩),
      (N.gaugeAlongAdj hadj C₁ C₂).subtreeEval u v hadj α_e
          (restrictSide (T := T) (Vext := ext) u v i) *
        (N.gaugeAlongAdj hadj C₁ C₂).subtreeEval v u hadj.symm (adjEdgeCast rank hadj α_e)
          (restrictSide (T := T) (Vext := ext) v u i)) =
      ∑ α_e : Fin (rank ⟨s(u, v), hadj⟩),
        (∑ θ₁ : Fin (rank ⟨s(u, v), hadj⟩), C₁ α_e θ₁ *
            N.subtreeEval u v hadj θ₁ (restrictSide (T := T) (Vext := ext) u v i)) *
          (∑ θ₂ : Fin (rank ⟨s(u, v), hadj⟩), C₂ α_e θ₂ *
            N.subtreeEval v u hadj.symm (adjEdgeCast rank hadj θ₂)
              (restrictSide (T := T) (Vext := ext) v u i)) :=
    Finset.sum_congr rfl fun α_e _ ↦ by
      rw [N.subtreeEval_gaugeAlongAdj_left hT hadj C₁ C₂ α_e,
        N.subtreeEval_gaugeAlongAdj_right hT hadj C₁ C₂ α_e]
  rw [hrhs]
  exact sum_mul_sum_eq_of_transpose_mul hC
    (fun θ₁ ↦ N.subtreeEval u v hadj θ₁ (restrictSide (T := T) (Vext := ext) u v i))
    (fun θ₂ ↦ N.subtreeEval v u hadj.symm (adjEdgeCast rank hadj θ₂)
      (restrictSide (T := T) (Vext := ext) v u i))

private def edgeGaugeMatrixByDirOn (S : Finset T.edgeSet)
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (q : V) (e : T.incidenceSet q) : Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R :=
  if ⟨e.1, e.2.1⟩ ∈ S then edgeGaugeMatrixByDir C q e else 1

omit [Fintype V] [DecidableRel T.Adj] in
private lemma edgeGaugeMatrixByDir_eq_along {u v : V} (hadj : T.Adj u v)
    (C : ∀ {a b : V} (h : T.Adj a b), Matrix (Fin (rank ⟨s(a, b), h⟩)) (Fin (rank ⟨s(a, b), h⟩)) R)
    {q : V} {e : T.incidenceSet q} (he : e.1 = s(u, v)) :
    let iso := finCongr (congrArg rank (edge_swap hadj.symm))
    edgeGaugeMatrixByDir (rank := rank) C q e =
      edgeGaugeMatrixAlongAdj (rank := rank) hadj ((C hadj.symm).reindex iso iso) (C hadj) q e := by
  intro iso
  have hmem : q ∈ s(u, v) := he ▸ e.2.2
  have ho_eq : (incidentEdge q (otherVertex q e)).1 = s(u, v) :=
    (incidentEdge_otherVertex q e).trans he
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · rw [edgeGaugeMatrixAlongAdj_fst hadj _ (C hadj) he]
    refine (edgeGaugeMatrixByDir_eq_of_other C (Sym2.congr_right.mp ho_eq) hadj
      (Subtype.ext (Sym2.eq_swap.trans he.symm))).trans ?_
    ext a b; rfl
  · rw [edgeGaugeMatrixAlongAdj_snd hadj _ (C hadj) he]
    exact edgeGaugeMatrixByDir_eq_of_other C (Sym2.congr_right.mp (ho_eq.trans Sym2.eq_swap))
      hadj.symm (Subtype.ext he.symm)

omit [Fintype V] [DecidableRel T.Adj] in
private lemma edgeGaugeMatrixByDirOn_insert {u v : V} (hadj : T.Adj u v)
    {S : Finset T.edgeSet} (hne : (⟨s(u, v), hadj⟩ : T.edgeSet) ∉ S)
    (C : ∀ {a b : V} (h : T.Adj a b), Matrix (Fin (rank ⟨s(a, b), h⟩)) (Fin (rank ⟨s(a, b), h⟩)) R)
    (q : V) (e : T.incidenceSet q) :
    let iso := finCongr (congrArg rank (edge_swap hadj.symm))
    edgeGaugeMatrixByDirOn (rank := rank) (insert ⟨s(u, v), hadj⟩ S) C q e =
      edgeGaugeMatrixAlongAdj (rank := rank) hadj ((C hadj.symm).reindex iso iso) (C hadj) q e *
        edgeGaugeMatrixByDirOn (rank := rank) S C q e := by
  intro iso
  by_cases hcur : (⟨e.1, e.2.1⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩
  · simp only [edgeGaugeMatrixByDirOn, Finset.mem_insert, hcur, true_or, ↓reduceIte, hne,
      Matrix.mul_one]
    exact edgeGaugeMatrixByDir_eq_along hadj C (congrArg Subtype.val hcur)
  · have hne_e : e.1 ≠ s(u, v) := fun h ↦ hcur (Subtype.ext h)
    by_cases hS : (⟨e.1, e.2.1⟩ : T.edgeSet) ∈ S
    · simp [edgeGaugeMatrixByDirOn, hS, hne_e]
    · simp [edgeGaugeMatrixByDirOn, hcur, hS, hne_e]

/-- **All-Edge Directed Gauge Invariance**: if `(C h)ᵀ * C h.symm = 1` (modulo `Sym2.eq_swap`)
for every adjacent pair `h : T.Adj u v`, then `(N.gaugeByDir C).eval = N.eval`. -/
theorem TreeTensor.eval_gaugeByDir_eq (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (hC : ∀ {u v : V} (h : T.Adj u v),
      (C h)ᵀ * (C h.symm).reindex
        (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
          (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩)))
        (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
          (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩))) = 1) :
    (N.gaugeByDir C).eval = N.eval := by
  have hfold : ∀ S : Finset T.edgeSet,
      (N.edgeGaugeApply (edgeGaugeMatrixByDirOn S C)).eval = N.eval := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      rw [show edgeGaugeMatrixByDirOn (rank := rank) ∅ C = fun _ _ ↦ 1 from
        funext fun q ↦ funext fun e ↦ by simp [edgeGaugeMatrixByDirOn],
        TreeTensor.edgeGaugeApply_one]
    | @insert e₀ S hnot ih =>
      rcases e₀ with ⟨e_val, he_mem⟩; induction e_val using Sym2.ind with | _ u v =>
      have hadj : T.Adj u v := he_mem
      let iso := finCongr (congrArg rank (edge_swap hadj.symm))
      have hstep : N.edgeGaugeApply (edgeGaugeMatrixByDirOn (insert ⟨s(u, v), hadj⟩ S) C) =
          (N.edgeGaugeApply (edgeGaugeMatrixByDirOn S C)).gaugeAlongAdj hadj
            ((C hadj.symm).reindex iso iso) (C hadj) := by
        rw [TreeTensor.gaugeAlongAdj_def, TreeTensor.edgeGaugeApply_edgeGaugeApply]
        congr 1; funext q e; exact edgeGaugeMatrixByDirOn_insert hadj hnot C q e
      rw [hstep, TreeTensor.eval_gaugeAlongAdj_eq _ hT hadj
        (transpose_reindex_mul_eq_one (congrArg rank (edge_swap hadj.symm)) (hC hadj.symm)), ih]
  rw [TreeTensor.gaugeByDir_def, ← show edgeGaugeMatrixByDirOn (rank := rank) Finset.univ C =
    edgeGaugeMatrixByDir C from funext fun q ↦ funext fun e ↦ by simp [edgeGaugeMatrixByDirOn]]
  exact hfold Finset.univ

/-- **Symmetric Orthogonal Gauge Invariance**: if `∀ e, (Q e).IsOrthonormalCols`, then
`(N.orthogonalGauge Q).eval = N.eval`. -/
theorem TreeTensor.eval_orthogonalGauge_eq (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (hQ : ∀ e, (Q e).IsOrthonormalCols) : (N.orthogonalGauge Q).eval = N.eval := by
  rw [TreeTensor.orthogonalGauge_eq_gaugeByDir]
  refine N.eval_gaugeByDir_eq hT _ fun {u v} h ↦ ?_
  rw [reindex_finCongr_eq_of_eq Q (edge_swap h.symm)]
  exact Matrix.isOrthonormalCols_iff.mp (hQ _)

/-- Decidable equality on `TreeTensorNetwork.NodeAxis` inherited from `NodePhys` and `Fin`. -/
instance instDecidableEqNodeAxis (T : SimpleGraph V) (ext : Finset V) (n : ext → ℕ)
    (rank : T.edgeSet → ℕ) (q : V) (k : Option (T.incidenceSet q)) :
    DecidableEq (NodeAxis T ext n rank q k) := by
  cases k with
  | none => exact instDecidableEqNodePhys ext n q
  | some e => exact instDecidableEqFin (rank ⟨e.1, e.2.1⟩)

private def liftIncidenceGauge (q : V)
    (C : (e : T.incidenceSet q) → Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R)
    (k : Option (T.incidenceSet q)) :
    Matrix (NodeAxis T ext n rank q k) (NodeAxis T ext n rank q k) R :=
  match k with | none => 1 | some e => C e

private lemma coreTensor_edgeGaugeApply (N : TreeTensor T ext n rank R)
    (C : ∀ (q : V) (e : T.incidenceSet q),
      Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) R) (q : V) :
    (N.edgeGaugeApply C).coreTensor q =
      Matrix.multilinearContract (liftIncidenceGauge (ext := ext) (n := n) q (C q))
        (N.coreTensor q) := by
  ext idx
  let p : NodePhys ext n q := idx none
  let β : (e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩) := fun e ↦ idx (some e)
  have hlhs : (N.edgeGaugeApply C).coreTensor q idx = (N.edgeGaugeApply C).core q p β :=
    TreeTensor.coreTensor_apply _ _ _
  have hrhs : Matrix.multilinearContract (liftIncidenceGauge (ext := ext) (n := n) q (C q))
        (N.coreTensor q) idx =
      ∑ θ : (k : Option (T.incidenceSet q)) → NodeAxis T ext n rank q k,
        (∏ k : Option (T.incidenceSet q),
          liftIncidenceGauge (ext := ext) (n := n) q (C q) k (idx k) (θ k)) *
        N.coreTensor q θ := Matrix.multilinearContract_apply _ _ _
  rw [hlhs, TreeTensor.edgeGaugeApply_core, Matrix.multilinearContract_apply, hrhs,
    ← (Equiv.piOptionEquivProd (β := NodeAxis T ext n rank q)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single (idx none)]
  · refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [Fintype.prod_option]
    have hnone : liftIncidenceGauge (T := T) (ext := ext) (n := n) q (C q) none
        (idx none) (Equiv.piOptionEquivProd.symm (idx none, β') none) = 1 := Matrix.one_apply_eq _
    rw [hnone, one_mul]; rfl
  · intro p₀ _ hp₀; refine Finset.sum_eq_zero fun β' _ ↦ ?_; rw [Fintype.prod_option]
    have hnone : liftIncidenceGauge (T := T) (ext := ext) (n := n) q (C q) none
        (idx none) (Equiv.piOptionEquivProd.symm (p₀, β') none) = 0 := Matrix.one_apply_ne hp₀.symm
    rw [hnone, zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Core Frobenius Norm Preservation**: under an orthogonal edge gauge
(`∀ e, (Q e).IsOrthonormalCols`), every local core tensor preserves its Frobenius norm. -/
theorem TreeTensor.frobeniusNorm_coreTensor_orthogonalGauge (N : TreeTensor T ext n rank ℝ)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) ℝ)
    (hQ : ∀ e, (Q e).IsOrthonormalCols) (q : V) :
    Matrix.frobeniusNorm ((N.orthogonalGauge Q).coreTensor q) =
      Matrix.frobeniusNorm (N.coreTensor q) := by
  rw [TreeTensor.orthogonalGauge_def, coreTensor_edgeGaugeApply]
  refine Matrix.frobeniusNorm_multilinearContract_of_isOrthonormalCols (fun k ↦ ?_) _
  cases k with
  | none => exact Matrix.isOrthonormalCols_one
  | some e => exact hQ ⟨e.1, e.2.1⟩

/-- Left-inverse property of orthogonal edge gauges: applying `fun e ↦ (Q e)ᵀ` after `Q` recovers
`N` whenever `∀ e, (Q e).IsOrthonormalCols`. -/
theorem TreeTensor.orthogonalGauge_inv (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (hQ : ∀ e, (Q e).IsOrthonormalCols) :
    (N.orthogonalGauge Q).orthogonalGauge (fun e ↦ (Q e)ᵀ) = N := by
  rw [TreeTensor.orthogonalGauge_def, TreeTensor.orthogonalGauge_def,
    TreeTensor.edgeGaugeApply_edgeGaugeApply,
    show (fun (q : V) (e : T.incidenceSet q) ↦ (Q ⟨e.1, e.2.1⟩)ᵀ * Q ⟨e.1, e.2.1⟩) =
      fun _ _ ↦ 1 from funext fun q ↦ funext fun e ↦ Matrix.isOrthonormalCols_iff.mp (hQ _),
    TreeTensor.edgeGaugeApply_one]

end EdgeGaugeInvariance

section EdgeGaugeCommRing
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
  {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*} [CommRing R]

/-- Right-inverse property of orthogonal edge gauges over a commutative ring `R`: applying `Q`
after `fun e ↦ (Q e)ᵀ` recovers `N` whenever `∀ e, (Q e).IsOrthonormalCols`. -/
theorem TreeTensor.orthogonalGauge_transpose_inv (N : TreeTensor T ext n rank R)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (hQ : ∀ e, (Q e).IsOrthonormalCols) :
    (N.orthogonalGauge (fun e ↦ (Q e)ᵀ)).orthogonalGauge Q = N := by
  rw [TreeTensor.orthogonalGauge_def, TreeTensor.orthogonalGauge_def,
    TreeTensor.edgeGaugeApply_edgeGaugeApply,
    show (fun (q : V) (e : T.incidenceSet q) ↦ Q ⟨e.1, e.2.1⟩ * (Q ⟨e.1, e.2.1⟩)ᵀ) =
      fun _ _ ↦ 1 from
        funext fun q ↦ funext fun e ↦ mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp (hQ _)),
    TreeTensor.edgeGaugeApply_one]

end EdgeGaugeCommRing

section BranchCovariance
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
  {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*} [CommSemiring R]

private def branchIncidenceEquiv {v q : V} (hvq : T.Adj v q) :
    Option {u : V // u ∈ T.neighborSet v \ {q}} ≃ T.incidenceSet v where
  toFun
    | none => ⟨s(v, q), hvq, Sym2.mem_mk_left v q⟩
    | some u => ⟨s(v, u.1), u.2.1, Sym2.mem_mk_left v u.1⟩
  invFun e := if he : e.1 = s(v, q) then none else
    some ⟨(otherVertex v e).1, (otherVertex v e).2,
      fun h ↦ he ((incidentEdge_otherVertex v e).symm.trans (h ▸ rfl))⟩
  left_inv x := by
    cases x with
    | none => simp
    | some u =>
      have hne : s(v, u.1) ≠ s(v, q) := fun h ↦ u.2.2 (Sym2.congr_right.mp h)
      have ho : (otherVertex v ⟨s(v, u.1), u.2.1, Sym2.mem_mk_left v u.1⟩).1 = u.1 :=
        Sym2.congr_right.mp (incidentEdge_otherVertex v _)
      simp [hne, ho]
  right_inv e := by
    by_cases he : e.1 = s(v, q)
    · simp [he, Subtype.ext_iff]
    · simp only [he, ↓reduceDIte]; exact Subtype.ext (incidentEdge_otherVertex v e)

private lemma subtreeEval_gaugeByDir_aux (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (hC : ∀ {u v : V} (h : T.Adj u v),
      (C h)ᵀ * (C h.symm).reindex
        (finCongr (congrArg rank (edge_swap h.symm)))
        (finCongr (congrArg rank (edge_swap h.symm))) = 1) (m : ℕ) :
    ∀ {v q : V} (hvq : T.Adj v q), (T.edgeSide v q).card ≤ m →
      ∀ (γ : Fin (rank ⟨s(v, q), hvq⟩)) (i_sub : (w : sideExt T ext v q) → Fin (n w.1)),
        (N.gaugeByDir C).subtreeEval v q hvq γ i_sub =
          ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩),
            (C hvq.symm).reindex (finCongr (congrArg rank (edge_swap hvq.symm)))
              (finCongr (congrArg rank (edge_swap hvq.symm))) γ γ' *
            N.subtreeEval v q hvq γ' i_sub := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v q hvq hcard γ i_sub
    let Child := {u : V // u ∈ T.neighborSet v \ {q}}
    have hlt : ∀ u : Child, (T.edgeSide u.1 v).card < m := fun u ↦
      lt_of_lt_of_le (Finset.card_lt_card
        ⟨edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2,
          fun hsub ↦ notMem_edgeSide_of_adj hT u.2.1.symm
            (hsub (T.self_mem_edgeSide v q))⟩) hcard
    have hchild : ∀ (u : Child) (δu)
        (iu : (w : sideExt T ext u.1 v) → Fin (n w.1)),
        (N.gaugeByDir C).subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2.1).symm δu iu =
          ∑ θu, (C u.2.1).reindex (finCongr (congrArg rank (edge_swap u.2.1)))
              (finCongr (congrArg rank (edge_swap u.2.1))) δu θu *
            N.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2.1).symm θu iu :=
      fun u δu iu ↦ ih _ (hlt u) ((T.mem_neighborSet v u.1).mp u.2.1).symm le_rfl δu iu
    let eInc := branchIncidenceEquiv (T := T) hvq
    let rChild : Child → ℕ :=
      fun u ↦ rank ⟨s(u.1, v), ((T.mem_neighborSet v u.1).mp u.2.1).symm⟩
    let βEquiv : ((e : T.incidenceSet v) → Fin (rank ⟨e.1, e.2.1⟩)) ≃
        Fin (rank ⟨s(v, q), hvq⟩) × ((u : Child) → Fin (rChild u)) :=
      { toFun := fun β ↦ (β (eInc none), fun u ↦ Fin.cast
          (congrArg rank (edge_swap ((T.mem_neighborSet v u.1).mp u.2.1)))
          (β (eInc (some u))))
        invFun := fun p ↦ glueIncidenceBond hvq p.1 p.2
        left_inv := fun β ↦ funext fun e ↦ by
          obtain ⟨k, rfl⟩ := eInc.surjective e
          cases k with
          | none => exact Fin.ext (glueIncidenceBond_bridge hvq _ _ rfl)
          | some u =>
            exact Fin.ext ((glueIncidenceBond_child hvq _ _ (u := u) rfl).trans rfl)
        right_inv := fun ⟨γ', δ'⟩ ↦ Prod.ext
          (Fin.ext (glueIncidenceBond_bridge hvq γ' δ' rfl))
          (funext fun u ↦ Fin.ext
            (glueIncidenceBond_child hvq γ' δ' (u := u) rfl)) }
    let C_par := (C hvq.symm).reindex (finCongr (congrArg rank (edge_swap hvq.symm)))
      (finCongr (congrArg rank (edge_swap hvq.symm)))
    let R_u : (u : Child) → Matrix (Fin (rChild u)) (Fin (rChild u)) R :=
      fun u ↦ C ((T.mem_neighborSet v u.1).mp u.2.1).symm
    let C_u : (u : Child) → Matrix (Fin (rChild u)) (Fin (rChild u)) R := fun u ↦
      (C u.2.1).reindex (finCongr (congrArg rank (edge_swap u.2.1)))
        (finCongr (congrArg rank (edge_swap u.2.1)))
    have hnode : ∀ δ : (u : Child) → Fin (rChild u),
        (N.gaugeByDir C).core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
            (glueIncidenceBond hvq γ δ) =
          ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩), C_par γ γ' *
            ∑ δ' : (u : Child) → Fin (rChild u), (∏ u : Child, R_u u (δ u) (δ' u)) *
              N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
                (glueIncidenceBond hvq γ' δ') := fun δ ↦ by
      simp only [TreeTensor.gaugeByDir_core, Matrix.multilinearContract_apply]
      rw [← βEquiv.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ' _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ' _ ↦ ?_
      rw [← eInc.prod_comp, Fintype.prod_option, mul_assoc]; congr 1
      · rw [show glueIncidenceBond hvq γ δ (eInc none) = γ from
            Fin.ext (glueIncidenceBond_bridge hvq γ δ rfl),
          show (βEquiv.symm (γ', δ')) (eInc none) = γ' from
            Fin.ext (glueIncidenceBond_bridge hvq γ' δ' rfl),
          edgeGaugeMatrixByDir_eq_of_other C (Sym2.congr_right.mp
            (incidentEdge_otherVertex v (eInc none))) hvq (edge_swap hvq.symm)]
        rfl
      · congr 1; refine Finset.prod_congr rfl fun u _ ↦ ?_
        have h1 : (glueIncidenceBond hvq γ δ (eInc (some u))).1 = (δ u).1 :=
          glueIncidenceBond_child hvq γ δ rfl
        have h2 : ((βEquiv.symm (γ', δ')) (eInc (some u))).1 = (δ' u).1 :=
          glueIncidenceBond_child hvq γ' δ' rfl
        rw [edgeGaugeMatrixByDir_eq_of_other C
          (Sym2.congr_right.mp (incidentEdge_otherVertex v (eInc (some u))))
          u.2.1 (edge_swap u.2.1.symm), Matrix.reindex_apply]
        dsimp only [R_u, Matrix.submatrix_apply, Equiv.symm_symm, finCongr_apply]
        congr 1 <;> exact Fin.ext (by simp [h1, h2])
    have hprod_eq : ∀ δ : (u : Child) → Fin (rChild u),
        (∏ u : Child, (N.gaugeByDir C).subtreeEval u.1 v
            ((T.mem_neighborSet v u.1).mp u.2.1).symm (δ u)
            (fun w ↦ i_sub ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩)) =
          ∑ θ : (u : Child) → Fin (rChild u),
            (∏ u : Child, C_u u (δ u) (θ u)) *
              (∏ u : Child, N.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2.1).symm (θ u)
                (fun w ↦ i_sub ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩)) :=
      fun δ ↦ by
        rw [Finset.prod_congr rfl fun u _ ↦ hchild u (δ u) _, Fintype.prod_sum]
        exact Finset.sum_congr rfl fun θ _ ↦ Finset.prod_mul_distrib
    conv_lhs => rw [TreeTensor.subtreeEval_eq_sum_prod _ hT hvq]
    let D := (u : Child) → Fin (rChild u)
    calc (∑ δ : D,
          (N.gaugeByDir C).core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
              (glueIncidenceBond hvq γ δ) *
            ∏ u : Child, (N.gaugeByDir C).subtreeEval u.1 v
              ((T.mem_neighborSet v u.1).mp u.2.1).symm (δ u)
              (fun w ↦ i_sub ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩))
        = ∑ δ : D, (∑ γ' : Fin (rank ⟨s(v, q), hvq⟩), C_par γ γ' *
            ∑ δ' : D, (∏ u : Child, R_u u (δ u) (δ' u)) *
              N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
                (glueIncidenceBond hvq γ' δ')) *
            (∑ θ : D, (∏ u : Child, C_u u (δ u) (θ u)) *
              (∏ u : Child, N.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2.1).symm (θ u)
                (fun w ↦ i_sub ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩))) := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [hnode δ, hprod_eq δ]
      _ = ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩), C_par γ γ' *
            ∑ δ : D,
              (∑ δ' : D, (∏ u : Child, R_u u (δ u) (δ' u)) *
                N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
                  (glueIncidenceBond hvq γ' δ')) *
                (∑ θ : D, (∏ u : Child, C_u u (δ u) (θ u)) *
                  (∏ u : Child, N.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2.1).symm (θ u)
                    (fun w ↦ i_sub
                      ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩))) := by
          rw [Finset.sum_congr rfl fun δ _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ ↦ mul_assoc _ _ _
      _ = ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩), C_par γ γ' * N.subtreeEval v q hvq γ' i_sub := by
          refine Finset.sum_congr rfl fun γ' _ ↦ congrArg (C_par γ γ' * ·) ?_
          rw [TreeTensor.subtreeEval_eq_sum_prod _ hT hvq]
          exact sum_branch_contraction_cancel R_u C_u
            (fun u ↦ hC ((T.mem_neighborSet v u.1).mp u.2.1).symm)
            (fun δ' ↦ N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
              (glueIncidenceBond hvq γ' δ'))
            (fun θ ↦ ∏ u : Child, N.subtreeEval u.1 v
              ((T.mem_neighborSet v u.1).mp u.2.1).symm (θ u)
              (fun w ↦ i_sub ⟨w.1, edgeSide_subset_of_adj hT hvq.symm u.2.1 u.2.2 w.2⟩))

/-- **Subtree Branch Covariance under Directed Edge Gauge**: under compatible directed edge
matrices `C`, gauging all interior edges inside `T.edgeSide v q` cancels while the cut edge
`s(v, q)` acts by `C hvq.symm` on `TreeTensor.subtreeEval v q hvq`. -/
theorem TreeTensor.subtreeEval_gaugeByDir (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    (C : ∀ {u v : V} (h : T.Adj u v), Matrix (Fin (rank ⟨s(u, v), h⟩)) (Fin (rank ⟨s(u, v), h⟩)) R)
    (hC : ∀ {u v : V} (h : T.Adj u v),
      (C h)ᵀ * (C h.symm).reindex
        (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
          (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩)))
        (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
          (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩))) = 1)
    {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (i_sub : (w : sideExt T ext v q) → Fin (n w.1)) :
    (N.gaugeByDir C).subtreeEval v q hvq γ i_sub =
      ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩),
        (C hvq.symm).reindex
            (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
              (⟨s(q, v), hvq.symm⟩ : T.edgeSet) = ⟨s(v, q), hvq⟩)))
            (finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
              (⟨s(q, v), hvq.symm⟩ : T.edgeSet) = ⟨s(v, q), hvq⟩))) γ γ' *
          N.subtreeEval v q hvq γ' i_sub :=
  subtreeEval_gaugeByDir_aux N hT C hC _ hvq le_rfl γ i_sub

/-- **Subtree Branch Covariance under Orthogonal Edge Gauge**: under an orthogonal edge gauge
(`∀ e, (Q e).IsOrthonormalCols`), interior edges inside `T.edgeSide v q` cancel and the cut
edge acts linearly by `Q ⟨s(v, q), hvq⟩`. -/
theorem TreeTensor.subtreeEval_orthogonalGauge (N : TreeTensor T ext n rank R) (hT : T.IsTree)
    (Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (hQ : ∀ e, (Q e).IsOrthonormalCols) {v q : V} (hvq : T.Adj v q)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (i_sub : (w : sideExt T ext v q) → Fin (n w.1)) :
    (N.orthogonalGauge Q).subtreeEval v q hvq γ i_sub =
      ∑ γ' : Fin (rank ⟨s(v, q), hvq⟩),
        Q ⟨s(v, q), hvq⟩ γ γ' * N.subtreeEval v q hvq γ' i_sub := by
  rw [TreeTensor.orthogonalGauge_eq_gaugeByDir]
  have hret := N.subtreeEval_gaugeByDir hT (fun {u v} h ↦ Q ⟨s(u, v), h⟩) (fun {u v} h ↦ by
    rw [reindex_finCongr_eq_of_eq Q (edge_swap h.symm)]
    exact Matrix.isOrthonormalCols_iff.mp (hQ _)) hvq γ i_sub
  simpa only [reindex_finCongr_eq_of_eq Q (edge_swap hvq.symm)] using hret

end BranchCovariance

end TreeTensorNetwork

/-! ### 3. Cholesky-Weighted Orthogonal Procrustes Expansion, SVD Optimality, and Absorption -/

namespace Matrix

section WeightedProcrustes

/-- Weighted orthogonal Procrustes quadratic objective
`((Q * X - Z)ᵀ * Mf * (Q * X - Z)).trace`. -/
def weightedProcrustesObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mf : Matrix ι ι ℝ) (X Z : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) : ℝ :=
  ((Q * X - Z)ᵀ * Mf * (Q * X - Z)).trace

/-- Definitional expansion of `Matrix.weightedProcrustesObjective`. -/
theorem weightedProcrustesObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mf : Matrix ι ι ℝ) (X Z : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) :
    weightedProcrustesObjective Mf X Z Q = ((Q * X - Z)ᵀ * Mf * (Q * X - Z)).trace := rfl

/-- **Weighted Procrustes Trace Expansion**: when `Mf.IsSymm`,
`weightedProcrustesObjective Mf X Z Q` equals
`(Xᵀ * Qᵀ * Mf * Q * X).trace - 2 * (Qᵀ * (Mf * Z * Xᵀ)).trace + (Zᵀ * Mf * Z).trace`. -/
theorem weightedProcrustesObjective_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Mf : Matrix ι ι ℝ} (hMf : Mf.IsSymm) (X Z : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) :
    weightedProcrustesObjective Mf X Z Q =
      (Xᵀ * Qᵀ * Mf * Q * X).trace - 2 * (Qᵀ * (Mf * Z * Xᵀ)).trace + (Zᵀ * Mf * Z).trace := by
  rw [weightedProcrustesObjective_def]
  have hexp : (Q * X - Z)ᵀ * Mf * (Q * X - Z) =
      Xᵀ * Qᵀ * Mf * Q * X - Xᵀ * Qᵀ * Mf * Z - Zᵀ * Mf * Q * X + Zᵀ * Mf * Z := by
    simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hcross₁ : (Xᵀ * Qᵀ * Mf * Z).trace = (Zᵀ * Mf * Q * X).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, hMf.eq, Matrix.mul_assoc]
  have hcross₂ : (Zᵀ * Mf * Q * X).trace = (Qᵀ * (Mf * Z * Xᵀ)).trace := by
    calc (Zᵀ * Mf * Q * X).trace = ((Zᵀ * Mf * Q) * X).trace := rfl
      _ = (X * (Zᵀ * Mf * Q)).trace := trace_mul_comm _ _
      _ = ((X * (Zᵀ * Mf * Q))ᵀ).trace := (trace_transpose _).symm
      _ = (Qᵀ * (Mf * Z * Xᵀ)).trace := by
          simp only [transpose_mul, transpose_transpose, hMf.eq, Matrix.mul_assoc]
  rw [hexp, trace_add, trace_sub, trace_sub, hcross₁, hcross₂]; ring

/-- `Matrix.weightedProcrustesObjective` is invariant under row and column reindexing. -/
theorem weightedProcrustesObjective_reindex {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (eι : ι₁ ≃ ι₂) (eκ : κ₁ ≃ κ₂) (Mf : Matrix ι₁ ι₁ ℝ) (X Z : Matrix ι₁ κ₁ ℝ)
    (Q : Matrix ι₁ ι₁ ℝ) :
    weightedProcrustesObjective (Mf.reindex eι eι) (X.reindex eι eκ) (Z.reindex eι eκ)
        (Q.reindex eι eι) =
      weightedProcrustesObjective Mf X Z Q := by
  have hQX : Q.reindex eι eι * X.reindex eι eκ = (Q * X).reindex eι eκ := by ext a j; simp
  have hsub : (Q * X).reindex eι eκ - Z.reindex eι eκ = (Q * X - Z).reindex eι eκ := rfl
  have htr : ((Q * X - Z).reindex eι eκ)ᵀ = (Q * X - Z)ᵀ.reindex eκ eι := rfl
  have hm1 : (Q * X - Z)ᵀ.reindex eκ eι * Mf.reindex eι eι =
      ((Q * X - Z)ᵀ * Mf).reindex eκ eι := by ext j a; simp
  have hm2 : ((Q * X - Z)ᵀ * Mf).reindex eκ eι * (Q * X - Z).reindex eι eκ =
      ((Q * X - Z)ᵀ * Mf * (Q * X - Z)).reindex eκ eκ := by ext j k; simp
  rw [weightedProcrustesObjective_def, hQX, hsub, htr, hm1, hm2]
  simp [weightedProcrustesObjective_def, trace, ← eκ.sum_comp]

/-- Specialization of `weightedProcrustesObjective_eq` at `Mf = 1` for orthogonal `Q`
(`Qᵀ * Q = 1`). -/
theorem weightedProcrustesObjective_one_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X Z : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) :
    weightedProcrustesObjective 1 X Z Q =
      (Xᵀ * X).trace - 2 * (Qᵀ * (Z * Xᵀ)).trace + (Zᵀ * Z).trace := by
  rw [weightedProcrustesObjective_eq (isSymm_one : (1 : Matrix ι ι ℝ).IsSymm)]
  have hX : Xᵀ * Qᵀ * (1 : Matrix ι ι ℝ) * Q * X = Xᵀ * X := by
    calc Xᵀ * Qᵀ * (1 : Matrix ι ι ℝ) * Q * X = Xᵀ * (Qᵀ * Q) * X := by
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = Xᵀ * X := by rw [hQ, Matrix.mul_one]
  rw [hX, Matrix.one_mul, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
/-- At `Mf = 1`, `weightedProcrustesObjective 1 X Z Q` equals `‖Q * X - Z‖ ^ 2`. -/
theorem weightedProcrustesObjective_one_eq_frobenius_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (X Z : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) :
    weightedProcrustesObjective 1 X Z Q = ‖Q * X - Z‖ ^ 2 := by
  rw [weightedProcrustesObjective_def, frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_left_eq_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Z : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) : ‖Q * X - Z‖ ^ 2 = ‖Zᵀ - Xᵀ * Qᵀ‖ ^ 2 := by
  rw [← norm_neg (Q * X - Z), neg_sub, ← frobenius_norm_transpose (Z - Q * X),
    transpose_sub, transpose_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Left-Action Orthogonal Procrustes Optimality**: over `{Q : Matrix ι ι ℝ | Qᵀ * Q = 1}`,
the minimum of `‖Q * X - Z‖ ^ 2` is `‖X‖ ^ 2 + ‖Z‖ ^ 2 - 2 * nuclearNorm (Z * Xᵀ)`. -/
theorem isLeast_procrustes_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X Z : Matrix ι κ ℝ) :
    IsLeast ((fun Q ↦ ‖Q * X - Z‖ ^ 2) '' {Q : Matrix ι ι ℝ | Qᵀ * Q = 1})
      (‖X‖ ^ 2 + ‖Z‖ ^ 2 - 2 * nuclearNorm (Z * Xᵀ)) := by
  have himg : ((fun Q ↦ ‖Q * X - Z‖ ^ 2) '' {Q : Matrix ι ι ℝ | Qᵀ * Q = 1}) =
      ((fun P ↦ ‖Zᵀ - Xᵀ * P‖ ^ 2) '' {P : Matrix ι ι ℝ | Pᵀ * P = 1}) := by
    ext y; constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa only [transpose_transpose] using mul_eq_one_comm.mp hQ
      exact ⟨Qᵀ, hQt, (frobenius_norm_sq_left_eq_right X Z Q).symm⟩
    · rintro ⟨P, hP, rfl⟩
      have hPt : (Pᵀ)ᵀ * Pᵀ = 1 := by simpa only [transpose_transpose] using mul_eq_one_comm.mp hP
      refine ⟨Pᵀ, hPt, ?_⟩
      simpa only [transpose_transpose] using frobenius_norm_sq_left_eq_right X Z Pᵀ
  rw [himg, add_comm (‖X‖ ^ 2), ← frobenius_norm_transpose X, ← frobenius_norm_transpose Z]
  simpa only [transpose_transpose] using isLeast_frobenius_sub_sq_orthogonal Zᵀ Xᵀ

open scoped Matrix.Norms.Frobenius in
/-- **SVD Minimizer for Left-Action Orthogonal Procrustes**: if `Z * Xᵀ = U * diagonal σ * Wᵀ` is
a real SVD (`Uᵀ * U = 1`, `Wᵀ * W = 1`, `σ ≥ 0`), then `Q₀ := U * Wᵀ` is orthogonal, attains
`‖Q₀ * X - Z‖ ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 - 2 * ∑ i, σ i`, and minimizes `‖Q * X - Z‖ ^ 2` over all
orthogonal `Q`. -/
theorem procrustes_svd_minimizer {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {X Z : Matrix ι κ ℝ} {U W : Matrix ι ι ℝ} {σ : ι → ℝ}
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Z * Xᵀ = U * diagonal σ * Wᵀ) :
    (U * Wᵀ)ᵀ * (U * Wᵀ) = 1 ∧
      ‖(U * Wᵀ) * X - Z‖ ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 - 2 * ∑ i : ι, σ i ∧
      ∀ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 → ‖(U * Wᵀ) * X - Z‖ ^ 2 ≤ ‖Q * X - Z‖ ^ 2 := by
  have hQ₀ : (U * Wᵀ)ᵀ * (U * Wᵀ) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU,
      Matrix.one_mul, mul_eq_one_comm.mp hW]
  have hP₀ : (W * Uᵀ)ᵀ * (W * Uᵀ) = 1 := by
    simpa only [transpose_mul, transpose_transpose] using mul_eq_one_comm.mp hQ₀
  have hval : ‖(U * Wᵀ) * X - Z‖ ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 - 2 * ∑ i : ι, σ i := by
    rw [frobenius_norm_sq_left_eq_right, transpose_mul, transpose_transpose,
      (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Zᵀ Xᵀ hP₀).mpr
        (by simpa only [transpose_transpose] using
          mul_transpose_mem_traceMaximizerSet_of_svd hU hW hσ hSVD),
      frobenius_norm_transpose, frobenius_norm_transpose, transpose_transpose, hSVD,
      nuclearNorm_of_svd hU hW hσ]
    ring
  refine ⟨hQ₀, hval, fun Q hQ ↦ ?_⟩
  have hmin := (isLeast_procrustes_orthogonal X Z).2 ⟨Q, hQ, rfl⟩
  rw [hSVD, nuclearNorm_of_svd hU hW hσ] at hmin; linarith

end WeightedProcrustes

section CholeskyAbsorption

/-- Applying `Matrix.modeEndo k₀ Q` left-multiplies the `k₀`-matricization by `Q`. -/
theorem modeMatricize_modeEndo_self {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] (k₀ : ι) (Q : Matrix (Θ k₀) (Θ k₀) ℝ)
    (T : ((k : ι) → Θ k) → ℝ) : modeMatricize k₀ (modeEndo k₀ Q T) = Q * modeMatricize k₀ T := by
  ext γ κ; rw [modeMatricize_apply, modeEndo_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hup : Function.update ((Equiv.piSplitAt k₀ Θ).symm (γ, κ)) k₀ s =
      (Equiv.piSplitAt k₀ Θ).symm (s, κ) := funext fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [Equiv.piSplitAt, hk]
  simp [hup]

/-- Single-mode Frobenius pairing equals the `M₀`-weighted trace of the `k₀`-matricizations. -/
theorem frobeniusInner_modeEndo_eq_trace_matricize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] (k₀ : ι)
    (M₀ : Matrix (Θ k₀) (Θ k₀) ℝ) (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (modeEndo k₀ M₀ B) =
      ((modeMatricize k₀ A)ᵀ * M₀ * modeMatricize k₀ B).trace := by
  rw [frobeniusInner_def, ← (Equiv.piSplitAt k₀ Θ).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  simp only [modeEndo_apply, modeMatricize_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hup : Function.update ((Equiv.piSplitAt k₀ Θ).symm (s, κ)) k₀ γ =
      (Equiv.piSplitAt k₀ Θ).symm (γ, κ) := funext fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [Equiv.piSplitAt, hk]
  have hk0 : (Equiv.piSplitAt k₀ Θ).symm (s, κ) k₀ = s := by simp
  rw [hup, hk0]; ring

/-- Mode-matrix family equal to `1` on mode `k₀` and `F k` on all inactive modes `k ≠ k₀`. -/
def inactiveModeMap {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} [∀ k, DecidableEq (Θ k)]
    {R : Type*} [Semiring R] (k₀ : ι) (F : (k : ι) → Matrix (Θ k) (Θ k) R) (k : ι) :
    Matrix (Θ k) (Θ k) R := if k = k₀ then 1 else F k

/-- Definitional expansion of `Matrix.inactiveModeMap`. -/
theorem inactiveModeMap_def {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} [∀ k, DecidableEq (Θ k)]
    {R : Type*} [Semiring R] (k₀ : ι) (F : (k : ι) → Matrix (Θ k) (Θ k) R) (k : ι) :
    inactiveModeMap k₀ F k = if k = k₀ then 1 else F k := rfl

/-- Evaluating `Matrix.inactiveModeMap k₀ F` at mode `k₀` yields `1`. -/
@[simp, grind =] theorem inactiveModeMap_same {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    [∀ k, DecidableEq (Θ k)] {R : Type*} [Semiring R] (k₀ : ι)
    (F : (k : ι) → Matrix (Θ k) (Θ k) R) : inactiveModeMap k₀ F k₀ = 1 := by
  simp [inactiveModeMap_def]

/-- Evaluating `Matrix.inactiveModeMap k₀ F` at any mode `k ≠ k₀` yields `F k`. -/
@[simp, grind =] theorem inactiveModeMap_ne {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    [∀ k, DecidableEq (Θ k)] {R : Type*} [Semiring R] (k₀ : ι)
    (F : (k : ι) → Matrix (Θ k) (Θ k) R) {k : ι} (hk : k ≠ k₀) :
    inactiveModeMap k₀ F k = F k := by simp [inactiveModeMap_def, hk]

/-- **Mode-Contracted Procrustes Reduction**: whenever `M k = (R k)ᵀ * R k` on `k ≠ k₀`,
contracting `H := modeEndo k₀ Q A - B` against `multilinearContract M H` equals the
`M k₀`-weighted Procrustes trace objective of the `inactiveModeMap k₀ R`-absorbed matricizations. -/
theorem frobeniusInner_multilinearContract_eq_weightedProcrustes {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    (k₀ : ι) (M R : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (hM : ∀ k ≠ k₀, M k = (R k)ᵀ * R k)
    (A B : ((k : ι) → Θ k) → ℝ) (Q : Matrix (Θ k₀) (Θ k₀) ℝ) :
    let R' := inactiveModeMap k₀ R
    frobeniusInner (modeEndo k₀ Q A - B) (multilinearContract M (modeEndo k₀ Q A - B)) =
      weightedProcrustesObjective (M k₀) (modeMatricize k₀ (multilinearContract R' A))
        (modeMatricize k₀ (multilinearContract R' B)) Q := by
  intro R'; let H := modeEndo k₀ Q A - B
  have hfactor : M = fun k ↦ (R' k)ᵀ * singleModeEndo k₀ (M k₀) k * R' k := funext fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [R']
    · simp [R', hk, hM k hk]
  have hcomp : multilinearContract (fun k ↦ (R' k)ᵀ * singleModeEndo k₀ (M k₀) k * R' k) H =
      multilinearContract (fun k ↦ (R' k)ᵀ) (modeEndo k₀ (M k₀) (multilinearContract R' H)) := by
    rw [modeEndo_def, multilinearContract_multilinearContract,
      multilinearContract_multilinearContract]
  have hinner : frobeniusInner H (multilinearContract M H) =
      frobeniusInner (multilinearContract R' H)
        (modeEndo k₀ (M k₀) (multilinearContract R' H)) := by
    conv_lhs => rw [hfactor, hcomp, ← frobeniusInner_multilinearContract_left]
  have hcomm : multilinearContract R' (modeEndo k₀ Q A) =
      modeEndo k₀ Q (multilinearContract R' A) := by
    rw [modeEndo_def, modeEndo_def, multilinearContract_multilinearContract,
      multilinearContract_multilinearContract]
    congr 1; funext k; by_cases hk : k = k₀
    · subst hk; simp [R']
    · simp [R', hk]
  have hRH : multilinearContract R' H =
      modeEndo k₀ Q (multilinearContract R' A) - multilinearContract R' B := by
    dsimp only [H]; rw [multilinearContract_sub, hcomm]
  rw [hinner, frobeniusInner_modeEndo_eq_trace_matricize, hRH, modeMatricize_sub,
    modeMatricize_modeEndo_self, weightedProcrustesObjective_def]

/-- **Family Cholesky Existence**: any family of positive semidefinite matrices
`M : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ` admits upper-triangular factors `R e` with
nonnegative diagonal entries and `M e = (R e)ᵀ * R e`. -/
theorem exists_isUpperTriangular_cholesky_family {E' : Type*} {r : E' → ℕ}
    (M : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ) (hM : ∀ e, (M e).PosSemidef) :
    ∃ R : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ,
      ∀ e, (R e).IsUpperTriangular ∧ (∀ i, 0 ≤ R e i i) ∧ M e = (R e)ᵀ * R e := by
  choose R hR hdiag hfac using fun e ↦ (hM e).exists_isUpperTriangular_transpose_mul_self
  exact ⟨R, fun e ↦ ⟨hR e, hdiag e, hfac e⟩⟩

/-- **Cholesky-Weighted Procrustes Reduction**: any positive semidefinite family
`M : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ` admits upper-triangular Cholesky factors
`R e` with `M e = (R e)ᵀ * R e` reducing contracting `modeEndo e₀ Q A - B` under `⨂ M` to the
`M e₀`-weighted trace of the `R`-absorbed mode-`e₀` matricizations. -/
theorem exists_cholesky_weightedProcrustesObjective {E' : Type*} [Fintype E'] [DecidableEq E']
    {r : E' → ℕ} (M : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ) (hM : ∀ e, (M e).PosSemidef)
    (e₀ : E') :
    ∃ R : (e : E') → Matrix (Fin (r e)) (Fin (r e)) ℝ,
      (∀ e, (R e).IsUpperTriangular ∧ (∀ i, 0 ≤ R e i i) ∧ M e = (R e)ᵀ * R e) ∧
      ∀ (A B : ((e : E') → Fin (r e)) → ℝ) (Q : Matrix (Fin (r e₀)) (Fin (r e₀)) ℝ),
        let R' := inactiveModeMap e₀ R
        frobeniusInner (modeEndo e₀ Q A - B) (multilinearContract M (modeEndo e₀ Q A - B)) =
          weightedProcrustesObjective (M e₀) (modeMatricize e₀ (multilinearContract R' A))
            (modeMatricize e₀ (multilinearContract R' B)) Q := by
  obtain ⟨R, hR⟩ := exists_isUpperTriangular_cholesky_family M hM
  exact ⟨R, hR, fun A B Q ↦
    frobeniusInner_multilinearContract_eq_weightedProcrustes e₀ M R (fun e _ ↦ (hR e).2.2) A B Q⟩

end CholeskyAbsorption

/-! ### 4. Rotated-Frame Matrix Conjugation -/

section RotatedFrameConjugation

/-- Modewise conjugation of `M k` by `Q k`: `k ↦ (Q k)ᵀ * M k * Q k`. -/
def rotatedModeMatrix {ι : Type*} {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (k : ι) : Matrix (Θ k) (Θ k) ℝ := (Q k)ᵀ * M k * Q k

/-- Definitional expansion of `Matrix.rotatedModeMatrix`. -/
theorem rotatedModeMatrix_def {ι : Type*} {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (k : ι) :
    rotatedModeMatrix Q M k = (Q k)ᵀ * M k * Q k := rfl

/-- Evaluation of `Matrix.rotatedModeMatrix`. -/
@[simp, grind =] theorem rotatedModeMatrix_apply {ι : Type*} {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (k : ι) :
    rotatedModeMatrix Q M k = (Q k)ᵀ * M k * Q k := rfl

/-- Symmetry preservation under rotated-frame conjugation: if `(M k).IsSymm`, then
`((Q k)ᵀ * M k * Q k).IsSymm`. -/
theorem isSymm_rotatedModeMatrix {ι : Type*} {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    {Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ} {k : ι} (hM : (M k).IsSymm) :
    (rotatedModeMatrix Q M k).IsSymm := by
  rw [rotatedModeMatrix_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness preservation under rotated-frame conjugation: if `(M k).PosSemidef`,
then `((Q k)ᵀ * M k * Q k).PosSemidef`. -/
theorem posSemidef_rotatedModeMatrix {ι : Type*} {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    {Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ} {k : ι} (hM : (M k).PosSemidef) :
    (rotatedModeMatrix Q M k).PosSemidef := by
  simpa only [rotatedModeMatrix_apply, conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same (Q k)

/-- **Rotated-Frame Multilinear Conjugation**: contracting `multilinearContract Q H` against
`multilinearContract M (multilinearContract Q H)` equals contracting `H` against
`multilinearContract (fun k ↦ (Q k)ᵀ * M k * Q k) H`. -/
theorem multilinearContract_conjugated {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ k, Fintype (Θ k)] (Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (H : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (multilinearContract Q H) (multilinearContract M (multilinearContract Q H)) =
      frobeniusInner H (multilinearContract (fun k ↦ (Q k)ᵀ * M k * Q k) H) := by
  rw [frobeniusInner_multilinearContract_left, multilinearContract_multilinearContract,
    multilinearContract_multilinearContract]

/-- Combined rotated-frame conjugation identity with preservation of symmetry and positive
semidefiniteness on every conjugated mode matrix `rotatedModeMatrix Q M k`. -/
theorem multilinearContract_conjugated_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] (Q M : (k : ι) → Matrix (Θ k) (Θ k) ℝ)
    (hM : ∀ k, (M k).PosSemidef) (H : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (multilinearContract Q H) (multilinearContract M (multilinearContract Q H)) =
        frobeniusInner H (multilinearContract (rotatedModeMatrix Q M) H) ∧
      (∀ k, (rotatedModeMatrix Q M k).IsSymm) ∧ (∀ k, (rotatedModeMatrix Q M k).PosSemidef) :=
  ⟨multilinearContract_conjugated Q M H,
    fun k ↦ isSymm_rotatedModeMatrix (by
      simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using (hM k).isHermitian.eq),
    fun k ↦ posSemidef_rotatedModeMatrix (hM k)⟩

end RotatedFrameConjugation

end Matrix

namespace TreeTensorNetwork

open scoped Matrix

section TTNCholeskyBridge
/-- **TTN Node Core Cholesky-Procrustes Reduction**: for any node `q` with positive semidefinite
incident bond-message matrices `M` and parent edge `e₀`, Cholesky factors `R e` reduce the
`(1_phys ⊗ ⨂ M)` quadratic residual of `Matrix.modeEndo (some e₀) Q A - B` on
`NodeAxis T ext n rank q` to `Matrix.weightedProcrustesObjective (M e₀)` of the absorbed
matricizations. -/
theorem TreeTensor.exists_cholesky_weightedProcrustes_coreTensor {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] (ext : Finset V) (n : ext → ℕ)
    (rank : T.edgeSet → ℕ) (q : V)
    (M : (e : T.incidenceSet q) → Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) ℝ)
    (hM : ∀ e, (M e).PosSemidef) (e₀ : T.incidenceSet q) :
    ∃ R : (e : T.incidenceSet q) → Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) ℝ,
      (∀ e, (R e).IsUpperTriangular ∧ (∀ i, 0 ≤ R e i i) ∧ M e = (R e)ᵀ * R e) ∧
      ∀ (A B : ((k : Option (T.incidenceSet q)) → NodeAxis T ext n rank q k) → ℝ)
        (Q : Matrix (Fin (rank ⟨e₀.1, e₀.2.1⟩)) (Fin (rank ⟨e₀.1, e₀.2.1⟩)) ℝ),
        let M_opt : (k : Option (T.incidenceSet q)) →
            Matrix (NodeAxis T ext n rank q k) (NodeAxis T ext n rank q k) ℝ :=
          fun k ↦ match k with | none => 1 | some e => M e
        let R_opt : (k : Option (T.incidenceSet q)) →
            Matrix (NodeAxis T ext n rank q k) (NodeAxis T ext n rank q k) ℝ :=
          fun k ↦ match k with | none => 1 | some e => R e
        let R' := Matrix.inactiveModeMap (some e₀) R_opt
        Matrix.frobeniusInner (Matrix.modeEndo (some e₀) Q A - B)
            (Matrix.multilinearContract M_opt (Matrix.modeEndo (some e₀) Q A - B)) =
          Matrix.weightedProcrustesObjective (M e₀)
            (Matrix.modeMatricize (some e₀) (Matrix.multilinearContract R' A))
            (Matrix.modeMatricize (some e₀) (Matrix.multilinearContract R' B)) Q := by
  obtain ⟨R, hR⟩ := Matrix.exists_isUpperTriangular_cholesky_family M hM
  refine ⟨R, hR, fun A B Q ↦ ?_⟩
  let M_opt : (k : Option (T.incidenceSet q)) →
      Matrix (NodeAxis T ext n rank q k) (NodeAxis T ext n rank q k) ℝ :=
    fun k ↦ match k with | none => 1 | some e => M e
  let R_opt : (k : Option (T.incidenceSet q)) →
      Matrix (NodeAxis T ext n rank q k) (NodeAxis T ext n rank q k) ℝ :=
    fun k ↦ match k with | none => 1 | some e => R e
  refine Matrix.frobeniusInner_multilinearContract_eq_weightedProcrustes (some e₀) M_opt R_opt
    (fun k _ ↦ ?_) A B Q
  cases k with
  | none => simp only [M_opt, R_opt, Matrix.transpose_one, Matrix.mul_one]
  | some e => exact (hR e).2.2
end TTNCholeskyBridge

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses
/-- Uniform Givens rotation edge gauge `fun _ ↦ Matrix.givensFinTwo` on
`SimpleGraph.quartetTree`. -/
noncomputable def quartetGivensGauge :
    SimpleGraph.quartetTree.edgeSet → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.givensFinTwo

/-- Definitional expansion of `TreeTensorNetwork.quartetGivensGauge`. -/
theorem quartetGivensGauge_def :
    quartetGivensGauge = fun _ : SimpleGraph.quartetTree.edgeSet ↦ Matrix.givensFinTwo := rfl

/-- Applying `quartetGivensGauge` preserves `quartetWitness.eval` identically. -/
theorem eval_quartetWitness_givens :
    (quartetWitness.orthogonalGauge quartetGivensGauge).eval = quartetWitness.eval :=
  quartetWitness.eval_orthogonalGauge_eq SimpleGraph.isTree_quartetTree quartetGivensGauge
    (fun _ ↦ Matrix.isOrthonormalCols_givensFinTwo)

/-- Applying `quartetGivensGauge` preserves the Frobenius norm of every core tensor of
`quartetWitness`. -/
theorem frobeniusNorm_coreTensor_quartetWitness_givens (q : Fin 6) :
    Matrix.frobeniusNorm ((quartetWitness.orthogonalGauge quartetGivensGauge).coreTensor q) =
      Matrix.frobeniusNorm (quartetWitness.coreTensor q) :=
  quartetWitness.frobeniusNorm_coreTensor_orthogonalGauge quartetGivensGauge
    (fun _ ↦ Matrix.isOrthonormalCols_givensFinTwo) q

/-- Non-triviality witness: at leaf `3`, `quartetGivensGauge` strictly alters the core entry from
`1` to `-1/5` while preserving `eval` and core Frobenius norms. -/
theorem core_quartetWitness_givens_ne :
    let p0 : NodePhys quartetExt (fun _ ↦ 2) 3 := (nodePhysEquivOfMem (by decide)).symm 0
    let β0 : (e : SimpleGraph.quartetTree.incidenceSet 3) → Fin 2 := fun _ ↦ 0
    (quartetWitness.orthogonalGauge quartetGivensGauge).core 3 p0 β0 = -(1 : ℝ) / 5 ∧
      (quartetWitness.orthogonalGauge quartetGivensGauge).core 3 p0 β0 ≠
        quartetWitness.core 3 p0 β0 := by
  intro p0 β0
  let e03 : SimpleGraph.quartetTree.incidenceSet 3 :=
    ⟨s(0, 3), quartetTree_adj_03, Sym2.mem_mk_right 0 3⟩
  have huniq : ∀ e : SimpleGraph.quartetTree.incidenceSet 3, e = e03 := fun e ↦ Subtype.ext <|
    (incidentEdge_otherVertex 3 e).symm.trans (by
      rw [incidentEdge_val, (by decide : ∀ y : Fin 6, SimpleGraph.quartetTree.Adj 3 y → y = 0)
        (otherVertex 3 e).1 (otherVertex 3 e).2]; exact Sym2.eq_swap)
  have _ : Unique (SimpleGraph.quartetTree.incidenceSet 3) := ⟨⟨e03⟩, huniq⟩
  let βEquiv : ((e : SimpleGraph.quartetTree.incidenceSet 3) → Fin 2) ≃ Fin 2 :=
    ⟨fun θ ↦ θ e03, fun γ _ ↦ γ, fun θ ↦ funext fun e ↦ congrArg θ (huniq e).symm, fun _ ↦ rfl⟩
  have hcore_one : ∀ θ : (e : SimpleGraph.quartetTree.incidenceSet 3) → Fin 2,
      quartetWitness.core 3 p0 θ = 1 := fun θ ↦ by
    have h3 : (3 : Fin 6) ∈ quartetExt := by decide
    have hq : quartetWitness = TreeTensor.ofExtInt quartetExtCore quartetIntCore := rfl
    rw [hq, TreeTensor.core_ofExtInt_of_mem _ _ h3]; rfl
  have hgauged :
      (quartetWitness.orthogonalGauge quartetGivensGauge).core 3 p0 β0 = -(1 : ℝ) / 5 := by
    rw [TreeTensor.orthogonalGauge_core, Matrix.multilinearContract_apply, ← βEquiv.symm.sum_comp]
    simp_rw [Fintype.prod_unique, hcore_one, mul_one, βEquiv, Equiv.coe_fn_symm_mk,
      quartetGivensGauge, Fin.sum_univ_two, Matrix.givensFinTwo_def]
    simp [β0]; norm_num
  exact ⟨hgauged, by rw [hgauged, hcore_one β0]; norm_num⟩
end Witnesses

section ProcrustesWitness
/-- Non-identity `2 × 2` test matrix `diagonal ![2, 1]` for Procrustes optimality witness. -/
def procrustesWitnessX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

/-- Definitional expansion of `TreeTensorNetwork.procrustesWitnessX`. -/
theorem procrustesWitnessX_def : procrustesWitnessX = Matrix.diagonal ![2, 1] := rfl

/-- Rotated scaled target matrix `givensFinTwo * diagonal ![3, 2]` for Procrustes optimality
witness. -/
noncomputable def procrustesWitnessZ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.givensFinTwo * Matrix.diagonal ![3, 2]

/-- Definitional expansion of `TreeTensorNetwork.procrustesWitnessZ`. -/
theorem procrustesWitnessZ_def :
    procrustesWitnessZ = Matrix.givensFinTwo * Matrix.diagonal ![3, 2] := rfl

open scoped Matrix.Norms.Frobenius in
/-- **Concrete Procrustes Optimality Witness on `Fin 2`**: `Matrix.givensFinTwo` minimizes
`Q ↦ ‖Q * X - Z‖ ^ 2` over orthogonal `2 × 2` matrices with minimum `2`. -/
theorem isLeast_procrustes_witness_fin_two :
    IsLeast ((fun Q ↦ ‖Q * procrustesWitnessX - procrustesWitnessZ‖ ^ 2) ''
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Qᵀ * Q = 1}) 2 ∧
      ‖Matrix.givensFinTwo * procrustesWitnessX - procrustesWitnessZ‖ ^ 2 = 2 := by
  have hSVD : procrustesWitnessZ * procrustesWitnessXᵀ =
      Matrix.givensFinTwo * Matrix.diagonal ![6, 2] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [procrustesWitnessX_def, procrustesWitnessZ_def, Matrix.diagonal_transpose,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hmin := Matrix.procrustes_svd_minimizer
    (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo)
    (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1)
    (fun i ↦ by fin_cases i <;> norm_num) hSVD
  simp only [Matrix.transpose_one, Matrix.mul_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmin
  have hX_sq : ‖procrustesWitnessX‖ ^ 2 = 5 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, procrustesWitnessX_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two]; norm_num
  have hZ_sq : ‖procrustesWitnessZ‖ ^ 2 = 13 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, procrustesWitnessZ_def,
      Matrix.transpose_mul, Matrix.mul_assoc ((Matrix.diagonal ![3, 2])ᵀ) Matrix.givensFinTwoᵀ,
      ← Matrix.mul_assoc Matrix.givensFinTwoᵀ Matrix.givensFinTwo,
      Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo, Matrix.one_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two]; norm_num
  have hval : ‖Matrix.givensFinTwo * procrustesWitnessX - procrustesWitnessZ‖ ^ 2 = 2 := by
    linarith [hmin.2.1]
  refine ⟨⟨⟨Matrix.givensFinTwo,
    Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo, hval⟩, ?_⟩, hval⟩
  rintro _ ⟨Q, hQ, rfl⟩; exact hval ▸ hmin.2.2 Q hQ

open scoped Matrix.Norms.Frobenius in
/-- Strict suboptimality of `1` relative to `Matrix.givensFinTwo` on the `Fin 2` Procrustes
witness: `‖givensFinTwo * X - Z‖ ^ 2 < ‖1 * X - Z‖ ^ 2`. -/
theorem procrustes_witness_givens_lt_one :
    ‖Matrix.givensFinTwo * procrustesWitnessX - procrustesWitnessZ‖ ^ 2 <
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * procrustesWitnessX - procrustesWitnessZ‖ ^ 2 := by
  have hval := isLeast_procrustes_witness_fin_two.2
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * procrustesWitnessX - procrustesWitnessZ‖ ^ 2 =
      42 / 5 := by
    rw [← Matrix.weightedProcrustesObjective_one_eq_frobenius_sq,
      Matrix.weightedProcrustesObjective_one_eq procrustesWitnessX procrustesWitnessZ (by simp),
      Matrix.transpose_one, Matrix.one_mul, procrustesWitnessX_def, procrustesWitnessZ_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two, Matrix.transpose_mul,
      Matrix.mul_assoc ((Matrix.diagonal ![3, 2])ᵀ) Matrix.givensFinTwoᵀ,
      ← Matrix.mul_assoc Matrix.givensFinTwoᵀ Matrix.givensFinTwo,
      Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo, Matrix.one_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two, Matrix.mul_assoc Matrix.givensFinTwo, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, Matrix.givensFinTwo_def, Fin.sum_univ_two]; norm_num
  linarith

end ProcrustesWitness

end TreeTensorNetwork
