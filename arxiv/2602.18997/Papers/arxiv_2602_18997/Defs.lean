module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danil Akhtiamov, Reza Ghane, Omead
   Pooladzandi, Babak Hassibi, "Implicit Bias and Convergence of Matrix Stochastic Mirror
   Descent", arXiv:2602.18997 (v2), https://arxiv.org/abs/2602.18997. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definitions and Assumptions for Matrix Stochastic Mirror Descent

Core definitions, canonical carrier bridges, standing assumptions, KKT optimality predicates, and
the singular value soft-thresholding operator for *Implicit Bias and Convergence of Matrix
Stochastic Mirror Descent* (`arXiv:2602.18997v2`).

## Main declarations

- **Linear constraint system & objectives**: `LinearConstraintSystem`,
  `LinearConstraintSystem.IsOverparameterized`, `LinearConstraintSystem.IsFeasible`,
  `LinearConstraintSystem.matrixRep`, `LinearConstraintSystem.rowMatrix`, `trainingObjective`,
  `batchLoss`.
- **Matrix Stochastic Mirror Descent**: `IsMatrixSMDStep`, `IsMatrixSMDTrajectory`.
- **Matrix convexity & Bregman divergence bridges**: `strongConvexOn_matrix_iff_trace`,
  `convexOn_matrix_iff_trace`, `bregmanDivergence_matrix_eq_trace`,
  `schattenNorm_rpow_eq_sum_min`.
- **Standing assumptions, KKT optimality & sublevel constants**: `LossAssumptions`,
  `Assumptions1To4`, `Assumptions1To5`, `Assumptions1To6`, `IsKKTPoint`, `bregmanSublevel`,
  `bregmanRatioConstant`.
- **Singular value soft-thresholding & baselines**: `singularValueSoftThreshold`,
  `entryProjection`, `svtStep`, `softImputeStep`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section II-A (`L96–100`): `LinearConstraintSystem`, `LinearConstraintSystem.matrixRep`.
  - Section II-B (`L128–141`): `trainingObjective`, `batchLoss`,
    `IsMatrixSMDStep`, `IsMatrixSMDTrajectory`.
  - Section II-C (`L147–170`): `strongConvexOn_matrix_iff_trace`, `convexOn_matrix_iff_trace`,
    `bregmanDivergence_matrix_eq_trace`, `schattenNorm_rpow_eq_sum_min`.
  - Section III (`L179–219`): `LossAssumptions`,
    `Assumptions1To4`, `Assumptions1To5`, `Assumptions1To6`, `IsKKTPoint`, `bregmanSublevel`,
    `bregmanRatioConstant`.
  - Section IV-A (`L430–450`): `singularValueSoftThreshold`, `entryProjection`, `svtStep`,
    `softImputeStep`.

## Formalization Notes

See `README.md#formalization-notes` for paper-level statement and proof-step notes.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2602_18997

/-! ### Linear Constraint Systems and Training Objectives -/

/-- A linear constraint system `𝒜(W) = b` on real `d × k` matrices with `p` linear equations,
represented by `p` constraint matrices `a_0, …, a_{p-1} ∈ ℝ^{d × k}` paired via the Frobenius
inner product `𝒜(W)_i = ⟪a_i, W⟫_ℝ = Tr(a_iᵀ W)`. -/
@[ext]
structure LinearConstraintSystem (d k p : ℕ) where
  /-- The `i`-th constraint matrix `a_i ∈ ℝ^{d × k}`. -/
  row : Fin p → Matrix (Fin d) (Fin k) ℝ
  /-- The target right-hand side vector `b ∈ ℝ^p`. -/
  rhs : Fin p → ℝ

namespace LinearConstraintSystem

/-- Evaluation of the linear constraint operator `𝒜 : ℝ^{d × k} → ℝ^p` at `W`, with `i`-th
coordinate `⟪S.row i, W⟫_ℝ`. -/
def op {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) : Fin p → ℝ :=
  fun i ↦ ⟪S.row i, W⟫_ℝ

theorem op_def {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    S.op W = fun i ↦ ⟪S.row i, W⟫_ℝ := by rfl

@[simp, grind =]
theorem op_apply {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin p) :
    S.op W i = ⟪S.row i, W⟫_ℝ := by rfl

theorem op_eq_trace {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin p) :
    S.op W i = ((S.row i)ᵀ * W).trace := by
  rw [op_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `S.op` as an `ℝ`-linear map `Matrix (Fin d) (Fin k) ℝ →ₗ[ℝ] (Fin p → ℝ)`. -/
def linearMap {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    Matrix (Fin d) (Fin k) ℝ →ₗ[ℝ] (Fin p → ℝ) where
  toFun := S.op
  map_add' U V := by
    ext i
    rw [Pi.add_apply, op_apply, op_apply, op_apply, inner_add_right]
  map_smul' c U := by
    ext i
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, op_apply, op_apply,
      real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

@[simp, grind =]
theorem linearMap_apply {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    S.linearMap W = S.op W := by rfl

/-- Overparameterized regime: the number of parameters `d * k` strictly exceeds the number of
linear constraints `p`. -/
def IsOverparameterized {d k p : ℕ} (_S : LinearConstraintSystem d k p) : Prop :=
  p < d * k

theorem isOverparameterized_def {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    S.IsOverparameterized = (p < d * k) := by rfl

@[simp, grind =]
theorem isOverparameterized_iff {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    S.IsOverparameterized ↔ p < d * k := Iff.rfl

/-- Interpolation predicate `𝒜(W) = b`. -/
def IsFeasible {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  S.op W = S.rhs

theorem isFeasible_def {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    S.IsFeasible W = (S.op W = S.rhs) := by rfl

@[simp, grind =]
theorem isFeasible_iff {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {W : Matrix (Fin d) (Fin k) ℝ} :
    S.IsFeasible W ↔ S.op W = S.rhs := Iff.rfl

/-- Matrix representation `A ∈ ℝ^{p × (k × d)}` of `𝒜` with respect to column-major
vectorization `Matrix.vec`, so that `(A *ᵥ W.vec) i = 𝒜(W)_i`. -/
def matrixRep {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    Matrix (Fin p) (Fin k × Fin d) ℝ :=
  Matrix.of fun i jk ↦ S.row i jk.2 jk.1

theorem matrixRep_def {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    S.matrixRep = Matrix.of fun i jk ↦ S.row i jk.2 jk.1 := by rfl

@[simp, grind =]
theorem matrixRep_apply {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (i : Fin p) (jk : Fin k × Fin d) :
    S.matrixRep i jk = S.row i jk.2 jk.1 := by rfl

/-- Matrix representation `A_row ∈ ℝ^{p × (d × k)}` of `𝒜` with respect to row-major
vectorization `(i, j) ↦ W i j`. -/
def rowMatrix {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    Matrix (Fin p) (Fin d × Fin k) ℝ :=
  Matrix.of fun i ij ↦ S.row i ij.1 ij.2

theorem rowMatrix_def {d k p : ℕ} (S : LinearConstraintSystem d k p) :
    S.rowMatrix = Matrix.of fun i ij ↦ S.row i ij.1 ij.2 := by rfl

@[simp, grind =]
theorem rowMatrix_apply {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (i : Fin p) (ij : Fin d × Fin k) :
    S.rowMatrix i ij = S.row i ij.1 ij.2 := by rfl

/-- Vectorization identity `A *ᵥ W.vec = 𝒜(W)`. -/
theorem matrixRep_mulVec_vec {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    S.matrixRep *ᵥ W.vec = S.op W := by
  ext i
  simp only [Matrix.mulVec, dotProduct, matrixRep_apply, Matrix.vec,
    op_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Fintype.sum_prod_type_right]

/-- Adjoint matrix-vector identity: `⟪∑ i, μ i • S.row i, W⟫_ℝ = ∑ i, μ i * 𝒜(W)_i`. -/
theorem inner_sum_smul_row {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (μ : Fin p → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    ⟪∑ i : Fin p, μ i • S.row i, W⟫_ℝ = ∑ i : Fin p, μ i * S.op W i := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.frobenius_inner_smul_left, conj_trivial, op_apply]

end LinearConstraintSystem

/-- Full empirical training objective
`ℒ(W) = (1 / p) ∑_{i=1}^p ℓ_i(𝒜(W)_i - b_i)`. -/
def trainingObjective {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (1 / (p : ℝ)) * ∑ i : Fin p, ℓ i (S.op W i - S.rhs i)

theorem trainingObjective_def {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    trainingObjective S ℓ W =
      (1 / (p : ℝ)) * ∑ i : Fin p, ℓ i (S.op W i - S.rhs i) := by rfl

@[simp, grind =]
theorem trainingObjective_apply {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    trainingObjective S ℓ W =
      (1 / (p : ℝ)) * ∑ i : Fin p, ℓ i (S.op W i - S.rhs i) := by rfl

/-- Mini-batch empirical loss on a batch of `B` indices `batch : Fin B → Fin p`:
`ℒ_t(W) = (1 / B) ∑_{j=1}^B ℓ_{i_j}(𝒜(W)_{i_j} - b_{i_j})`. -/
def batchLoss {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (batch : Fin B → Fin p)
    (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (1 / (B : ℝ)) * ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j))

theorem batchLoss_def {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (batch : Fin B → Fin p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    batchLoss S ℓ batch W =
      (1 / (B : ℝ)) * ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j)) := by rfl

@[simp, grind =]
theorem batchLoss_apply {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    (ℓ : Fin p → ℝ → ℝ) (batch : Fin B → Fin p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    batchLoss S ℓ batch W =
      (1 / (B : ℝ)) * ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j)) := by rfl

/-! ### Matrix Stochastic Mirror Descent Dynamics -/

/-- One step of Matrix Stochastic Mirror Descent with potential `ψ`, step size `η`, and batch
loss `ℒ_t`: `∇ψ(W_next) = ∇ψ(W_prev) - η ∇ℒ_t(W_prev)`. -/
def IsMatrixSMDStep {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (η : ℝ)
    (ℒ_t : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_prev W_next : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  gradient ψ W_next = gradient ψ W_prev - η • gradient ℒ_t W_prev

theorem isMatrixSMDStep_def {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (η : ℝ)
    (ℒ_t : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_prev W_next : Matrix (Fin d) (Fin k) ℝ) :
    IsMatrixSMDStep ψ η ℒ_t W_prev W_next =
      (gradient ψ W_next = gradient ψ W_prev - η • gradient ℒ_t W_prev) := by rfl

@[simp, grind =]
theorem isMatrixSMDStep_iff {d k : ℕ} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {η : ℝ}
    {ℒ_t : Matrix (Fin d) (Fin k) ℝ → ℝ}
    {W_prev W_next : Matrix (Fin d) (Fin k) ℝ} :
    IsMatrixSMDStep ψ η ℒ_t W_prev W_next ↔
      gradient ψ W_next = gradient ψ W_prev - η • gradient ℒ_t W_prev := Iff.rfl

/-- A sequence of matrices `W : ℕ → Matrix (Fin d) (Fin k) ℝ` is a Matrix SMD trajectory
starting from `W₀` with batch losses `ℒ_seq : ℕ → Matrix (Fin d) (Fin k) ℝ → ℝ` if `W 0 = W₀`
and `IsMatrixSMDStep ψ η (ℒ_seq t) (W t) (W (t + 1))` holds for every `t : ℕ`. -/
def IsMatrixSMDTrajectory {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (η : ℝ)
    (ℒ_seq : ℕ → Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) (W : ℕ → Matrix (Fin d) (Fin k) ℝ) : Prop :=
  W 0 = W₀ ∧ ∀ t : ℕ, IsMatrixSMDStep ψ η (ℒ_seq t) (W t) (W (t + 1))

theorem isMatrixSMDTrajectory_def {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (η : ℝ)
    (ℒ_seq : ℕ → Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) (W : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    IsMatrixSMDTrajectory ψ η ℒ_seq W₀ W =
      (W 0 = W₀ ∧ ∀ t : ℕ, IsMatrixSMDStep ψ η (ℒ_seq t) (W t) (W (t + 1))) := by rfl

@[simp, grind =]
theorem isMatrixSMDTrajectory_iff {d k : ℕ} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {η : ℝ}
    {ℒ_seq : ℕ → Matrix (Fin d) (Fin k) ℝ → ℝ}
    {W₀ : Matrix (Fin d) (Fin k) ℝ} {W : ℕ → Matrix (Fin d) (Fin k) ℝ} :
    IsMatrixSMDTrajectory ψ η ℒ_seq W₀ W ↔
      W 0 = W₀ ∧ ∀ t : ℕ, IsMatrixSMDStep ψ η (ℒ_seq t) (W t) (W (t + 1)) := Iff.rfl

/-! ### Matrix Convexity, Bregman Divergence, and Schatten Norm Bridges -/

private lemma frobenius_module_eq_frobeniusNormedSpace {d k : ℕ} :
    (@NormedSpace.toModule ℝ (Matrix (Fin d) (Fin k) ℝ) _
      Matrix.frobeniusSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace) =
      Matrix.frobeniusNormedSpace.toModule := by
  refine Module.ext (funext fun r ↦ funext fun A ↦ ?_)
  apply ext_inner_left ℝ
  intro B
  rw [real_inner_comm]
  exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
    ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm)

private lemma hasFDerivAt_frobenius {d k : ℕ}
    {f : Matrix (Fin d) (Fin k) ℝ → ℝ} {V : Matrix (Fin d) (Fin k) ℝ}
    (hf : DifferentiableAt ℝ f V) :
    @HasFDerivAt ℝ _ (Matrix (Fin d) (Fin k) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _
      f (@fderiv ℝ _ (Matrix (Fin d) (Fin k) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
        Matrix.frobeniusNormedSpace.toModule
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f V) V := by
  have hV : @DifferentiableAt ℝ _ (Matrix (Fin d) (Fin k) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f V := by
    convert hf; ext; rfl
  exact hV.hasFDerivAt

private lemma fderiv_frobenius_eq_trace_gradient {d k : ℕ}
    (f : Matrix (Fin d) (Fin k) ℝ → ℝ) (V H : Matrix (Fin d) (Fin k) ℝ) :
    (@fderiv ℝ _ (Matrix (Fin d) (Fin k) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f V) H =
      ((gradient f V)ᵀ * H).trace := by
  have hdual : ⟪gradient f V, H⟫_ℝ =
      (@fderiv ℝ _ (Matrix (Fin d) (Fin k) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
        Matrix.frobeniusNormedSpace.toModule
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f V) H := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    congr 2 <;> exact frobenius_module_eq_frobeniusNormedSpace
  rw [← hdual, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Equivalence between Mathlib's `StrongConvexOn Set.univ μ f` (under the Frobenius norm) and
the paper's trace-gradient inequality
`f V ≥ f U + Tr(∇f(U)ᵀ (V - U)) + (μ / 2) ‖U - V‖_F^2`. -/
theorem strongConvexOn_matrix_iff_trace {d k : ℕ} {μ : ℝ}
    {f : Matrix (Fin d) (Fin k) ℝ → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ U V : Matrix (Fin d) (Fin k) ℝ,
        f U + ((gradient f U)ᵀ * (V - U)).trace + (μ / 2) * ‖U - V‖ ^ 2 ≤ f V := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun U _ ↦ (hasFDerivAt_frobenius (hf U)).hasFDerivWithinAt)]
  simp only [mem_univ, forall_const]
  refine ⟨fun h U V ↦ ?_, fun h V U ↦ ?_⟩
  · have hVU := h V U
    rwa [fderiv_frobenius_eq_trace_gradient f U (V - U), norm_sub_rev] at hVU
  · have hUV := h U V
    rwa [fderiv_frobenius_eq_trace_gradient f U (V - U), norm_sub_rev]

/-- Equivalence between `ConvexOn ℝ Set.univ f` and the trace tangent inequality
`f V ≥ f U + Tr(∇f(U)ᵀ (V - U))`. -/
theorem convexOn_matrix_iff_trace {d k : ℕ}
    {f : Matrix (Fin d) (Fin k) ℝ → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔
      ∀ U V : Matrix (Fin d) (Fin k) ℝ,
        f U + ((gradient f U)ᵀ * (V - U)).trace ≤ f V := by
  simpa [← strongConvexOn_zero] using
    strongConvexOn_matrix_iff_trace (μ := 0) hf

/-- The canonical `bregmanDivergence ψ U V` on `Matrix (Fin d) (Fin k) ℝ` equals the paper's
trace formula `ψ(U) - ψ(V) - Tr(∇ψ(V)ᵀ (U - V))` whenever `ψ` is differentiable at `V`. -/
theorem bregmanDivergence_matrix_eq_trace {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {V : Matrix (Fin d) (Fin k) ℝ}
    (hψ : DifferentiableAt ℝ ψ V) (U : Matrix (Fin d) (Fin k) ℝ) :
    bregmanDivergence ψ U V =
      ψ U - ψ V - ((gradient ψ V)ᵀ * (U - V)).trace := by
  rw [(hasFDerivAt_frobenius hψ).bregmanDivergence_eq U,
    fderiv_frobenius_eq_trace_gradient ψ V (U - V)]

/-- The `p`-th power of `Matrix.schattenNorm p W` for `p > 0` equals the sum over the leading
`min d k` singular values `∑ i : Fin (min d k), σ_i(W)^p`. -/
theorem schattenNorm_rpow_eq_sum_min {d k : ℕ} {p : ℝ} (hp : 0 < p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix.schattenNorm p W ^ p =
      ∑ i : Fin (min d k), (W.toEuclideanLin.singularValues i) ^ p := by
  rw [Matrix.schattenNorm_def, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (W.toEuclideanLin.singularValues_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  have hzero : ∀ j : Fin (Fintype.card (Fin k)), min d k ≤ j.val →
      (W.toEuclideanLin.singularValues j) ^ p = 0 := by
    intro j hj
    have hjk : j.val < k := by simpa using j.isLt
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ j.val := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      omega
    rw [← LinearMap.singularValues_adjoint,
      (LinearMap.adjoint W.toEuclideanLin).singularValues_of_finrank_le (i := j.val) hrank,
      Real.zero_rpow hp.ne']
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (Fintype.card (Fin k)) ↦
      j.val < min d k) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min d k) → ℕ) h))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (by
          rw [Fintype.card_fin]; exact Nat.min_le_right d k)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact hzero j hj

/-! ### Standing Assumptions, KKT Conditions, and Sublevel Quantities -/

/-- Assumption 2 on each component loss `ℓ_i : ℝ → ℝ`: nonnegative, `ℓ_i(0) = 0`, differentiable
everywhere with derivative continuous at `0`, and `μ`-strongly convex (`μ > 0`). -/
structure LossAssumptions {p : ℕ} (ℓ : Fin p → ℝ → ℝ) (μ : ℝ) : Prop where
  /-- Strong convexity modulus `μ` is strictly positive. -/
  mu_pos : 0 < μ
  /-- Each component loss is nonnegative. -/
  nonneg : ∀ i x, 0 ≤ ℓ i x
  /-- Each component loss vanishes at `0`. -/
  zero_at_zero : ∀ i, ℓ i 0 = 0
  /-- Each component loss is differentiable everywhere. -/
  differentiable : ∀ i, Differentiable ℝ (ℓ i)
  /-- The derivative of each component loss is continuous at `0`. -/
  continuousAt_deriv_zero : ∀ i, ContinuousAt (deriv (ℓ i)) 0
  /-- Each component loss is `μ`-strongly convex on `ℝ`. -/
  strongConvex : ∀ i, StrongConvexOn Set.univ μ (ℓ i)

/-- Assumptions 1–4 from the paper, together with feasibility of `S.op W = S.rhs` and step-size
convexity `ConvexOn ℝ Set.univ (ψ - η • ℒ_t)` for every batch realization `ℒ_t` in the support
of the batch law. -/
structure Assumptions1To4 {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (ℓ : Fin p → ℝ → ℝ)
    (ν μ η : ℝ) : Prop where
  /-- Strong convexity modulus `ν` of `ψ` is strictly positive. -/
  nu_pos : 0 < ν
  /-- `ψ` is Fréchet differentiable everywhere. -/
  psi_differentiable : Differentiable ℝ ψ
  /-- `ψ` is `ν`-strongly convex with respect to the Frobenius norm. -/
  psi_strongConvex : StrongConvexOn Set.univ ν ψ
  /-- Component losses satisfy Assumption 2 with modulus `μ > 0`. -/
  loss : LossAssumptions ℓ μ
  /-- The linear system `𝒜(W) = b` admits at least one solution. -/
  feasible : ∃ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W
  /-- Learning rate `η` is strictly positive. -/
  eta_pos : 0 < η
  /-- For every batch `batch : Fin B → Fin p` (`B ≥ 1`), `ψ - η • batchLoss S ℓ batch` is
  convex. -/
  step_convex : ∀ {B : ℕ}, 0 < B → ∀ batch : Fin B → Fin p,
    ConvexOn ℝ Set.univ (fun W ↦ ψ W - η * batchLoss S ℓ batch W)

/-- Assumptions 1–5: adds Assumption 5 (`σ_p(A) > 0`, i.e.,
`0 < S.matrixRep.toEuclideanLin.singularValues (p - 1)` with `0 < p`). -/
structure Assumptions1To5 {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (ℓ : Fin p → ℝ → ℝ)
    (ν μ η : ℝ) : Prop extends Assumptions1To4 S ψ ℓ ν μ η where
  /-- Number of constraints `p` is positive. -/
  p_pos : 0 < p
  /-- The `p`-th singular value of `A` is strictly positive (`σ_p(A) > 0`). -/
  sigma_p_pos : 0 < S.matrixRep.toEuclideanLin.singularValues (p - 1)

/-- The Bregman sublevel set `ℬ = {W : D_ψ(W_*, W) ≤ D_ψ(W_*, W₀)}`. -/
def bregmanSublevel {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_star W₀ : Matrix (Fin d) (Fin k) ℝ) : Set (Matrix (Fin d) (Fin k) ℝ) :=
  {W | bregmanDivergence ψ W_star W ≤ bregmanDivergence ψ W_star W₀}

theorem bregmanSublevel_def {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_star W₀ : Matrix (Fin d) (Fin k) ℝ) :
    bregmanSublevel ψ W_star W₀ =
      {W | bregmanDivergence ψ W_star W ≤ bregmanDivergence ψ W_star W₀} := by rfl

@[simp, grind =]
theorem mem_bregmanSublevel_iff {d k : ℕ} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ}
    {W_star W₀ W : Matrix (Fin d) (Fin k) ℝ} :
    W ∈ bregmanSublevel ψ W_star W₀ ↔
      bregmanDivergence ψ W_star W ≤ bregmanDivergence ψ W_star W₀ := Iff.rfl

/-- Assumptions 1–6: adds Assumption 6 (`ψ` is `C²` on `ℬ` and its Hessian quadratic form
`⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ` is bounded by `C * ‖H‖_F^2` for all `W ∈ ℬ` and `H`). -/
structure Assumptions1To6 {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (ℓ : Fin p → ℝ → ℝ)
    (W₀ W_star : Matrix (Fin d) (Fin k) ℝ)
    (ν μ η C : ℝ) : Prop extends Assumptions1To5 S ψ ℓ ν μ η where
  /-- `W_star` is feasible (`𝒜(W_*) = b`) and minimizes `W ↦ D_ψ(W, W₀)` over feasible matrices. -/
  w_star_min : S.IsFeasible W_star ∧
    ∀ W, S.IsFeasible W → bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀
  /-- `ψ` is twice continuously differentiable at every matrix in `ℬ`. -/
  psi_contDiffAt : ∀ W ∈ bregmanSublevel ψ W_star W₀, ContDiffAt ℝ 2 ψ W
  /-- Hessian operator norm bound `C > 0`. -/
  hessian_bound_pos : 0 < C
  /-- `⟪H, ∇²ψ(W) H⟫_ℝ ≤ C * ‖H‖_F^2` for all `W ∈ ℬ` and `H ∈ ℝ^{d × k}` (implied by
  `‖∇²ψ(W)‖_{op} ≤ C`). -/
  hessian_bound : ∀ W ∈ bregmanSublevel ψ W_star W₀, ∀ H : Matrix (Fin d) (Fin k) ℝ,
    ⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ ≤ C * ‖H‖ ^ 2

/-- The Bregman ratio constant `L := sup_{U ≠ V ∈ ℬ} D_ψ(U, V) / ‖U - V‖_F^2` on `ℬ`
(equal to `0` when `ℬ` is a subsingleton, i.e., `W₀ = W_*`). -/
def bregmanRatioConstant {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_star W₀ : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ U ∈ bregmanSublevel ψ W_star W₀, ∃ V ∈ bregmanSublevel ψ W_star W₀,
    U ≠ V ∧ r = bregmanDivergence ψ U V / ‖U - V‖ ^ 2}

theorem bregmanRatioConstant_def {d k : ℕ} (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W_star W₀ : Matrix (Fin d) (Fin k) ℝ) :
    bregmanRatioConstant ψ W_star W₀ =
      sSup {r : ℝ | ∃ U ∈ bregmanSublevel ψ W_star W₀, ∃ V ∈ bregmanSublevel ψ W_star W₀,
        U ≠ V ∧ r = bregmanDivergence ψ U V / ‖U - V‖ ^ 2} := by rfl

/-- KKT optimality conditions for `min_{𝒜(W) = b} D_ψ(W, W₀)`:
`𝒜(W) = b` and `∇ψ(W) - ∇ψ(W₀) = ∑_{i=1}^p λ_i a_i` (i.e., `vec(∇ψ(W) - ∇ψ(W₀)) = Aᵀ λ`). -/
def IsKKTPoint {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W₀ W : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  S.IsFeasible W ∧ ∃ lam : Fin p → ℝ,
    gradient ψ W - gradient ψ W₀ = ∑ i : Fin p, lam i • S.row i

theorem isKKTPoint_def {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ)
    (W₀ W : Matrix (Fin d) (Fin k) ℝ) :
    IsKKTPoint S ψ W₀ W =
      (S.IsFeasible W ∧ ∃ lam : Fin p → ℝ,
        gradient ψ W - gradient ψ W₀ = ∑ i : Fin p, lam i • S.row i) := by rfl

@[simp, grind =]
theorem isKKTPoint_iff {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ}
    {W₀ W : Matrix (Fin d) (Fin k) ℝ} :
    IsKKTPoint S ψ W₀ W ↔
      S.IsFeasible W ∧ ∃ lam : Fin p → ℝ,
        gradient ψ W - gradient ψ W₀ = ∑ i : Fin p, lam i • S.row i := Iff.rfl

/-! ### Singular Value Soft-Thresholding and Matrix Completion Baselines -/

/-- Singular value soft-thresholding operator `𝒮_τ(W) = U diag(max(σ_i - τ, 0)) Vᵀ`, where
`W = U diag(σ) Vᵀ` is the canonical ordered thin SVD `Matrix.canonicalThinSVD W`. -/
def singularValueSoftThreshold {d k : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  let D := Matrix.canonicalThinSVD W
  D.U * Matrix.diagonal (fun i ↦ max (D.s i - τ) 0) * D.Vᵀ

theorem singularValueSoftThreshold_def {d k : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    singularValueSoftThreshold τ W =
      let D := Matrix.canonicalThinSVD W
      D.U * Matrix.diagonal (fun i ↦ max (D.s i - τ) 0) * D.Vᵀ := by rfl

/-- Entrywise observation mask projection `𝒫_Ω(W)`: retains entries at observed coordinates
`Set.range coords` and sets all unobserved entries to `0` (`matrix_mirror_descent.tex:441`). -/
def entryProjection {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Finset.univ.image coords then W i j else 0

theorem entryProjection_def {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    entryProjection coords W =
      Matrix.of fun i j ↦ if (i, j) ∈ Finset.univ.image coords then W i j else 0 := by rfl

@[simp, grind =]
theorem entryProjection_apply {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (j : Fin k) :
    entryProjection coords W i j =
      if (i, j) ∈ Finset.univ.image coords then W i j else 0 := by rfl

/-- One iteration `(W_t, Y_t)` of Singular Value Thresholding (SVT):
`W_t = 𝒮_τ(Y_{t-1})` and `Y_t = Y_{t-1} + δ 𝒫_Ω(M - W_t)`
(`matrix_mirror_descent.tex:436–441`). -/
def svtStep {d k p : ℕ} (coords : Fin p → Fin d × Fin k) (M : Matrix (Fin d) (Fin k) ℝ)
    (τ δ : ℝ) (Y_prev : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ :=
  let W_curr := singularValueSoftThreshold τ Y_prev
  (W_curr, Y_prev + δ • entryProjection coords (M - W_curr))

theorem svtStep_def {d k p : ℕ} (coords : Fin p → Fin d × Fin k) (M : Matrix (Fin d) (Fin k) ℝ)
    (τ δ : ℝ) (Y_prev : Matrix (Fin d) (Fin k) ℝ) :
    svtStep coords M τ δ Y_prev =
      let W_curr := singularValueSoftThreshold τ Y_prev
      (W_curr, Y_prev + δ • entryProjection coords (M - W_curr)) := by rfl

/-- One iteration `W_{t+1}` of Soft-Impute: fills observed entries from `M`, keeps unobserved
entries from `W_t`, and applies `𝒮_λ` (`matrix_mirror_descent.tex:443–450`). -/
def softImputeStep {d k p : ℕ} (coords : Fin p → Fin d × Fin k) (M : Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ) (W_prev : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  let Z := Matrix.of fun i j ↦
    if (i, j) ∈ Finset.univ.image coords then M i j else W_prev i j
  singularValueSoftThreshold lam Z

theorem softImputeStep_def {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (M : Matrix (Fin d) (Fin k) ℝ) (lam : ℝ) (W_prev : Matrix (Fin d) (Fin k) ℝ) :
    softImputeStep coords M lam W_prev =
      singularValueSoftThreshold lam (Matrix.of fun i j ↦
        if (i, j) ∈ Finset.univ.image coords then M i j else W_prev i j) := by rfl

end Papers.arxiv_2602_18997
