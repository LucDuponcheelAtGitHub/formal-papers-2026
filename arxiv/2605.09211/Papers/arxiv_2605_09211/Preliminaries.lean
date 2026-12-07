module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Variational Equation and
   Lower Bound for the Linear Least-Squares Backward Error", arXiv:2605.09211 (v1),
   https://arxiv.org/abs/2605.09211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.HyperbolicCS
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.KarlsonWalden
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.SketchedKarlsonWalden
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.PencilInertia
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preliminaries for the Linear Least-Squares Backward Error

Formalization of Sections 1 and 2 of Eric Hallman, *A Variational Equation and Lower Bound for the
Linear Least-Squares Backward Error* (`arXiv:2605.09211v1`):

1. **Backward error, consistent perturbation, and range condition**: `backwardErrorSq`,
   `backwardError`, `backwardErrorInftySq`, `backwardErrorInfty`, `SatisfiesConditionOne`,
   `binaryBackwardError`, Sun's equivalence, and projector/general infimum characterizations.
2. **Invariance, full-column-rank reduction, and specializations**: right-orthonormal invariance in
   both arguments, full-column-rank reduction via `Matrix.canonicalThinSVD`, symmetric
   inverse-square-root equivalence, and the single-right-hand-side formula.
3. **Spectral trace-negative formula, upper bounds, and continuity**: spectral formula via negative
   eigenvalues of `A * Aᵀ - R * Rᵀ`, negative-eigenspace projector attainment, three classical
   upper bounds, and continuity under full-column-rank augmentation.
4. **Karlson–Waldén and sketched Karlson–Waldén estimates**: `karlsonWaldenVec`, `karlsonWalden`,
   closed form, Rayleigh quotient attainment, minimal perturbation characterization, symmetry,
   right-orthonormal invariance, `ν(A, R) ≤ μ(A, R) ≤ √2 · ν(A, R)`, and subspace-embedding bounds
   for `sketchedKarlsonWaldenVec`.
5. **Tools from indefinite linear algebra**: simultaneous congruence diagonalization,
   Kovač-Striko–Veselić trace minimization, and the hyperbolic CS decomposition.

## Main declarations

- `Papers.arxiv_2605_09211.backwardErrorSq`, `Papers.arxiv_2605_09211.backwardError`,
  `Papers.arxiv_2605_09211.backwardErrorInftySq`,
  `Papers.arxiv_2605_09211.backwardErrorInfty`,
  `Papers.arxiv_2605_09211.SatisfiesConditionOne`,
  `Papers.arxiv_2605_09211.satisfiesConditionOne_of_ne_zero`,
  `Papers.arxiv_2605_09211.satisfiesConditionOne_of_injective`,
  `Papers.arxiv_2605_09211.binaryBackwardError`,
  `Papers.arxiv_2605_09211.backwardError_eq_binaryBackwardError`,
  `Papers.arxiv_2605_09211.backwardErrorInfty_eq_binaryBackwardError`,
  `Papers.arxiv_2605_09211.binaryBackwardError_eq_sInf_general`,
  `Papers.arxiv_2605_09211.binaryBackwardError_eq_sInf_proj`.
- `Papers.arxiv_2605_09211.binaryBackwardError_mul_right_orthonormal`,
  `Papers.arxiv_2605_09211.binaryBackwardError_mul_left_orthonormal`,
  `Papers.arxiv_2605_09211.lsBinaryBackwardError_eq_of_mul_transpose_eq`,
  `Papers.arxiv_2605_09211.exists_fullColumnRank_binaryBackwardError_eq`,
  `Papers.arxiv_2605_09211.lsBinaryBackwardError_lsConsistentR_eq_cfcSqrtInv`,
  `Papers.arxiv_2605_09211.lsBinaryBackwardError_lsConsistentR_single_rhs`.
- `Papers.arxiv_2605_09211.binaryBackwardError_sq_eq_frobenius_add_negEigSum`,
  `Papers.arxiv_2605_09211.isLeast_binaryBackwardError_negEigProjector`,
  `Papers.arxiv_2605_09211.binaryBackwardError_le_frobenius_right`,
  `Papers.arxiv_2605_09211.binaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv`,
  `Papers.arxiv_2605_09211.binaryBackwardError_le_pinv_mul`,
  `Papers.arxiv_2605_09211.binaryBackwardError_replicateCol_le_div`,
  `Papers.arxiv_2605_09211.mulVec_fromCols_fromRows_perturb_injective`,
  `Papers.arxiv_2605_09211.tendsto_binaryBackwardError_perturb`.
- `Papers.arxiv_2605_09211.karlsonWaldenVec`, `Papers.arxiv_2605_09211.karlsonWalden`,
  `Papers.arxiv_2605_09211.karlsonWaldenVec_eq_cfcSqrt`,
  `Papers.arxiv_2605_09211.exists_unit_attaining_karlsonWaldenVec`,
  `Papers.arxiv_2605_09211.karlsonWalden_eq_sInf`,
  `Papers.arxiv_2605_09211.karlsonWalden_comm`,
  `Papers.arxiv_2605_09211.karlsonWalden_mul_right_orthonormal`,
  `Papers.arxiv_2605_09211.karlsonWalden_mul_left_orthonormal`,
  `Papers.arxiv_2605_09211.karlsonWalden_le_binaryBackwardError`,
  `Papers.arxiv_2605_09211.binaryBackwardError_le_sqrt_two_mul_karlsonWalden`,
  `Papers.arxiv_2605_09211.sketchedKarlsonWaldenVec`,
  `Papers.arxiv_2605_09211.sketchedKarlsonWaldenVec_eq_sSup`,
  `Papers.arxiv_2605_09211.sketchedKarlsonWaldenVec_bounds_of_embedding`.
- `Papers.arxiv_2605_09211.exists_simultaneous_congruence_diag_of_isUnit`,
  `Papers.arxiv_2605_09211.exists_indefiniteSignature_congruence_diag`,
  `Papers.arxiv_2605_09211.trace_transpose_mul_mul_ge_of_posSemidef`,
  `Papers.arxiv_2605_09211.trace_transpose_mul_mul_eq_of_eigenvectors`,
  `Papers.arxiv_2605_09211.exists_eigenvectors_indefinitePencil`,
  `Papers.arxiv_2605_09211.exists_hyperbolicCS`,
  `Papers.arxiv_2605_09211.hyperbolicCS_converse`,
  `Papers.arxiv_2605_09211.hyperbolicCS_iff`.

## Source correspondence

- `main.tex` (Sections 1 and 2):
  - Eq. (1) (`main.tex:138-140`): `backwardErrorSq`, `backwardError`,
    `backwardErrorInftySq`, `backwardErrorInfty`.
  - Condition 1 (`main.tex:154-157`): `SatisfiesConditionOne`,
    `satisfiesConditionOne_of_ne_zero`, `satisfiesConditionOne_of_injective`.
  - Eq. (2) (`main.tex:159-161`): `binaryBackwardError`,
    `backwardError_eq_binaryBackwardError`, `backwardErrorInfty_eq_binaryBackwardError`,
    `binaryBackwardError_eq_sInf_general`, `binaryBackwardError_eq_sInf_proj`.
  - Remark 1 (`main.tex:164-166`): `binaryBackwardError_mul_right_orthonormal`,
    `binaryBackwardError_mul_left_orthonormal`, `exists_fullColumnRank_binaryBackwardError_eq`,
    `lsBinaryBackwardError_lsConsistentR_eq_cfcSqrtInv`,
    `lsBinaryBackwardError_lsConsistentR_single_rhs`.
  - Eq. (4) (`main.tex:193-195`): `binaryBackwardError_sq_eq_frobenius_add_negEigSum`,
    `isLeast_binaryBackwardError_negEigProjector`.
  - Section 2 upper bounds (`main.tex:198`): `binaryBackwardError_le_frobenius_right`,
    `binaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv`, `binaryBackwardError_le_pinv_mul`,
    `binaryBackwardError_replicateCol_le_div`.
  - Lemma 1 (`main.tex:201-210`): `mulVec_fromCols_fromRows_perturb_injective`,
    `tendsto_binaryBackwardError_perturb`.
  - Subsection 2.1 and Eq. (5) (`main.tex:215-235`): `karlsonWaldenVec`, `karlsonWalden`,
    `karlsonWaldenVec_eq_cfcSqrt`, `exists_unit_attaining_karlsonWaldenVec`,
    `karlsonWalden_eq_sInf`, `karlsonWalden_comm`, `karlsonWalden_mul_right_orthonormal`,
    `karlsonWalden_mul_left_orthonormal`, `karlsonWalden_le_binaryBackwardError`,
    `binaryBackwardError_le_sqrt_two_mul_karlsonWalden`.
  - Subsubsection 2.1.1 and Eq. (6) (`main.tex:237-245`): `sketchedKarlsonWaldenVec`,
    `sketchedKarlsonWaldenVec_eq_sSup`, `sketchedKarlsonWaldenVec_bounds_of_embedding`.
  - Lemma 2 (`main.tex:265-269`): `exists_simultaneous_congruence_diag_of_isUnit`,
    `exists_indefiniteSignature_congruence_diag`.
  - Lemma 3 (`main.tex:279-288`): `trace_transpose_mul_mul_ge_of_posSemidef`,
    `trace_transpose_mul_mul_eq_of_eigenvectors`, `exists_eigenvectors_indefinitePencil`.
  - Lemma 4 (`main.tex:291-301`): `exists_hyperbolicCS`, `hyperbolicCS_converse`,
    `hyperbolicCS_iff`.
-/

public section

open Filter
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder Topology

namespace Papers.arxiv_2605_09211

/-! ### 1. Backward Error, Consistent Perturbation, and Condition One -/

section Introduction

/-- Squared Frobenius-norm linear least-squares backward error for `A * X ≈ B` at finite
weight `θ : ℝ`. -/
@[expose] noncomputable def backwardErrorSq {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) : ℝ :=
  Matrix.lsBackwardErrorSq A B X θ

/-- Definitional expansion of `backwardErrorSq`. -/
theorem backwardErrorSq_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    backwardErrorSq A B X θ = Matrix.lsBackwardErrorSq A B X θ := rfl

/-- Frobenius-norm linear least-squares backward error `√(backwardErrorSq A B X θ)` for
`A * X ≈ B` at finite weight `θ : ℝ`. -/
@[expose] noncomputable def backwardError {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) : ℝ :=
  Matrix.lsBackwardError A B X θ

/-- Definitional expansion of `backwardError`. -/
theorem backwardError_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    backwardError A B X θ = Matrix.lsBackwardError A B X θ := rfl

/-- Squared Frobenius-norm linear least-squares backward error in the infinite-weight limit
(unperturbed right-hand side `B`). -/
@[expose] noncomputable def backwardErrorInftySq {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) : ℝ :=
  Matrix.lsBackwardErrorInftySq A B X

/-- Definitional expansion of `backwardErrorInftySq`. -/
theorem backwardErrorInftySq_def {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    backwardErrorInftySq A B X = Matrix.lsBackwardErrorInftySq A B X := rfl

/-- Frobenius-norm linear least-squares backward error in the infinite-weight limit. -/
@[expose] noncomputable def backwardErrorInfty {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) : ℝ :=
  Matrix.lsBackwardErrorInfty A B X

/-- Definitional expansion of `backwardErrorInfty`. -/
theorem backwardErrorInfty_def {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    backwardErrorInfty A B X = Matrix.lsBackwardErrorInfty A B X := rfl

/-- Range consistency condition ensuring existence of a consistent perturbation `[E | F_tilde]`
with `(A + E) * X = B + τ • F_tilde` for residual `R = B - A * X` and `τ = θ⁻¹`. -/
def SatisfiesConditionOne {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ) : Prop :=
  LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
    LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin

/-- Definitional expansion of `SatisfiesConditionOne`. -/
theorem satisfiesConditionOne_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ) :
    SatisfiesConditionOne A B X τ ↔
      LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
        LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin :=
  Iff.rfl

/-- When `τ ≠ 0` (finite weight `θ`), `SatisfiesConditionOne A B X τ` holds unconditionally. -/
theorem satisfiesConditionOne_of_ne_zero {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) :
    SatisfiesConditionOne A B X τ :=
  Matrix.range_transpose_mulVecLin_le_fromRows_of_ne_zero A B X hτ

/-- When `X` has full column rank (`Function.Injective X.mulVec`),
`SatisfiesConditionOne A B X τ` holds for all `τ : ℝ` (including `τ = 0`). -/
theorem satisfiesConditionOne_of_injective {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (B : Matrix m d ℝ) {X : Matrix n d ℝ}
    (hX : Function.Injective X.mulVec) (τ : ℝ) :
    SatisfiesConditionOne A B X τ :=
  Matrix.range_transpose_mulVecLin_le_fromRows_of_injective A B hX τ

/-- Binary backward error function
`μ(A, R) = √(inf_Y (‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2))`. -/
@[expose] noncomputable def binaryBackwardError {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) : ℝ :=
  Matrix.lsBinaryBackwardError A R

/-- Definitional expansion of `binaryBackwardError`. -/
theorem binaryBackwardError_def {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R = Matrix.lsBinaryBackwardError A R := rfl

/-- Sun's variational equivalence at finite weight `0 < θ`:
`backwardError A B X θ = binaryBackwardError A (Matrix.lsConsistentR A B X θ⁻¹)`. -/
theorem backwardError_eq_binaryBackwardError {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {θ : ℝ} (hθ : 0 < θ) :
    backwardError A B X θ = binaryBackwardError A (Matrix.lsConsistentR A B X θ⁻¹) :=
  Matrix.lsBackwardError_eq_lsBinaryBackwardError A B X hθ

/-- Sun's variational equivalence in the infinite-weight limit under
`SatisfiesConditionOne A B X 0`:
`backwardErrorInfty A B X = binaryBackwardError A (Matrix.lsConsistentR A B X 0)`. -/
theorem backwardErrorInfty_eq_binaryBackwardError {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ)
    (hR : SatisfiesConditionOne A B X 0) :
    backwardErrorInfty A B X = binaryBackwardError A (Matrix.lsConsistentR A B X 0) := by
  rw [backwardErrorInfty_def, binaryBackwardError_def]
  refine Matrix.lsBackwardErrorInfty_eq_lsBinaryBackwardError A B X ?_
  rw [satisfiesConditionOne_def] at hR
  simpa only [neg_zero, zero_smul] using hR

/-- Variational reformulation of `binaryBackwardError A R` over arbitrary rectangular matrices
`Y : Matrix m (Fin k) ℝ` (`k : ℕ`). -/
theorem binaryBackwardError_eq_sInf_general {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R =
      Real.sqrt (sInf {v : ℝ | ∃ (k : ℕ) (Y : Matrix m (Fin k) ℝ),
        v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2}) :=
  Matrix.lsBinaryBackwardError_eq_sInf_general A R

/-- Variational reformulation of `binaryBackwardError A R` over orthogonal projectors
`P : Matrix m m ℝ` (`P.IsSymm ∧ P * P = P`). -/
theorem binaryBackwardError_eq_sInf_proj {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R =
      Real.sqrt (sInf {v : ℝ | ∃ P : Matrix m m ℝ,
        P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2}) :=
  Matrix.lsBinaryBackwardError_eq_sInf_proj A R

end Introduction

/-! ### 2. Right-Orthonormal Invariance, Full-Column-Rank Reduction, and Specializations -/

section RemarkOne

/-- Right-orthonormal invariance in the first argument: if `U : Matrix n k ℝ` satisfies
`U * Uᵀ = 1`, then `binaryBackwardError (A * U) R = binaryBackwardError A R`. -/
theorem binaryBackwardError_mul_right_orthonormal
    {m n k d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [Fintype d]
    (A : Matrix m n ℝ) (U : Matrix n k ℝ) (hU : U * Uᵀ = 1) (R : Matrix m d ℝ) :
    binaryBackwardError (A * U) R = binaryBackwardError A R :=
  Matrix.lsBinaryBackwardError_mul_right_of_mul_transpose_eq_one A U hU R

/-- Right-orthonormal invariance in the second argument: if `V : Matrix d k ℝ` satisfies
`V * Vᵀ = 1`, then `binaryBackwardError A (R * V) = binaryBackwardError A R`. -/
theorem binaryBackwardError_mul_left_orthonormal
    {m n d k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) (V : Matrix d k ℝ) (hV : V * Vᵀ = 1) :
    binaryBackwardError A (R * V) = binaryBackwardError A R :=
  Matrix.lsBinaryBackwardError_mul_left_of_mul_transpose_eq_one A R V hV

private lemma isHermitian_eigenvalues_congr_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M₁ M₂ : Matrix m m ℝ} (h : M₁ = M₂) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    hM₁.eigenvalues = hM₂.eigenvalues := by
  subst h
  rfl

/-- `Matrix.lsBinaryBackwardError A R` depends only on the row Gram products `A * Aᵀ` and
`R * Rᵀ`. -/
theorem lsBinaryBackwardError_eq_of_mul_transpose_eq
    {m n₁ n₂ d₁ d₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [Fintype n₂] [Fintype d₁] [Fintype d₂]
    {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ} {R₁ : Matrix m d₁ ℝ} {R₂ : Matrix m d₂ ℝ}
    (hA : A₁ * A₁ᵀ = A₂ * A₂ᵀ) (hR : R₁ * R₁ᵀ = R₂ * R₂ᵀ) :
    Matrix.lsBinaryBackwardError A₁ R₁ = Matrix.lsBinaryBackwardError A₂ R₂ := by
  have hRnorm : ‖R₁‖ ^ 2 = ‖R₂‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose,
      Matrix.frobenius_norm_sq_eq_trace_mul_transpose, hR]
  have hgram : A₁ * A₁ᵀ - R₁ * R₁ᵀ = A₂ * A₂ᵀ - R₂ * R₂ᵀ := by rw [hA, hR]
  have heig :
      (∑ i : m, min ((Matrix.isHermitian_sub_mul_transpose A₁ R₁).eigenvalues i) 0) =
        ∑ i : m, min ((Matrix.isHermitian_sub_mul_transpose A₂ R₂).eigenvalues i) 0 := by
    have hcongr := isHermitian_eigenvalues_congr_eq hgram
      (Matrix.isHermitian_sub_mul_transpose A₁ R₁)
      (Matrix.isHermitian_sub_mul_transpose A₂ R₂)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrFun hcongr i]
  have hsq : Matrix.lsBinaryBackwardError A₁ R₁ ^ 2 = Matrix.lsBinaryBackwardError A₂ R₂ ^ 2 := by
    rw [Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum,
      Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hRnorm, heig]
  exact (sq_eq_sq₀ (Matrix.lsBinaryBackwardError_nonneg A₁ R₁)
    (Matrix.lsBinaryBackwardError_nonneg A₂ R₂)).mp hsq

private lemma exists_fullColumnRank_mul_transpose_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ k ≤ min m n, ∃ A' : Matrix (Fin m) (Fin k) ℝ,
      Function.Injective A'.mulVec ∧ A' * A'ᵀ = A * Aᵀ := by
  let D := Matrix.canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  let k : ℕ := A.rank
  have hk : k ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let ι : Fin k → Fin (min m n) := Fin.castLE hk
  let A' : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ D.U i (ι j) * D.s (ι j)
  refine ⟨k, hk, A', ?_, ?_⟩
  · have hs_pos : ∀ j : Fin k, 0 < D.s (ι j) := fun j ↦
      (hD.singularValues_pos_iff_lt_rank (ι j)).mpr j.2
    let U' : Matrix (Fin m) (Fin k) ℝ := D.U.submatrix id ι
    have hU'TU' : U'ᵀ * U' = 1 := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hdot := hD.1.dotProduct_col_U (ι j₁) (ι j₂)
      simp only [U', Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      change ((fun i ↦ D.U i (ι j₁)) ⬝ᵥ fun i ↦ D.U i (ι j₂)) = if j₁ = j₂ then 1 else 0
      rw [hdot]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne : ι j₁ ≠ ι j₂ := fun h ↦ hj (Fin.castLE_injective hk h)
        simp [hj, hne]
    have hA'_eq : A' = U' * Matrix.diagonal (fun j ↦ D.s (ι j)) := by
      ext i j
      simp [A', U', Matrix.mul_diagonal]
    intro x y hxy
    have h1 : (U' * Matrix.diagonal (fun j ↦ D.s (ι j))) *ᵥ x =
        (U' * Matrix.diagonal (fun j ↦ D.s (ι j))) *ᵥ y := by
      rwa [← hA'_eq]
    have h2 : Matrix.diagonal (fun j ↦ D.s (ι j)) *ᵥ x =
        Matrix.diagonal (fun j ↦ D.s (ι j)) *ᵥ y := by
      have hmul := congrArg (U'ᵀ *ᵥ ·) h1
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc U'ᵀ U', hU'TU',
        Matrix.one_mul] using hmul
    ext j
    have hj := congrFun h2 j
    simp only [Matrix.mulVec_diagonal] at hj
    exact mul_left_cancel₀ (hs_pos j).ne' hj
  · have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
    have hAAt : A * Aᵀ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
      rw [hD.1.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
      calc D.U * (Matrix.diagonal D.s * (D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))))
          = D.U * (Matrix.diagonal D.s * ((D.Vᵀ * D.V) * (Matrix.diagonal D.s * D.Uᵀ))) := by
              simp only [Matrix.mul_assoc]
        _ = D.U * ((Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ) := by
              rw [hV, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = D.U * (Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 3
              funext i
              exact (sq (D.s i)).symm
    ext r₁ r₂
    rw [hAAt]
    have hLHS : (A' * A'ᵀ) r₁ r₂ =
        ∑ j : Fin k, D.U r₁ (ι j) * D.s (ι j) ^ 2 * D.U r₂ (ι j) := by
      simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hRHS : (D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ) r₁ r₂ =
        ∑ i : Fin (min m n), D.U r₁ i * D.s i ^ 2 * D.U r₂ i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hLHS, hRHS]
    symm
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < k)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j _ ↦ ⟨ι j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi ↦ ?_)
      have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      have hι : ι ⟨i.1, hik⟩ = i := Fin.ext rfl
      rw [hι]
    · intro i _ hi
      have hnot : ¬ (i : ℕ) < k := by simpa using hi
      have hs0 : D.s i = 0 := by
        have hnpos : ¬ 0 < D.s i := by
          rwa [hD.singularValues_pos_iff_lt_rank i]
        exact le_antisymm (not_lt.mp hnpos) (hD.1.2.2.1 i)
      simp [hs0]

/-- Full-column-rank reduction via `Matrix.canonicalThinSVD`: any matrices `A` and `R` can be
replaced by full-column-rank matrices `A'` and `R'` (keeping the strictly positive singular-value
columns of their thin SVDs) without changing `Matrix.lsBinaryBackwardError`. -/
theorem exists_fullColumnRank_binaryBackwardError_eq {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    ∃ k₁ ≤ min m n, ∃ k₂ ≤ min m d,
      ∃ (A' : Matrix (Fin m) (Fin k₁) ℝ) (R' : Matrix (Fin m) (Fin k₂) ℝ),
      Function.Injective A'.mulVec ∧ Function.Injective R'.mulVec ∧
        Matrix.lsBinaryBackwardError A R = Matrix.lsBinaryBackwardError A' R' := by
  obtain ⟨k₁, hk₁, A', hA'_inj, hA'_gram⟩ := exists_fullColumnRank_mul_transpose_eq A
  obtain ⟨k₂, hk₂, R', hR'_inj, hR'_gram⟩ := exists_fullColumnRank_mul_transpose_eq R
  exact ⟨k₁, hk₁, k₂, hk₂, A', R', hA'_inj, hR'_inj,
    lsBinaryBackwardError_eq_of_mul_transpose_eq hA'_gram.symm hR'_gram.symm⟩

/-- Symmetric inverse-square-root equivalence for `Matrix.lsConsistentR`: for `0 < θ`,
`Matrix.lsConsistentR A B X θ⁻¹` may be replaced by
`(B - A * X) * (CFC.sqrt ((θ⁻¹) ^ 2 • 1 + Xᵀ * X))⁻¹` inside
`Matrix.lsBinaryBackwardError`. -/
theorem lsBinaryBackwardError_lsConsistentR_eq_cfcSqrtInv
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Matrix.lsBinaryBackwardError A (Matrix.lsConsistentR A B X θ⁻¹) =
      Matrix.lsBinaryBackwardError A
        ((B - A * X) * (CFC.sqrt ((θ⁻¹) ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X))⁻¹) := by
  let M : Matrix d d ℝ := (θ⁻¹) ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X
  have hXtX : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hM : M.PosDef :=
    (Matrix.PosDef.one.smul (sq_pos_of_pos (inv_pos.mpr hθ))).add_posSemidef hXtX
  let S : Matrix d d ℝ := CFC.sqrt M
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hMinv : M⁻¹ = S⁻¹ * S⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc (S⁻¹ * S⁻¹) * M
        = (S⁻¹ * S⁻¹) * (S * S) := by rw [← hS_sq]
      _ = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * 1 * S := by rw [Matrix.nonsing_inv_mul S hS_det]
      _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul S hS_det]
  have hRRt :
      Matrix.lsConsistentR A B X θ⁻¹ * (Matrix.lsConsistentR A B X θ⁻¹)ᵀ =
        ((B - A * X) * S⁻¹) * ((B - A * X) * S⁻¹)ᵀ := by
    rw [Matrix.lsConsistentR_mul_transpose A B X (inv_ne_zero hθ.ne')]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS_symm]
    calc (B - A * X) * M⁻¹ * (B - A * X)ᵀ
        = (B - A * X) * (S⁻¹ * S⁻¹) * (B - A * X)ᵀ := by rw [hMinv]
      _ = ((B - A * X) * S⁻¹) * (S⁻¹ * (B - A * X)ᵀ) := by simp only [Matrix.mul_assoc]
  exact lsBinaryBackwardError_eq_of_mul_transpose_eq rfl hRRt

/-- Single-right-hand-side specialization of `Matrix.lsConsistentR` inside
`Matrix.lsBinaryBackwardError`: for `0 < θ`, `x : n → ℝ`, and `b : m → ℝ`, setting
`r = b - A *ᵥ x` and `r_θ = (θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) • r`, we have
`Matrix.lsBinaryBackwardError A (Matrix.lsConsistentR A (replicateCol (Fin 1) b)
(replicateCol (Fin 1) x) θ⁻¹) = Matrix.lsBinaryBackwardError A (replicateCol (Fin 1) r_θ)`. -/
theorem lsBinaryBackwardError_lsConsistentR_single_rhs
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (b : m → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    let r : m → ℝ := b - A *ᵥ x
    let rθ : m → ℝ := (θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) • r
    Matrix.lsBinaryBackwardError A
        (Matrix.lsConsistentR A (Matrix.replicateCol (Fin 1) b)
          (Matrix.replicateCol (Fin 1) x) θ⁻¹) =
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) rθ) := by
  intro r rθ
  let B : Matrix m (Fin 1) ℝ := Matrix.replicateCol (Fin 1) b
  let X : Matrix n (Fin 1) ℝ := Matrix.replicateCol (Fin 1) x
  have hres : B - A * X = Matrix.replicateCol (Fin 1) r := by
    ext i j
    fin_cases j
    simp [B, X, r, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  let α : ℝ := (θ⁻¹) ^ 2 + ‖WithLp.toLp 2 x‖ ^ 2
  have hα_pos : 0 < α := add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hθ)) (sq_nonneg _)
  have hM : (θ⁻¹) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) + Xᵀ * X =
      α • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    have hx2 : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ k : n, x k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    simp [α, X, hx2, Matrix.mul_apply, sq]
  have hMinv : (α • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    simp [hα_pos.ne']
  have hRRt1 :
      Matrix.lsConsistentR A B X θ⁻¹ * (Matrix.lsConsistentR A B X θ⁻¹)ᵀ =
        α⁻¹ • Matrix.vecMulVec r r := by
    rw [Matrix.lsConsistentR_mul_transpose A B X (inv_ne_zero hθ.ne'), hres, hM, hMinv]
    ext i₁ i₂
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  have hRRt2 :
      Matrix.replicateCol (Fin 1) rθ * (Matrix.replicateCol (Fin 1) rθ)ᵀ =
        α⁻¹ • Matrix.vecMulVec r r := by
    have hden_pos : 0 < 1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by positivity
    have hcsq : (θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) ^ 2 = α⁻¹ := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
      dsimp [α]
      have hθ0 : θ ≠ 0 := hθ.ne'
      field_simp [hθ0]
    ext i₁ i₂
    simp only [rθ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc ((θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) * r i₁) *
          ((θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) * r i₂)
        = (θ / Real.sqrt (1 + θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) ^ 2 * (r i₁ * r i₂) := by ring
      _ = α⁻¹ * (r i₁ * r i₂) := by rw [hcsq]
  exact lsBinaryBackwardError_eq_of_mul_transpose_eq rfl (hRRt1.trans hRRt2.symm)

end RemarkOne

/-! ### 3. Spectral Formula, Upper Bounds, and Continuity Under Perturbation -/

section SpectralAndContinuity

/-- Spectral trace-negative formula for `binaryBackwardError`:
`binaryBackwardError A R ^ 2 =
‖R‖ ^ 2 + ∑ i, min ((Matrix.isHermitian_sub_mul_transpose A R).eigenvalues i) 0`. -/
theorem binaryBackwardError_sq_eq_frobenius_add_negEigSum
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R ^ 2 =
      ‖R‖ ^ 2 + ∑ i : m, min ((Matrix.isHermitian_sub_mul_transpose A R).eigenvalues i) 0 :=
  Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum A R

/-- Negative-eigenspace orthogonal projector attainment: `Matrix.negEigProjector A R` minimizes
`‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2` over all orthogonal projectors `P`. -/
theorem isLeast_binaryBackwardError_negEigProjector
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    IsLeast
      {v : ℝ | ∃ P : Matrix m m ℝ,
        P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2}
      (‖Matrix.negEigProjector A R * A‖ ^ 2 +
        ‖(1 - Matrix.negEigProjector A R) * R‖ ^ 2) :=
  Matrix.isLeast_lsBinaryBackwardError_negEigProjector A R

/-- First simple upper bound `binaryBackwardError A R ≤ ‖R‖` (from `Y = 0`). -/
theorem binaryBackwardError_le_frobenius_right
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R ≤ ‖R‖ :=
  Matrix.lsBinaryBackwardError_le_frobenius_right A R

/-- Second simple upper bound
`binaryBackwardError A R ≤ √(‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2)` (from `Y = A`). -/
theorem binaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R ≤ Real.sqrt (‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2) :=
  Matrix.lsBinaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv A R

/-- Third simple upper bound `binaryBackwardError A R ≤ ‖R * R.pinv * A‖` (from `Y = R`). -/
theorem binaryBackwardError_le_pinv_mul
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R ≤ ‖R * R.pinv * A‖ :=
  Matrix.lsBinaryBackwardError_le_pinv_mul A R

/-- Single-right-hand-side specialization of the third upper bound: for `r ≠ 0`,
`binaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖`. -/
theorem binaryBackwardError_replicateCol_le_div
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) {r : m → ℝ} (hr : r ≠ 0) :
    binaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
      ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖ :=
  Matrix.lsBinaryBackwardError_replicateCol_le_div A hr

/-- For `ε ≠ 0`, the augmented block matrix `[A_ε | R_ε]` has full column rank
(injective `mulVec`). -/
theorem mulVec_fromCols_fromRows_perturb_injective {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective
      (Matrix.fromCols
        (Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))
        (Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ))))).mulVec :=
  Matrix.mulVec_fromCols_fromRows_perturb_injective A R hε

/-- Continuity under full-column-rank augmentation: as `ε → 0`,
`binaryBackwardError (fromRows A (fromRows (ε • 1) 0)) (fromRows R (fromRows 0 (ε • 1))) →
binaryBackwardError A R`. -/
theorem tendsto_binaryBackwardError_perturb {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        binaryBackwardError
          (Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))
          (Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))))
      (𝓝 0) (𝓝 (binaryBackwardError A R)) :=
  Matrix.tendsto_lsBinaryBackwardError_perturb A R

end SpectralAndContinuity

/-! ### 4. The Karlson–Waldén Estimate and Sketched Variant -/

section KarlsonWalden

/-- Single-right-hand-side Karlson–Waldén backward-error estimator
`ν(A, r) = sup_{‖p‖₂ = 1} |p ⬝ᵥ (Aᵀ *ᵥ r)| / √(‖A *ᵥ p‖₂ ^ 2 + ‖r‖₂ ^ 2)`. -/
@[expose] noncomputable def karlsonWaldenVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) : ℝ :=
  Matrix.karlsonWaldenVec A r

/-- Definitional expansion of `karlsonWaldenVec`. -/
theorem karlsonWaldenVec_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A r = Matrix.karlsonWaldenVec A r := rfl

/-- Closed-form `CFC.sqrt` formula for `karlsonWaldenVec`:
`karlsonWaldenVec A r =
‖WithLp.toLp 2 ((CFC.sqrt (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r))‖`. -/
theorem karlsonWaldenVec_eq_cfcSqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A r =
      ‖WithLp.toLp 2
        ((CFC.sqrt (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r))‖ :=
  Matrix.karlsonWaldenVec_eq_cfcSqrt A r

/-- Rayleigh quotient attainment for `karlsonWaldenVec`: when `r ≠ 0` and `Aᵀ *ᵥ r ≠ 0`, the
supremum is attained by the unit vector `p = ‖WithLp.toLp 2 pHat‖⁻¹ • pHat`, where
`pHat = (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1)⁻¹ *ᵥ (Aᵀ *ᵥ r)`. -/
theorem exists_unit_attaining_karlsonWaldenVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {r : m → ℝ} (hr : r ≠ 0) (hAtr : Aᵀ *ᵥ r ≠ 0) :
    let pHat : n → ℝ :=
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ r)
    ∃ p : n → ℝ, p = ‖WithLp.toLp 2 pHat‖⁻¹ • pHat ∧ ‖WithLp.toLp 2 p‖ = 1 ∧
      karlsonWaldenVec A r =
        |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) := by
  intro pHat
  have hrpos : 0 < ‖WithLp.toLp 2 r‖ :=
    norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
  have hG : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  let M : Matrix n n ℝ := Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix n n ℝ)
  have hM : M.PosDef :=
    Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul (sq_pos_of_pos hrpos))
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hpHat_ne : pHat ≠ 0 := by
    intro h0
    apply hAtr
    have hmul : M *ᵥ pHat = Aᵀ *ᵥ r := by
      dsimp [pHat, M]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hmul
    exact hmul.symm
  have hpHat_pos : 0 < ‖WithLp.toLp 2 pHat‖ :=
    norm_pos_iff.mpr fun h0 ↦ hpHat_ne (by simpa using congrArg WithLp.ofLp h0)
  let c : ℝ := ‖WithLp.toLp 2 pHat‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hpHat_pos
  let p : n → ℝ := c • pHat
  have hp_norm : ‖WithLp.toLp 2 p‖ = 1 := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
      inv_mul_cancel₀ hpHat_pos.ne']
  have hp_dot : dotProduct p p = 1 := by
    have h : ‖WithLp.toLp 2 p‖ ^ 2 = dotProduct p p := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [← h, hp_norm, one_pow]
  have hMpHat : M *ᵥ pHat = Aᵀ *ᵥ r := by
    dsimp [pHat, M]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  let q : ℝ := dotProduct pHat (Aᵀ *ᵥ r)
  have hq_pos : 0 < q := by
    have h1 : q = star pHat ⬝ᵥ (M *ᵥ pHat) := by
      rw [star_trivial, hMpHat]
    rw [h1]
    exact hM.dotProduct_mulVec_pos hpHat_ne
  have hkw_sq : karlsonWaldenVec A r ^ 2 = q := by
    rw [karlsonWaldenVec_def, Matrix.karlsonWaldenVec_sq_eq_dotProduct A hr, dotProduct_comm]
  have hkw_nn : 0 ≤ karlsonWaldenVec A r := Matrix.karlsonWaldenVec_nonneg A r
  have hkw_eq : karlsonWaldenVec A r = Real.sqrt q := by
    rw [← Real.sqrt_sq hkw_nn, hkw_sq]
  have hnum : |dotProduct p (Aᵀ *ᵥ r)| = c * q := by
    rw [smul_dotProduct, smul_eq_mul, abs_of_pos (mul_pos hc_pos hq_pos)]
  have hden : Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) =
      c * Real.sqrt q := by
    have hAp : ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 = dotProduct p ((Aᵀ * A) *ᵥ p) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hd : ∑ i : m, (A *ᵥ p) i ^ 2 = dotProduct (A *ᵥ p) (A *ᵥ p) := by
        simp [dotProduct, sq]
      rw [hd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    have hquad : ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 = c ^ 2 * q := by
      calc ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2
          = dotProduct p ((Aᵀ * A) *ᵥ p) + ‖WithLp.toLp 2 r‖ ^ 2 * dotProduct p p := by
              rw [hAp, hp_dot, mul_one]
        _ = dotProduct p (M *ᵥ p) := by
              simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_add, dotProduct_smul, smul_eq_mul]
        _ = dotProduct (c • pHat) (c • (M *ᵥ pHat)) := by
              rw [Matrix.mulVec_smul]
        _ = c ^ 2 * q := by
              rw [hMpHat, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
    rw [hquad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  refine ⟨p, rfl, hp_norm, ?_⟩
  rw [hkw_eq, hnum, hden]
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  field_simp [hc_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt hq_pos.le]

/-- Multiple-right-hand-side Karlson–Waldén backward-error estimator
`ν(A, R) = √(∑ i, karlsonWaldenVec A (R *ᵥ w_i) ^ 2)`, where `(w_i)` are the right singular
vectors of `R`. -/
@[expose] noncomputable def karlsonWalden {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) : ℝ :=
  Matrix.karlsonWalden A R

/-- Definitional expansion of `karlsonWalden`. -/
theorem karlsonWalden_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R = Matrix.karlsonWalden A R := rfl

/-- Minimal perturbation characterization of `karlsonWalden`:
`karlsonWalden A R = √(inf {v | ∃ E F, Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖fromCols E F‖ ^ 2})`.
-/
theorem karlsonWalden_eq_sInf {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R =
      Real.sqrt (sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2}) :=
  Matrix.karlsonWalden_eq_sInf A R

/-- Symmetry of `karlsonWalden`: `karlsonWalden A R = karlsonWalden R A`. -/
theorem karlsonWalden_comm {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R = karlsonWalden R A :=
  Matrix.karlsonWalden_comm A R

/-- Right-orthonormal invariance of `karlsonWalden` in the first argument: if
`U : Matrix n k ℝ` satisfies `U * Uᵀ = 1`, then `karlsonWalden (A * U) R = karlsonWalden A R`. -/
theorem karlsonWalden_mul_right_orthonormal {m n k d : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (U : Matrix n k ℝ) (hU : U * Uᵀ = 1) (R : Matrix m d ℝ) :
    karlsonWalden (A * U) R = karlsonWalden A R :=
  Matrix.karlsonWalden_mul_right_of_mul_transpose_eq_one A U hU R

/-- Right-orthonormal invariance of `karlsonWalden` in the second argument: if
`V : Matrix d k ℝ` satisfies `V * Vᵀ = 1`, then `karlsonWalden A (R * V) = karlsonWalden A R`. -/
theorem karlsonWalden_mul_left_orthonormal {m n d k : Type*}
    [Fintype m] [Fintype n] [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) (V : Matrix d k ℝ) (hV : V * Vᵀ = 1) :
    karlsonWalden A (R * V) = karlsonWalden A R :=
  Matrix.karlsonWalden_mul_left_of_mul_transpose_eq_one A R V hV

/-- Lower bound `karlsonWalden A R ≤ binaryBackwardError A R` (`ν(A, R) ≤ μ(A, R)`). -/
theorem karlsonWalden_le_binaryBackwardError {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R ≤ binaryBackwardError A R :=
  Matrix.karlsonWalden_le_lsBinaryBackwardError A R

/-- Sharp `√2` upper bound `binaryBackwardError A R ≤ √2 * karlsonWalden A R`
(`μ(A, R) ≤ √2 · ν(A, R)`). -/
theorem binaryBackwardError_le_sqrt_two_mul_karlsonWalden
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    binaryBackwardError A R ≤ Real.sqrt 2 * karlsonWalden A R :=
  Matrix.lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden A R

/-- Sketched single-right-hand-side Karlson–Waldén estimator:
`‖WithLp.toLp 2 ((CFC.sqrt ((S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ
(Aᵀ *ᵥ r))‖`. -/
@[expose] noncomputable def sketchedKarlsonWaldenVec {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) : ℝ :=
  Matrix.sketchedKarlsonWaldenVec A r S

/-- Definitional expansion of `sketchedKarlsonWaldenVec`. -/
theorem sketchedKarlsonWaldenVec_def {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) :
    sketchedKarlsonWaldenVec A r S = Matrix.sketchedKarlsonWaldenVec A r S := rfl

/-- Variational Rayleigh-quotient formula for `sketchedKarlsonWaldenVec`:
`sketchedKarlsonWaldenVec A r S =
sup_{‖p‖₂ = 1} |p ⬝ᵥ (Aᵀ *ᵥ r)| / √(‖S *ᵥ (A *ᵥ p)‖₂ ^ 2 + ‖r‖₂ ^ 2)`. -/
theorem sketchedKarlsonWaldenVec_eq_sSup {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) :
    sketchedKarlsonWaldenVec A r S =
      sSup {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} :=
  Matrix.sketchedKarlsonWaldenVec_eq_sSup A r S

/-- Subspace-embedding comparison bound for `sketchedKarlsonWaldenVec`: if `S` is an
`η`-subspace embedding for `A` (`0 ≤ η < 1` and
`(1 - η) * ‖A *ᵥ p‖ ≤ ‖S *ᵥ (A *ᵥ p)‖ ≤ (1 + η) * ‖A *ᵥ p‖`), then
`(1 + η)⁻¹ * karlsonWaldenVec A r ≤ sketchedKarlsonWaldenVec A r S ≤
(1 - η)⁻¹ * karlsonWaldenVec A r`. -/
theorem sketchedKarlsonWaldenVec_bounds_of_embedding {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hS_lo : ∀ p : n → ℝ, (1 - η) * ‖WithLp.toLp 2 (A *ᵥ p)‖ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖)
    (hS_hi : ∀ p : n → ℝ, ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ≤ (1 + η) * ‖WithLp.toLp 2 (A *ᵥ p)‖) :
    (1 + η)⁻¹ * karlsonWaldenVec A r ≤ sketchedKarlsonWaldenVec A r S ∧
      sketchedKarlsonWaldenVec A r S ≤ (1 - η)⁻¹ * karlsonWaldenVec A r :=
  Matrix.sketchedKarlsonWaldenVec_bounds_of_embedding A r S hη0 hη1 hS_lo hS_hi

end KarlsonWalden

/-! ### 5. Tools from Indefinite Linear Algebra -/

section IndefiniteLinearAlgebra

/-- Simultaneous congruence diagonalization of a symmetric positive-definite matrix `A` and a
nonsingular symmetric matrix `B`: there exist an invertible matrix `V` and vectors `a, b` with
`∀ i, b i ≠ 0` such that `Vᵀ * A * V = Matrix.diagonal a`, `Vᵀ * B * V = Matrix.diagonal b`, and
`A *ᵥ V_{·,i} = (a i / b i) • (B *ᵥ V_{·,i})`. -/
theorem exists_simultaneous_congruence_diag_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.IsSymm) (hBdet : IsUnit B.det) :
    ∃ (V : Matrix ι ι ℝ) (a b : ι → ℝ),
      IsUnit V ∧ (∀ i, b i ≠ 0) ∧
        Vᵀ * A * V = Matrix.diagonal a ∧ Vᵀ * B * V = Matrix.diagonal b ∧
        ∀ i, A *ᵥ (fun j ↦ V j i) = (a i / b i) • (B *ᵥ (fun j ↦ V j i)) :=
  hA.exists_simultaneous_congruence_diag_of_isUnit hB hBdet

/-- Normalized `J_{n,d}`-congruence diagonalization with signed generalized eigenvalues:
given `A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ` with `A.PosDef`, there exist an invertible
matrix `V` and generalized eigenvalues `lam : Fin n ⊕ Fin d → ℝ` such that
`Vᵀ * J_{n,d} * V = J_{n,d}`, `Vᵀ * A * V = Matrix.diagonal (fun k ↦ |lam k|)`,
`∀ i : Fin n, 0 < lam (Sum.inl i)`, `∀ j : Fin d, lam (Sum.inr j) < 0`, and
`A *ᵥ V_{·,k} = lam k • (J_{n,d} *ᵥ V_{·,k})` for every `k`. -/
theorem exists_indefiniteSignature_congruence_diag {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef) :
    ∃ (V : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (lam : Fin n ⊕ Fin d → ℝ),
      IsUnit V ∧
      Vᵀ * Matrix.indefiniteSignature n d * V = Matrix.indefiniteSignature n d ∧
      Vᵀ * A * V = Matrix.diagonal (fun k ↦ |lam k|) ∧
      (∀ i : Fin n, 0 < lam (Sum.inl i)) ∧
      (∀ j : Fin d, lam (Sum.inr j) < 0) ∧
      (∀ k : Fin n ⊕ Fin d,
        A *ᵥ (fun r ↦ V r k) = lam k • (Matrix.indefiniteSignature n d *ᵥ (fun r ↦ V r k))) :=
  hA.exists_indefiniteSignature_congruence_diag

/-- Kovač-Striko–Veselić variational trace minimization: for any positive-semidefinite
`A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ` and any `X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ`
satisfying `Xᵀ * J_{n,d} * X = -1`,
`-(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩) ≤
(Xᵀ * A * X).trace`. -/
theorem trace_transpose_mul_mul_ge_of_posSemidef {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * Matrix.indefiniteSignature n d * X = -1) :
    -(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩) ≤
      (Xᵀ * A * X).trace :=
  Matrix.trace_transpose_mul_mul_ge_of_posSemidef hA hX

/-- Eigenvector trace equality for indefinite pencils: if `Xᵀ * J_{n,d} * X = -1` and
every column `j` of `X` is a generalized eigenvector
`A *ᵥ X_{·,j} = λ_{n+j} • (J_{n,d} *ᵥ X_{·,j})`, then
`(Xᵀ * A * X).trace =
-(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩)`. -/
theorem trace_transpose_mul_mul_eq_of_eigenvectors {n d : ℕ}
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * Matrix.indefiniteSignature n d * X = -1)
    (heig : ∀ j : Fin d,
      A *ᵥ (fun r ↦ X r j) =
        Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩ •
          (Matrix.indefiniteSignature n d *ᵥ (fun r ↦ X r j))) :
    (Xᵀ * A * X).trace =
      -(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩) :=
  Matrix.trace_transpose_mul_mul_eq_of_eigenvectors A hX heig

/-- Existence of attaining generalized eigenvector matrix for `A.PosDef`: whenever `A.PosDef`,
there exists `X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ` with `Xᵀ * J_{n,d} * X = -1`,
`A *ᵥ X_{·,j} = λ_{n+j} • (J_{n,d} *ᵥ X_{·,j})` for all `j : Fin d`, and
`(Xᵀ * A * X).trace =
-(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩)`. -/
theorem exists_eigenvectors_indefinitePencil {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef) :
    ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
      Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
      (∀ j : Fin d,
        A *ᵥ (fun r ↦ X r j) =
          Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩ •
            (Matrix.indefiniteSignature n d *ᵥ (fun r ↦ X r j))) ∧
      (Xᵀ * A * X).trace =
        -(∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩) :=
  hA.exists_eigenvectors_indefinitePencil

/-- Hyperbolic CS decomposition (existence): for `n ≥ d` and
`X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ` satisfying `Xᵀ * J_{n,d} * X = -1`, there exist orthogonal
`Q, Z : Matrix (Fin d) (Fin d) ℝ`, column-orthonormal `P : Matrix (Fin n) (Fin d) ℝ`, and
vectors `s, c : Fin d → ℝ` with `c i ^ 2 - s i ^ 2 = 1`, `0 ≤ s i`, and `1 ≤ c i` such that
`X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ`. -/
theorem exists_hyperbolicCS {n d : ℕ} (hnd : d ≤ n)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * Matrix.indefiniteSignature n d * X = -1) :
    ∃ (Q Z : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
      (s c : Fin d → ℝ),
      Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧ Pᵀ * P = 1 ∧
      (∀ i, c i ^ 2 - s i ^ 2 = 1) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 1 ≤ c i) ∧
      X = Matrix.fromBlocks P 0 0 Q *
        Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c) * Zᵀ :=
  Matrix.exists_hyperbolicCS hnd hX

/-- Hyperbolic CS decomposition (converse): any matrix of the hyperbolic CS form
`Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ` with orthogonal
`Q, Z`, column-orthonormal `P`, and `c i ^ 2 - s i ^ 2 = 1` satisfies `Xᵀ * J_{n,d} * X = -1`.
-/
theorem hyperbolicCS_converse {n d : ℕ}
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    {Q Z : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin n) (Fin d) ℝ}
    {s c : Fin d → ℝ}
    (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1) (hP : Pᵀ * P = 1)
    (hcs : ∀ i, c i ^ 2 - s i ^ 2 = 1)
    (hX : X = Matrix.fromBlocks P 0 0 Q *
      Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c) * Zᵀ) :
    Xᵀ * Matrix.indefiniteSignature n d * X = -1 :=
  Matrix.hyperbolicCS_converse hQ hZ hP hcs hX

/-- Hyperbolic CS decomposition equivalence: for `n ≥ d` and
`X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ`, `Xᵀ * J_{n,d} * X = -1` if and only if `X` admits a
hyperbolic CS factorization. -/
theorem hyperbolicCS_iff {n d : ℕ} (hnd : d ≤ n)
    (X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ) :
    Xᵀ * Matrix.indefiniteSignature n d * X = -1 ↔
      ∃ (Q Z : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
        (s c : Fin d → ℝ),
        Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧ Pᵀ * P = 1 ∧
        (∀ i, c i ^ 2 - s i ^ 2 = 1) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 1 ≤ c i) ∧
        X = Matrix.fromBlocks P 0 0 Q *
          Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c) * Zᵀ :=
  Matrix.hyperbolicCS_iff hnd X

end IndefiniteLinearAlgebra

end Papers.arxiv_2605_09211
