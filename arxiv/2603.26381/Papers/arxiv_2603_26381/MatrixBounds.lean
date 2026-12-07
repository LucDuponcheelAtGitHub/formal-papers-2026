module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular Matrix Bounds, Row-Block Restrictions, and Adaptive Projection Geometry

This module develops the linear-algebraic and Euclidean-geometric infrastructure underlying the
average block nonlinear Kaczmarz method with adaptive momentum:

1. **Rectangular singular values, transpose bounds, and rectangular condition number (`Matrix`)**:
   invariance of the spectral norm and smallest positive singular value under transposition,
   range–orthogonal-kernel dualities for `toEuclideanLin`, the two-sided singular-value sandwich on
   `range A` and `(ker A)ᗮ`, and the rectangular condition number `κ(A) = ‖A‖ / σ_min⁺(A)`.
2. **Row-block restrictions (`NonlinearKaczmarz`)**: Euclidean vector and matrix row-block
   restrictions (`restrictVec`, `restrictRows`), spectral-norm contraction, transpose range
   inclusion in `(ker A)ᗮ`, block-sum decomposition, and a concrete counterexample showing that
   `ker A ⊆ ker (restrictRows A J)` can be strict.
3. **Gram determinant, vector angle, and 1D/2D affine projection optimality (`NonlinearKaczmarz`)**:
   explicit closed-form unique minimizers for the one-step and two-step adaptive projection
   subproblems, orthogonality of successive errors, trigonometric identities for the angle between
   search direction and momentum vector, and monotonicity of the angle-dependent contraction factor.

## Main declarations

- `NonlinearKaczmarz.l2_opNorm_transpose`, `NonlinearKaczmarz.minPosSingularValue_transpose`,
  `NonlinearKaczmarz.range_toEuclideanLin_eq_orthogonal_ker_transpose`,
  `NonlinearKaczmarz.range_transpose_toEuclideanLin_eq_orthogonal_ker`,
  `NonlinearKaczmarz.norm_transpose_toEuclideanLin_sq_le`,
  `NonlinearKaczmarz.sq_minPosSingularValue_mul_norm_sq_le_transpose_and_le_opNorm_sq`,
  `NonlinearKaczmarz.sq_minPosSingularValue_mul_norm_sq_le_and_le_opNorm_sq`,
  `NonlinearKaczmarz.rectCondNumber`, `NonlinearKaczmarz.one_le_rectCondNumber`,
  `NonlinearKaczmarz.rectCondNumber_pos`, `NonlinearKaczmarz.rectCondNumber_transpose`,
  `NonlinearKaczmarz.div_opNorm_sq_mul_sq_minPosSingularValue_eq_inv_rectCondNumber_sq`.
- `NonlinearKaczmarz.restrictVec`, `NonlinearKaczmarz.norm_restrictVec_sq`,
  `NonlinearKaczmarz.norm_restrictVec_le`, `NonlinearKaczmarz.restrictRows`,
  `NonlinearKaczmarz.restrictRows_toEuclideanLin`, `NonlinearKaczmarz.l2_opNorm_restrictRows_le`,
  `NonlinearKaczmarz.range_transpose_restrictRows_le`,
  `NonlinearKaczmarz.transpose_restrictRows_toEuclideanLin_mem_orthogonal_ker`,
  `NonlinearKaczmarz.norm_transpose_restrictRows_mul_sq_le`,
  `NonlinearKaczmarz.transpose_restrictRows_toEuclideanLin_eq_sum`,
  `NonlinearKaczmarz.exists_restrictRows_ker_strict_counterexample`.
- `NonlinearKaczmarz.gramDet`, `NonlinearKaczmarz.optStepAlpha`, `NonlinearKaczmarz.optStepBeta`,
  `NonlinearKaczmarz.inner_optStep_sub_eq_zero_left`,
  `NonlinearKaczmarz.inner_optStep_sub_eq_zero_right`,
  `NonlinearKaczmarz.inner_optStep_diff_eq_zero`,
  `NonlinearKaczmarz.isLeast_norm_sq_affine_two`,
  `NonlinearKaczmarz.eq_optStep_of_norm_sq_affine_two_le`,
  `NonlinearKaczmarz.inner_optStepOne_sub_eq_zero`,
  `NonlinearKaczmarz.inner_optStepOne_diff_eq_zero`,
  `NonlinearKaczmarz.isLeast_norm_sq_affine_one`,
  `NonlinearKaczmarz.eq_optStepOne_of_norm_sq_affine_one_le`,
  `NonlinearKaczmarz.vecAngle`, `NonlinearKaczmarz.cos_vecAngle`,
  `NonlinearKaczmarz.sin_sq_vecAngle`, `NonlinearKaczmarz.sin_sq_vecAngle_pos`,
  `NonlinearKaczmarz.sin_sq_vecAngle_le_one`,
  `NonlinearKaczmarz.one_sub_two_mul_add_cot_sq_div_sin_sq`,
  `NonlinearKaczmarz.div_one_sub_two_mul_le_of_le`.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - `Lemma 3.4` (`ex_article.tex:492–496`):
    `NonlinearKaczmarz.sq_minPosSingularValue_mul_norm_sq_le_transpose_and_le_opNorm_sq`,
    `NonlinearKaczmarz.sq_minPosSingularValue_mul_norm_sq_le_and_le_opNorm_sq`.
  - Section 2.2 (`Eqs. (2.3)–(2.5), (2.7), (2.11)–(2.12)`,
    `ex_article.tex:217–256, 314–326`):
    `NonlinearKaczmarz.gramDet`, `NonlinearKaczmarz.optStepAlpha`, `NonlinearKaczmarz.optStepBeta`,
    `NonlinearKaczmarz.isLeast_norm_sq_affine_two`, `NonlinearKaczmarz.inner_optStep_diff_eq_zero`,
    `NonlinearKaczmarz.isLeast_norm_sq_affine_one`.
  - Section 3 (`Lemma 3.8` angle identities, `ex_article.tex:547, 580–600`):
    `NonlinearKaczmarz.vecAngle`, `NonlinearKaczmarz.cos_vecAngle`,
    `NonlinearKaczmarz.sin_sq_vecAngle`, `NonlinearKaczmarz.one_sub_two_mul_add_cot_sq_div_sin_sq`,
    `NonlinearKaczmarz.div_one_sub_two_mul_le_of_le`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### Rectangular singular values, transpose bounds, and condition number -/

section RealTransposeBounds

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma toEuclideanLin_transpose_eq_adjoint (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

/-- The Euclidean spectral operator norm of a real rectangular matrix is invariant under
transposition. -/
theorem l2_opNorm_transpose (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_eq_singularValues_zero,
    toEuclideanLin_transpose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- The smallest positive singular value of a real rectangular matrix is invariant under
transposition. -/
theorem minPosSingularValue_transpose (A : Matrix m n ℝ) :
    Aᵀ.minPosSingularValue = A.minPosSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minPosSingularValue_def,
    toEuclideanLin_transpose_eq_adjoint, LinearMap.singularValues_adjoint, Matrix.rank_transpose]

/-- The range of `A.toEuclideanLin` equals the orthogonal complement of `ker Aᵀ.toEuclideanLin`. -/
theorem range_toEuclideanLin_eq_orthogonal_ker_transpose (A : Matrix m n ℝ) :
    LinearMap.range A.toEuclideanLin = (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ := by
  rw [toEuclideanLin_transpose_eq_adjoint, ← LinearMap.orthogonal_range,
    Submodule.orthogonal_orthogonal]

/-- The range of `Aᵀ.toEuclideanLin` equals the orthogonal complement of `ker A.toEuclideanLin`. -/
theorem range_transpose_toEuclideanLin_eq_orthogonal_ker (A : Matrix m n ℝ) :
    LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
  simpa [Matrix.transpose_transpose] using
    range_toEuclideanLin_eq_orthogonal_ker_transpose Aᵀ

/-- Unconditional squared spectral-norm upper bound for the transpose action `Aᵀ u`. -/
theorem norm_transpose_toEuclideanLin_sq_le (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) :
    ‖Aᵀ.toEuclideanLin u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
  have hle : ‖Aᵀ.toEuclideanLin u‖ ≤ ‖Aᵀ‖ * ‖u‖ := by
    have h := Aᵀ.l2_opNorm_mulVec u
    have heq : (EuclideanSpace.equiv n ℝ).symm (Aᵀ *ᵥ u.ofLp) = Aᵀ.toEuclideanLin u := rfl
    rwa [heq] at h
  rw [l2_opNorm_transpose] at hle
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Two-sided singular-value sandwich on the column space**: for every real rectangular matrix
`A : Matrix m n ℝ` and every `u ∈ range A.toEuclideanLin`,
`σ_min⁺(A)^2 * ‖u‖^2 ≤ ‖Aᵀ u‖^2 ≤ ‖A‖^2 * ‖u‖^2`. -/
theorem sq_minPosSingularValue_mul_norm_sq_le_transpose_and_le_opNorm_sq (A : Matrix m n ℝ)
    {u : EuclideanSpace ℝ m} (hu : u ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue ^ 2 * ‖u‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin u‖ ^ 2 ∧
      ‖Aᵀ.toEuclideanLin u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
  refine ⟨?_, norm_transpose_toEuclideanLin_sq_le A u⟩
  rw [range_toEuclideanLin_eq_orthogonal_ker_transpose] at hu
  rw [← minPosSingularValue_transpose A]
  exact Aᵀ.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hu

end RealTransposeBounds

section RealRectConditionNumber

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Two-sided singular-value sandwich on `(ker A)ᗮ`**: for every real rectangular matrix
`A : Matrix m n ℝ` and every `x ∈ (ker A.toEuclideanLin)ᗮ`,
`σ_min⁺(A)^2 * ‖x‖^2 ≤ ‖A x‖^2 ≤ ‖A‖^2 * ‖x‖^2`. -/
theorem sq_minPosSingularValue_mul_norm_sq_le_and_le_opNorm_sq (A : Matrix m n ℝ)
    {x : EuclideanSpace ℝ n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.minPosSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 ∧
      ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  refine ⟨A.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hx, ?_⟩
  have hle : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
    have h := A.l2_opNorm_mulVec x
    have heq : (EuclideanSpace.equiv m ℝ).symm (A *ᵥ x.ofLp) = A.toEuclideanLin x := rfl
    rwa [heq] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The rectangular Euclidean condition number $\kappa(A) = \|A\|_2 / \sigma_{\min}^+(A)$ of a real
matrix `A : Matrix m n ℝ` (evaluating to `0` when `A = 0`). -/
noncomputable def rectCondNumber (A : Matrix m n ℝ) : ℝ :=
  ‖A‖ / A.minPosSingularValue

/-- Definitional expansion of `rectCondNumber`. -/
theorem rectCondNumber_def (A : Matrix m n ℝ) :
    rectCondNumber A = ‖A‖ / A.minPosSingularValue := by
  rfl

/-- The rectangular condition number of the zero matrix is `0`. -/
@[simp]
theorem rectCondNumber_zero : rectCondNumber (0 : Matrix m n ℝ) = 0 := by
  simp [rectCondNumber_def]

/-- `rectCondNumber` is unconditionally nonnegative. -/
theorem rectCondNumber_nonneg (A : Matrix m n ℝ) : 0 ≤ rectCondNumber A := by
  rw [rectCondNumber_def]
  exact div_nonneg (norm_nonneg _) A.minPosSingularValue_nonneg

/-- Every nonzero real rectangular matrix satisfies `1 ≤ rectCondNumber A`. -/
theorem one_le_rectCondNumber {A : Matrix m n ℝ} (hA : A ≠ 0) : 1 ≤ rectCondNumber A := by
  rw [rectCondNumber_def, one_le_div (Matrix.minPosSingularValue_pos_iff.mpr hA)]
  exact A.minPosSingularValue_le_opNorm

/-- Every nonzero real rectangular matrix has strictly positive rectangular condition number. -/
theorem rectCondNumber_pos {A : Matrix m n ℝ} (hA : A ≠ 0) : 0 < rectCondNumber A :=
  zero_lt_one.trans_le (one_le_rectCondNumber hA)

/-- The rectangular condition number is invariant under transposition. -/
theorem rectCondNumber_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    rectCondNumber Aᵀ = rectCondNumber A := by
  rw [rectCondNumber_def, rectCondNumber_def, l2_opNorm_transpose, minPosSingularValue_transpose]

/-- Algebraic identity relating `(1 / ‖A‖^2) * σ_min⁺(A)^2` to `(κ(A)^2)⁻¹`. -/
theorem div_opNorm_sq_mul_sq_minPosSingularValue_eq_inv_rectCondNumber_sq (A : Matrix m n ℝ) :
    1 / ‖A‖ ^ 2 * A.minPosSingularValue ^ 2 = (rectCondNumber A ^ 2)⁻¹ := by
  rw [rectCondNumber_def, div_pow, inv_div, one_div, inv_mul_eq_div]

/-- Algebraic identity relating `σ_min⁺(A)^2 / ‖A‖^2` to `(κ(A)^2)⁻¹`. -/
theorem sq_minPosSingularValue_div_opNorm_sq_eq_inv_rectCondNumber_sq (A : Matrix m n ℝ) :
    A.minPosSingularValue ^ 2 / ‖A‖ ^ 2 = (rectCondNumber A ^ 2)⁻¹ := by
  rw [rectCondNumber_def, div_pow, inv_div]

/-- Algebraic identity relating `(c / ‖A‖^2) * σ_min⁺(A)^2` to `c / κ(A)^2`. -/
theorem div_opNorm_sq_mul_sq_minPosSingularValue (A : Matrix m n ℝ) (c : ℝ) :
    c / ‖A‖ ^ 2 * A.minPosSingularValue ^ 2 = c / rectCondNumber A ^ 2 := by
  rw [div_mul_eq_mul_div, mul_div_assoc,
    sq_minPosSingularValue_div_opNorm_sq_eq_inv_rectCondNumber_sq, div_eq_mul_inv]

end RealRectConditionNumber

end NonlinearKaczmarz

namespace NonlinearKaczmarz

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Row-block restriction helpers -/

section RowBlockRestrictions

variable {m n : ℕ}

/-- Restriction of a Euclidean vector `v : EuclideanSpace ℝ (Fin m)` to the coordinate subset
`J : Finset (Fin m)`. -/
def restrictVec (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun i : J ↦ v i.1)

/-- Definitional expansion of `restrictVec`. -/
theorem restrictVec_def (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    restrictVec v J = WithLp.toLp 2 (fun i : J ↦ v i.1) := by
  rfl

@[simp]
theorem restrictVec_apply (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) (i : J) :
    restrictVec v J i = v i.1 := by
  rfl

@[simp]
theorem restrictVec_zero (J : Finset (Fin m)) :
    restrictVec (0 : EuclideanSpace ℝ (Fin m)) J = 0 := by
  ext i
  simp

@[simp]
theorem restrictVec_add (u v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    restrictVec (u + v) J = restrictVec u J + restrictVec v J := by
  ext i
  simp

@[simp]
theorem restrictVec_sub (u v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    restrictVec (u - v) J = restrictVec u J - restrictVec v J := by
  ext i
  simp

@[simp]
theorem restrictVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    restrictVec (c • v) J = c • restrictVec v J := by
  ext i
  simp

/-- Squared Euclidean norm of `restrictVec v J` as a sum over `i ∈ J`. -/
theorem norm_restrictVec_sq (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    ‖restrictVec v J‖ ^ 2 = ∑ i ∈ J, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [restrictVec_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort J (fun i ↦ v i ^ 2)

/-- Restricting a Euclidean vector to a row block `J` does not increase its norm. -/
theorem norm_restrictVec_le (v : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    ‖restrictVec v J‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_restrictVec_sq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_univ_sum_of_nonneg (fun i ↦ sq_nonneg (v i))

/-- Restriction of a matrix `A : Matrix (Fin m) (Fin n) ℝ` to the rows indexed by
`J : Finset (Fin m)`. -/
def restrictRows (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Matrix J (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i.1 j

/-- Definitional expansion of `restrictRows`. -/
theorem restrictRows_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    restrictRows A J = Matrix.of fun i j ↦ A i.1 j := by
  rfl

@[simp]
theorem restrictRows_apply (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (i : J) (j : Fin n) :
    restrictRows A J i j = A i.1 j := by
  rfl

/-- Applying the row-restricted matrix `restrictRows A J` agrees with restricting `A x` to `J`. -/
theorem restrictRows_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (restrictRows A J).toEuclideanLin x = restrictVec (A.toEuclideanLin x) J := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Restricting a matrix to a row block `J` does not increase its Euclidean spectral norm. -/
theorem l2_opNorm_restrictRows_le (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    ‖restrictRows A J‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  change ‖(restrictRows A J).toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
  rw [restrictRows_toEuclideanLin]
  refine (norm_restrictVec_le (A.toEuclideanLin x) J).trans ?_
  have h := A.l2_opNorm_mulVec x
  have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp) = A.toEuclideanLin x := rfl
  rwa [heq] at h

/-- The column space of `(restrictRows A J)ᵀ` is contained in the column space of `Aᵀ`. -/
theorem range_transpose_restrictRows_le (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    LinearMap.range (restrictRows A J)ᵀ.toEuclideanLin ≤ LinearMap.range Aᵀ.toEuclideanLin := by
  rintro _ ⟨u, rfl⟩
  let u_ext : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if h : i ∈ J then u ⟨i, h⟩ else 0
  refine ⟨u_ext, ?_⟩
  ext j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    restrictRows_apply, u_ext, WithLp.ofLp_toLp]
  symm
  calc
    (∑ i : J, A i.1 j * u i)
      = ∑ i ∈ J.attach, A i.1 j * (if h : i.1 ∈ J then u ⟨i.1, h⟩ else 0) := by
          rw [Finset.sum_coe_sort_eq_attach]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.2]
    _ = ∑ i ∈ J, A i j * (if h : i ∈ J then u ⟨i, h⟩ else 0) :=
          Finset.sum_attach J (fun i ↦ A i j * (if h : i ∈ J then u ⟨i, h⟩ else 0))
    _ = ∑ i : Fin m, A i j * (if h : i ∈ J then u ⟨i, h⟩ else 0) := by
          refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ ?_
          simp [hi]

/-- Every vector in the range of `(restrictRows A J)ᵀ.toEuclideanLin` lies in
`(ker A.toEuclideanLin)ᗮ`. -/
theorem transpose_restrictRows_toEuclideanLin_mem_orthogonal_ker
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    ∀ v, (restrictRows A J)ᵀ.toEuclideanLin v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  intro v
  rw [← range_transpose_toEuclideanLin_eq_orthogonal_ker A]
  exact range_transpose_restrictRows_le A J ⟨v, rfl⟩

/-- Squared spectral-norm upper bound for `(restrictRows A J)ᵀ v`. -/
theorem norm_transpose_restrictRows_mul_sq_le (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : EuclideanSpace ℝ J) :
    ‖(restrictRows A J)ᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖restrictRows A J‖ ^ 2 * ‖v‖ ^ 2 :=
  norm_transpose_toEuclideanLin_sq_le (restrictRows A J) v

/-- Block-sum expansion of `(restrictRows A J)ᵀ (restrictVec v J)` in terms of the rows of `A`
indexed by `i ∈ J`. -/
theorem transpose_restrictRows_toEuclideanLin_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    (restrictRows A J)ᵀ.toEuclideanLin (restrictVec v J) =
      ∑ i ∈ J, v i • (Aᵀ.toEuclideanLin (EuclideanSpace.single i 1)) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    restrictRows_apply, restrictVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort J (fun i ↦ A i j * v i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : (∑ k : Fin m, A k j * (EuclideanSpace.single i (1 : ℝ)) k) = A i j := by
    simp [PiLp.single_apply]
  rw [hsingle, mul_comm]

/-- Concrete counterexample showing that `ker A ⊆ ker (restrictRows A J)` can be strict:
for `A = I₂`, `J = {0}`, and `v = (0, 1)`, one has `v ∈ (ker A)ᗮ`, `restrictRows A J ≠ 0`, and
`‖v‖ = 1`, yet `(restrictRows A J) v = 0`. -/
theorem exists_restrictRows_ker_strict_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Finset (Fin 2) := {0}
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧
      restrictRows A J ≠ 0 ∧
      ‖v‖ = 1 ∧
      (restrictRows A J).toEuclideanLin v = 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J : Finset (Fin 2) := {0}
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 : w = 0 := by
      have h1 : A.toEuclideanLin w = 0 := LinearMap.mem_ker.mp hw
      ext i
      have hi := congr_fun (congr_arg WithLp.ofLp h1) i
      simpa [A, Matrix.toLpLin_apply] using hi
    simp [hw0]
  · intro h0
    have h00 : restrictRows A J ⟨0, by simp [J]⟩ 0 = 0 := by
      rw [h0]
      rfl
    simp [A] at h00
  · have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two]
    nlinarith [norm_nonneg v]
  · ext ⟨i, hi⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    rw [restrictRows_toEuclideanLin]
    have hAv : A.toEuclideanLin v = v := by
      ext k
      simp [A]
    rw [hAv]
    rfl

end RowBlockRestrictions

/-! ### Gram determinant, vector angle, and 1D/2D projection optimality -/

section ProjectionOptimality

variable {n : ℕ}

/-- The 2 × 2 Gram determinant $\Delta(d, v) = \|d\|_2^2 \|v\|_2^2 - \langle d, v \rangle^2$ of
two vectors `d v : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gramDet (d v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖d‖ ^ 2 * ‖v‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2

/-- Definitional expansion of `gramDet`. -/
theorem gramDet_def (d v : EuclideanSpace ℝ (Fin n)) :
    gramDet d v = ‖d‖ ^ 2 * ‖v‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2 := by
  rfl

/-- By the Cauchy–Schwarz inequality, `gramDet d v` is unconditionally nonnegative. -/
theorem gramDet_nonneg (d v : EuclideanSpace ℝ (Fin n)) : 0 ≤ gramDet d v := by
  rw [gramDet_def, sub_nonneg]
  have hcs : |⟪d, v⟫_ℝ| ≤ ‖d‖ * ‖v‖ := abs_real_inner_le_norm d v
  have hsq : |⟪d, v⟫_ℝ| ^ 2 ≤ (‖d‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow] at hsq
  exact hsq

/-- A nonzero Gram determinant is strictly positive. -/
theorem gramDet_pos_of_ne_zero {d v : EuclideanSpace ℝ (Fin n)} (h : gramDet d v ≠ 0) :
    0 < gramDet d v :=
  (gramDet_nonneg d v).lt_of_ne' h

/-- If `gramDet d v ≠ 0`, then `d ≠ 0`. -/
theorem ne_zero_left_of_gramDet_ne_zero {d v : EuclideanSpace ℝ (Fin n)} (h : gramDet d v ≠ 0) :
    d ≠ 0 := by
  intro hd
  apply h
  simp [gramDet_def, hd]

/-- If `gramDet d v ≠ 0`, then `v ≠ 0`. -/
theorem ne_zero_right_of_gramDet_ne_zero {d v : EuclideanSpace ℝ (Fin n)} (h : gramDet d v ≠ 0) :
    v ≠ 0 := by
  intro hv
  apply h
  simp [gramDet_def, hv]

/-- Exact optimal step size $\alpha$ for the 2D affine projection subproblem
$\min_{\alpha, \beta} \|(x - \alpha d + \beta v) - x_*\|_2^2$. -/
noncomputable def optStepAlpha (d v x x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖v‖ ^ 2 * ⟪d, x - x_star⟫_ℝ - ⟪d, v⟫_ℝ * ⟪v, x - x_star⟫_ℝ) / gramDet d v

/-- Definitional expansion of `optStepAlpha`. -/
theorem optStepAlpha_def (d v x x_star : EuclideanSpace ℝ (Fin n)) :
    optStepAlpha d v x x_star =
      (‖v‖ ^ 2 * ⟪d, x - x_star⟫_ℝ - ⟪d, v⟫_ℝ * ⟪v, x - x_star⟫_ℝ) / gramDet d v := by
  rfl

/-- Exact optimal momentum parameter $\beta$ for the 2D affine projection subproblem
$\min_{\alpha, \beta} \|(x - \alpha d + \beta v) - x_*\|_2^2$. -/
noncomputable def optStepBeta (d v x x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪v, d⟫_ℝ * ⟪d, x - x_star⟫_ℝ - ‖d‖ ^ 2 * ⟪v, x - x_star⟫_ℝ) / gramDet d v

/-- Definitional expansion of `optStepBeta`. -/
theorem optStepBeta_def (d v x x_star : EuclideanSpace ℝ (Fin n)) :
    optStepBeta d v x x_star =
      (⟪v, d⟫_ℝ * ⟪d, x - x_star⟫_ℝ - ‖d‖ ^ 2 * ⟪v, x - x_star⟫_ℝ) / gramDet d v := by
  rfl

/-- First normal equation for the 2D optimal projection: the residual
`(x - α_* d + β_* v) - x_*` is orthogonal to `d`. -/
theorem inner_optStep_sub_eq_zero_left {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star, d⟫_ℝ = 0 := by
  have hrewrite :
      (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star =
        (x - x_star) - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v := by
    abel
  rw [hrewrite, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm d (x - x_star),
    optStepAlpha_def, optStepBeta_def, real_inner_comm d v]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hΔ]
  rw [gramDet_def]
  ring

/-- Second normal equation for the 2D optimal projection: the residual
`(x - α_* d + β_* v) - x_*` is orthogonal to `v`. -/
theorem inner_optStep_sub_eq_zero_right {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star, v⟫_ℝ = 0 := by
  have hrewrite :
      (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star =
        (x - x_star) - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v := by
    abel
  rw [hrewrite, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm v (x - x_star),
    optStepAlpha_def, optStepBeta_def, real_inner_comm d v]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hΔ]
  rw [gramDet_def]
  ring

/-- Orthogonality of the 2D projection increment and new error:
`⟪x_next - x, x_next - x_*⟫ = 0`. -/
theorem inner_optStep_diff_eq_zero {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x,
      (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star⟫_ℝ = 0 := by
  have hdiff :
      (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x =
        (-optStepAlpha d v x x_star) • d + optStepBeta d v x x_star • v := by
    rw [neg_smul]
    abel
  have hrd :
      ⟪d, (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_optStep_sub_eq_zero_left hΔ x x_star
  have hrv :
      ⟪v, (x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_optStep_sub_eq_zero_right hΔ x x_star
  rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left, hrd, hrv]
  simp

private lemma norm_sq_affine_two_decomp {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    ‖(x - α • d + β • v) - x_star‖ ^ 2 =
      ‖(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star‖ ^ 2 +
        ‖(optStepAlpha d v x x_star - α) • d + (β - optStepBeta d v x x_star) • v‖ ^ 2 := by
  let α₀ := optStepAlpha d v x x_star
  let β₀ := optStepBeta d v x x_star
  let r := (x - α₀ • d + β₀ • v) - x_star
  let w := (α₀ - α) • d + (β - β₀) • v
  have hsum : (x - α • d + β • v) - x_star = r + w := by
    simp only [r, w, sub_smul]
    abel
  have hrd : ⟪r, d⟫_ℝ = 0 := inner_optStep_sub_eq_zero_left hΔ x x_star
  have hrv : ⟪r, v⟫_ℝ = 0 := inner_optStep_sub_eq_zero_right hΔ x x_star
  have horth : ⟪r, w⟫_ℝ = 0 := by
    change ⟪r, (α₀ - α) • d + (β - β₀) • v⟫_ℝ = 0
    rw [inner_add_right, inner_smul_right, inner_smul_right, hrd, hrv]
    ring
  rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero]

/-- **Exact 2D projection optimality**: when `gramDet d v ≠ 0`, `(optStepAlpha, optStepBeta)`
achieves the global minimum of `(α, β) ↦ ‖(x - α • d + β • v) - x_*‖^2`. -/
theorem isLeast_norm_sq_affine_two {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      (Set.range fun p : ℝ × ℝ ↦ ‖(x - p.1 • d + p.2 • v) - x_star‖ ^ 2)
      (‖(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star‖ ^ 2) := by
  refine ⟨⟨(optStepAlpha d v x x_star, optStepBeta d v x x_star), rfl⟩, ?_⟩
  rintro _ ⟨⟨α, β⟩, rfl⟩
  dsimp only
  rw [norm_sq_affine_two_decomp hΔ x x_star α β]
  linarith [sq_nonneg ‖(optStepAlpha d v x x_star - α) • d + (β - optStepBeta d v x x_star) • v‖]

/-- **Uniqueness of the 2D projection minimizer**: when `gramDet d v ≠ 0`, any `(α, β)` attaining
objective value at most that of `(optStepAlpha, optStepBeta)` equals
`(optStepAlpha, optStepBeta)`. -/
theorem eq_optStep_of_norm_sq_affine_two_le {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) {α β : ℝ}
    (hle : ‖(x - α • d + β • v) - x_star‖ ^ 2 ≤
      ‖(x - optStepAlpha d v x x_star • d + optStepBeta d v x x_star • v) - x_star‖ ^ 2) :
    α = optStepAlpha d v x x_star ∧ β = optStepBeta d v x x_star := by
  rw [norm_sq_affine_two_decomp hΔ x x_star α β] at hle
  set a := optStepAlpha d v x x_star - α
  set b := β - optStepBeta d v x x_star
  have hnorm0 : ‖a • d + b • v‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hw0 : a • d + b • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have h1 : a * ‖d‖ ^ 2 + b * ⟪d, v⟫_ℝ = 0 := by
    have h := congr_arg (fun z ↦ ⟪z, d⟫_ℝ) hw0
    simp only [inner_add_left, inner_smul_left, inner_zero_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq] at h
    rwa [real_inner_comm d v] at h
  have h2 : a * ⟪d, v⟫_ℝ + b * ‖v‖ ^ 2 = 0 := by
    have h := congr_arg (fun z ↦ ⟪z, v⟫_ℝ) hw0
    simp only [inner_add_left, inner_smul_left, inner_zero_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq] at h
    exact h
  have haΔ : a * gramDet d v = 0 := by
    rw [gramDet_def]
    calc
      a * (‖d‖ ^ 2 * ‖v‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2)
        = (a * ‖d‖ ^ 2 + b * ⟪d, v⟫_ℝ) * ‖v‖ ^ 2 - (a * ⟪d, v⟫_ℝ + b * ‖v‖ ^ 2) * ⟪d, v⟫_ℝ := by
          ring
      _ = 0 := by rw [h1, h2]; ring
  have hbΔ : b * gramDet d v = 0 := by
    rw [gramDet_def]
    calc
      b * (‖d‖ ^ 2 * ‖v‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2)
        = (a * ⟪d, v⟫_ℝ + b * ‖v‖ ^ 2) * ‖d‖ ^ 2 - (a * ‖d‖ ^ 2 + b * ⟪d, v⟫_ℝ) * ⟪d, v⟫_ℝ := by
          ring
      _ = 0 := by rw [h1, h2]; ring
  have ha0 : a = 0 := (mul_eq_zero.mp haΔ).resolve_right hΔ
  have hb0 : b = 0 := (mul_eq_zero.mp hbΔ).resolve_right hΔ
  exact ⟨by linarith, by linarith⟩

/-- Normal equation for the 1D optimal projection: when `d ≠ 0`,
`⟪(x - (⟪d, x - x_*⟫ / ‖d‖^2) • d) - x_*, d⟫ = 0`. -/
theorem inner_optStepOne_sub_eq_zero {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪(x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star, d⟫_ℝ = 0 := by
  have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hrewrite :
      (x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star =
        (x - x_star) - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d := by
    abel
  rw [hrewrite, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm d (x - x_star)]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hd2]
  ring

/-- Orthogonality of the 1D projection increment and new error:
`⟪x_next - x, x_next - x_*⟫ = 0`. -/
theorem inner_optStepOne_diff_eq_zero {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪(x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x,
      (x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star⟫_ℝ = 0 := by
  have hdiff :
      (x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x =
        (-(⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2)) • d := by
    rw [neg_smul]
    abel
  have hrd : ⟪d, (x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_optStepOne_sub_eq_zero hd x x_star
  rw [hdiff, inner_smul_left, hrd]
  simp

private lemma norm_sq_affine_one_decomp {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ‖(x - α • d) - x_star‖ ^ 2 =
      ‖(x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star‖ ^ 2 +
        (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2 - α) ^ 2 * ‖d‖ ^ 2 := by
  let α₀ := ⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2
  let r := (x - α₀ • d) - x_star
  have hsum : (x - α • d) - x_star = r + (α₀ - α) • d := by
    simp only [r, sub_smul]
    abel
  have hrd : ⟪r, d⟫_ℝ = 0 := inner_optStepOne_sub_eq_zero hd x x_star
  have horth : ⟪r, (α₀ - α) • d⟫_ℝ = 0 := by
    rw [inner_smul_right, hrd, mul_zero]
  rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- **Exact 1D projection optimality**: when `d ≠ 0`, `α_* = ⟪d, x - x_*⟫ / ‖d‖^2` achieves the
global minimum of `α ↦ ‖(x - α • d) - x_*‖^2`. -/
theorem isLeast_norm_sq_affine_one {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      (Set.range fun α : ℝ ↦ ‖(x - α • d) - x_star‖ ^ 2)
      (‖(x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star‖ ^ 2) := by
  refine ⟨⟨⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [norm_sq_affine_one_decomp hd x x_star α]
  nlinarith [sq_nonneg (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2 - α), sq_nonneg ‖d‖]

/-- **Uniqueness of the 1D projection minimizer**: when `d ≠ 0`, any `α` attaining objective value
at most that of `⟪d, x - x_*⟫ / ‖d‖^2` equals `⟪d, x - x_*⟫ / ‖d‖^2`. -/
theorem eq_optStepOne_of_norm_sq_affine_one_le {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hle : ‖(x - α • d) - x_star‖ ^ 2 ≤
      ‖(x - (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2) • d) - x_star‖ ^ 2) :
    α = ⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2 := by
  rw [norm_sq_affine_one_decomp hd x x_star α] at hle
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hsq0 : (⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2 - α) ^ 2 * ‖d‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (mul_nonneg (sq_nonneg _) hd2.le)
  have hdiff0 : ⟪d, x - x_star⟫_ℝ / ‖d‖ ^ 2 - α = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_right hd2.ne')
  linarith

/-- The Euclidean angle $\theta(d, v) = \arccos(\langle d, v \rangle / (\|d\|_2 \|v\|_2))$
between two vectors `d v : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecAngle (d v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (⟪d, v⟫_ℝ / (‖d‖ * ‖v‖))

/-- Definitional expansion of `vecAngle`. -/
theorem vecAngle_def (d v : EuclideanSpace ℝ (Fin n)) :
    vecAngle d v = Real.arccos (⟪d, v⟫_ℝ / (‖d‖ * ‖v‖)) := by
  rfl

/-- When `gramDet d v ≠ 0`, `cos (vecAngle d v) = ⟪d, v⟫ / (‖d‖ * ‖v‖)`. -/
theorem cos_vecAngle {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0) :
    Real.cos (vecAngle d v) = ⟪d, v⟫_ℝ / (‖d‖ * ‖v‖) := by
  have hpos : 0 < ‖d‖ * ‖v‖ :=
    mul_pos (norm_pos_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ))
      (norm_pos_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ))
  have hbounds := abs_le.mp (abs_real_inner_le_norm d v)
  rw [vecAngle_def]
  refine Real.cos_arccos ?_ ?_
  · rw [le_div_iff₀ hpos, neg_one_mul]
    exact hbounds.1
  · rw [div_le_iff₀ hpos, one_mul]
    exact hbounds.2

/-- When `gramDet d v ≠ 0`, `sin (vecAngle d v) ^ 2 = gramDet d v / (‖d‖ ^ 2 * ‖v‖ ^ 2)`. -/
theorem sin_sq_vecAngle {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0) :
    Real.sin (vecAngle d v) ^ 2 = gramDet d v / (‖d‖ ^ 2 * ‖v‖ ^ 2) := by
  have hpos : 0 < ‖d‖ * ‖v‖ :=
    mul_pos (norm_pos_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ))
      (norm_pos_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ))
  have hd2v2 : ‖d‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := by
    rw [← mul_pow]
    exact pow_ne_zero 2 hpos.ne'
  rw [Real.sin_sq, cos_vecAngle hΔ, gramDet_def, div_pow, mul_pow, one_sub_div hd2v2]

/-- When `gramDet d v ≠ 0`, `0 < sin (vecAngle d v) ^ 2`. -/
theorem sin_sq_vecAngle_pos {d v : EuclideanSpace ℝ (Fin n)} (hΔ : gramDet d v ≠ 0) :
    0 < Real.sin (vecAngle d v) ^ 2 := by
  rw [sin_sq_vecAngle hΔ]
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ))
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ))
  exact div_pos (gramDet_pos_of_ne_zero hΔ) (mul_pos hd2 hv2)

/-- Unconditionally, `sin (vecAngle d v) ^ 2 ≤ 1`. -/
theorem sin_sq_vecAngle_le_one (d v : EuclideanSpace ℝ (Fin n)) :
    Real.sin (vecAngle d v) ^ 2 ≤ 1 :=
  Real.sin_sq_le_one (vecAngle d v)

/-- Trigonometric identity rewriting `(1 - 2η + cot² θ) / sin² θ` in terms of `sin² θ`. -/
theorem one_sub_two_mul_add_cot_sq_div_sin_sq {d v : EuclideanSpace ℝ (Fin n)}
    (hΔ : gramDet d v ≠ 0) (η : ℝ) :
    (1 - 2 * η + (Real.cos (vecAngle d v) / Real.sin (vecAngle d v)) ^ 2) /
        Real.sin (vecAngle d v) ^ 2 =
      (1 - 2 * η * Real.sin (vecAngle d v) ^ 2) / (Real.sin (vecAngle d v) ^ 2) ^ 2 := by
  have hsin_sq_pos : 0 < Real.sin (vecAngle d v) ^ 2 := sin_sq_vecAngle_pos hΔ
  have hsin_ne : Real.sin (vecAngle d v) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsin_sq_pos
    exact lt_irrefl 0 hsin_sq_pos
  have hpyth : Real.cos (vecAngle d v) ^ 2 + Real.sin (vecAngle d v) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (vecAngle d v)
  field_simp [hsin_ne]
  nlinarith [hpyth]

/-- Monotonicity of `s ↦ (1 - 2 * η * s) / s ^ 2` on `(0, 1]` for `0 ≤ η < 1 / 2`. -/
theorem div_one_sub_two_mul_le_of_le {η s γ : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hs : 0 < s) (hsγ : s ≤ γ) (hγ : γ ≤ 1) :
    (1 - 2 * η * γ) / γ ^ 2 ≤ (1 - 2 * η * s) / s ^ 2 := by
  have hγ_pos : 0 < γ := hs.trans_le hsγ
  have hsγ_pos : 0 < s * γ := mul_pos hs hγ_pos
  have h2η : 0 ≤ 2 * η := mul_nonneg zero_le_two hη₀
  rw [div_le_div_iff₀ (sq_pos_of_pos hγ_pos) (sq_pos_of_pos hs)]
  have h1 : 2 * η * (s * γ) ≤ 1 * (s * γ) :=
    mul_le_mul_of_nonneg_right (by linarith) hsγ_pos.le
  have h2 : s * γ ≤ s * 1 := mul_le_mul_of_nonneg_left hγ hs.le
  have hfac : 0 ≤ (γ - s) * (γ + s - 2 * η * s * γ) :=
    mul_nonneg (sub_nonneg.mpr hsγ) (by linarith)
  nlinarith [hfac, h2η]

end ProjectionOptimality

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
