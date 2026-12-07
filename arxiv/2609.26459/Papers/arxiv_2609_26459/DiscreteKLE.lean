module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Finite Discrete Karhunen--Loève Expansion and Tensor-Grid Covariance Reduction

Formalizes equispaced tensor grids, equal-volume piecewise-constant Galerkin reduction, the finite
discrete Karhunen--Loève expansion (KLE), the Gaussian i.i.d. specialization, truncated
mean-square error and top-eigenmode optimality, the Toeplitz structure of stationary covariance
matrices on equispaced tensor grids, and counterexamples where non-stationary kernels or
non-equispaced / partially-equispaced meshes break BTTB shift invariance.

## Main declarations

- **Tensor grids**: `TensorGrid`, `TensorGrid.GridIdx`, `TensorGrid.instNonemptyGridIdx`,
  `TensorGrid.cellCount`, `TensorGrid.cellCount_pos`, `TensorGrid.card_gridIdx`,
  `TensorGrid.cellPoint`, `TensorGrid.cellPoint_injective`, `TensorGrid.cellPointEuclid`,
  `TensorGrid.cellPointEuclid_injective`, `TensorGrid.cellVolume`, `TensorGrid.cellVolume_pos`,
  `TensorGrid.unitGrid1D`, `TensorGrid.grid2x3`, `TensorGrid.grid48x48`, `TensorGrid.grid8x8x8`.
- **Galerkin reduction**: `TensorGrid.massMatrix`, `TensorGrid.galerkinCovMatrix`,
  `TensorGrid.galerkinCovMatrix_mulVec_eq_smul_massMatrix_iff`,
  `TensorGrid.dotProduct_smul_massMatrix_mulVec_smul`.
- **Spectral decomposition & discrete KLE**: `posSemidef_toEuclideanLin_eigenvectorBasis`,
  `posSemidef_toEuclideanLin_eq_sum_eigenvalues`, `posSemidef_mulVec_eq_sum_eigenvalues`,
  `posSemidef_apply_eq_sum_eigenvalues`, `posSemidef_trace_eq_sum_eigenvalues`,
  `posSemidef_sum_inner_toEuclideanLin_le_sum_topEigenIdx`, `kleScore`,
  `covariance_inner_eigenvectorBasis`, `variance_inner_eigenvectorBasis`, `covariance_kleScore`,
  `variance_kleScore`, `ae_eq_sum_kleScore`.
- **Gaussian KLE specialization**:
  `iIndepFun_kleScore_of_hasLaw_multivariateGaussian`,
  `hasLaw_kleScore_of_hasLaw_multivariateGaussian`,
  `ae_eq_sum_kleScore_of_hasLaw_multivariateGaussian`.
- **Truncated MSE & optimality**: `topEigenIdx`, `card_topEigenIdx`,
  `integral_norm_sub_sum_eigenvectorBasis_sq`, `integral_norm_sub_topEigenIdx_sq_le`,
  `integral_norm_sub_starProjection_sq`, `integral_norm_sub_topEigenIdx_sq_le_starProjection`.
- **Stationary covariance, Toeplitz & scope counterexamples**: `TensorGrid.stationaryCovMatrix`,
  `TensorGrid.stationaryCovMatrix_shift_invariant`, `TensorGrid.stationaryCovMatrix_isSymm_of_even`,
  `TensorGrid.stationaryCovMatrix_posSemidef_of_isPositiveDefiniteSub`,
  `TensorGrid.stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub`,
  `TensorGrid.finOneGridIdxEquiv`, `TensorGrid.stationaryCovMatrix_finOne_eq_toeplitzMatrix`,
  `TensorGrid.nonstationaryLinearCovMatrix`, `TensorGrid.nonstationaryLinearCovMatrix_posSemidef`,
  `TensorGrid.not_exists_stationaryCovMatrix_nonstationaryLinear`, `rationalStationaryKernel`,
  `nonuniformGrid1DPoints`, `nonuniformGrid1D_not_toeplitz`, `partiallyEquispaced2DPoints`,
  `partiallyEquispaced2D_not_shiftInvariant`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 1 (lines 72--113), Section 2 (lines 183--196),
  and Section 4 (lines 508--513).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal

private lemma inv_sqrt_mul_mul_inv_sqrt {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * (x * (Real.sqrt x)⁻¹) = 1 := by
  rw [mul_comm x, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']


/-! ### Equispaced Tensor Grids -/

/-- A `d`-dimensional equispaced tensor grid with positive cell counts `shape k` and positive
spacings `spacing k` along each coordinate axis `k : Fin d`. -/
@[ext]
structure TensorGrid (d : ℕ) where
  /-- Number of cells along each coordinate axis. -/
  shape : Fin d → ℕ
  /-- Every coordinate axis has at least one cell. -/
  shape_pos : ∀ k, 0 < shape k
  /-- Uniform grid spacing along each coordinate axis. -/
  spacing : Fin d → ℝ
  /-- Every coordinate axis has strictly positive grid spacing. -/
  spacing_pos : ∀ k, 0 < spacing k

namespace TensorGrid

/-- Multi-index type labeling the cells of a `d`-dimensional equispaced tensor grid. -/
abbrev GridIdx {d : ℕ} (grid : TensorGrid d) : Type := (k : Fin d) → Fin (grid.shape k)

/-- Every equispaced tensor grid has at least one cell index (the origin cell `0`). -/
instance instNonemptyGridIdx {d : ℕ} (grid : TensorGrid d) : Nonempty (GridIdx grid) :=
  ⟨fun k ↦ ⟨0, grid.shape_pos k⟩⟩

/-- Total number of cells `N = ∏ k, shape k` in the tensor grid. -/
@[expose] def cellCount {d : ℕ} (grid : TensorGrid d) : ℕ := ∏ k, grid.shape k
theorem cellCount_def {d : ℕ} (grid : TensorGrid d) : grid.cellCount = ∏ k, grid.shape k := rfl
/-- The total cell count of any tensor grid is strictly positive. -/
theorem cellCount_pos {d : ℕ} (grid : TensorGrid d) : 0 < grid.cellCount :=
  Finset.prod_pos fun k _ ↦ grid.shape_pos k
/-- The cardinality of `GridIdx grid` equals `grid.cellCount`. -/
theorem card_gridIdx {d : ℕ} (grid : TensorGrid d) :
    Fintype.card (GridIdx grid) = grid.cellCount := by
  rw [cellCount_def grid]; simp [GridIdx]

/-- Physical grid coordinate `x_i = (i_0 h_0, ..., i_{d-1} h_{d-1})` of cell `i` in `Fin d → ℝ`.
-/
@[expose] def cellPoint {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid) : Fin d → ℝ :=
  fun k ↦ (i k : ℝ) * grid.spacing k

theorem cellPoint_def {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid) :
    grid.cellPoint i = fun k ↦ (i k : ℝ) * grid.spacing k := rfl

@[simp, grind =] theorem cellPoint_apply {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid)
    (k : Fin d) : grid.cellPoint i k = (i k : ℝ) * grid.spacing k := rfl

/-- Distinct grid multi-indices map to distinct physical grid points in `Fin d → ℝ`. -/
theorem cellPoint_injective {d : ℕ} (grid : TensorGrid d) : Function.Injective grid.cellPoint := by
  intro i j hij; ext k
  have hk := congrFun hij k; simp only [cellPoint_apply] at hk
  exact Nat.cast_injective (mul_right_cancel₀ (grid.spacing_pos k).ne' hk)

/-- Physical grid coordinate of cell `i` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def cellPointEuclid {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (grid.cellPoint i)

theorem cellPointEuclid_def {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid) :
    grid.cellPointEuclid i = WithLp.toLp 2 (grid.cellPoint i) := rfl

@[simp, grind =] theorem cellPointEuclid_apply {d : ℕ} (grid : TensorGrid d) (i : GridIdx grid)
    (k : Fin d) : grid.cellPointEuclid i k = (i k : ℝ) * grid.spacing k := rfl

/-- Distinct grid multi-indices map to distinct Euclidean grid points. -/
theorem cellPointEuclid_injective {d : ℕ} (grid : TensorGrid d) :
    Function.Injective grid.cellPointEuclid :=
  (WithLp.toLp_injective 2).comp grid.cellPoint_injective

/-- Common cell volume `V = ∏ k, spacing k` shared by every cell of the equispaced tensor grid. -/
@[expose] def cellVolume {d : ℕ} (grid : TensorGrid d) : ℝ := ∏ k, grid.spacing k

theorem cellVolume_def {d : ℕ} (grid : TensorGrid d) : grid.cellVolume = ∏ k, grid.spacing k := rfl

/-- The common cell volume of any tensor grid is strictly positive. -/
theorem cellVolume_pos {d : ℕ} (grid : TensorGrid d) : 0 < grid.cellVolume :=
  Finset.prod_pos fun k _ ↦ grid.spacing_pos k

/-- The 1D unit-cell tensor grid (`1` cell of spacing `1`). -/
@[expose] def unitGrid1D : TensorGrid 1 :=
  ⟨![1], fun k ↦ by fin_cases k; norm_num, ![1], fun k ↦ by fin_cases k; norm_num⟩

/-- A non-square, anisotropic 2D tensor grid of shape `2 × 3` on `[0, 1]^2`. -/
@[expose] noncomputable def grid2x3 : TensorGrid 2 :=
  ⟨![2, 3], fun k ↦ by fin_cases k <;> norm_num, ![1 / 2, 1 / 3],
    fun k ↦ by fin_cases k <;> norm_num⟩

/-- The `48 × 48` 2D tensor grid on `[0, 1]^2` (`N = 2304` cells). -/
@[expose] noncomputable def grid48x48 : TensorGrid 2 :=
  ⟨![48, 48], fun k ↦ by fin_cases k <;> norm_num, ![1 / 48, 1 / 48],
    fun k ↦ by fin_cases k <;> norm_num⟩

/-- The `8 × 8 × 8` 3D tensor grid on `[0, 1]^3` (`N = 512` cells). -/
@[expose] noncomputable def grid8x8x8 : TensorGrid 3 :=
  ⟨![8, 8, 8], fun k ↦ by fin_cases k <;> norm_num, ![1 / 8, 1 / 8, 1 / 8],
    fun k ↦ by fin_cases k <;> norm_num⟩

@[simp, grind =] theorem unitGrid1D_shape (k : Fin 1) : unitGrid1D.shape k = 1 := by
  fin_cases k; rfl
@[simp, grind =] theorem unitGrid1D_spacing (k : Fin 1) : unitGrid1D.spacing k = 1 := by
  fin_cases k; rfl
@[simp, grind =] theorem unitGrid1D_cellCount : unitGrid1D.cellCount = 1 := by
  simp [cellCount_def, unitGrid1D]
@[simp, grind =] theorem unitGrid1D_cellVolume : unitGrid1D.cellVolume = 1 := by
  simp [cellVolume_def, unitGrid1D]

theorem grid2x3_shape_def : grid2x3.shape = ![2, 3] := rfl
theorem grid2x3_spacing_def : grid2x3.spacing = ![1 / 2, 1 / 3] := rfl
@[simp, grind =] theorem grid2x3_shape_zero : grid2x3.shape 0 = 2 := rfl
@[simp, grind =] theorem grid2x3_shape_one : grid2x3.shape 1 = 3 := rfl
@[simp, grind =] theorem grid2x3_spacing_zero : grid2x3.spacing 0 = 1 / 2 := rfl
@[simp, grind =] theorem grid2x3_spacing_one : grid2x3.spacing 1 = 1 / 3 := rfl
@[simp, grind =] theorem grid2x3_cellCount : grid2x3.cellCount = 6 := by
  simp [cellCount_def, grid2x3]
@[simp, grind =] theorem grid2x3_cellVolume : grid2x3.cellVolume = 1 / 6 := by
  simp only [cellVolume_def, grid2x3, Fin.prod_univ_two, cons_val_zero, cons_val_one]; norm_num

@[simp, grind =] theorem grid48x48_shape (k : Fin 2) : grid48x48.shape k = 48 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid48x48_spacing (k : Fin 2) : grid48x48.spacing k = 1 / 48 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid48x48_cellCount : grid48x48.cellCount = 2304 := by
  simp [cellCount_def, grid48x48]
@[simp, grind =] theorem grid48x48_cellVolume : grid48x48.cellVolume = 1 / 2304 := by
  simp only [cellVolume_def, grid48x48, Fin.prod_univ_two, cons_val_zero, cons_val_one]; norm_num

@[simp, grind =] theorem grid8x8x8_shape (k : Fin 3) : grid8x8x8.shape k = 8 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid8x8x8_spacing (k : Fin 3) : grid8x8x8.spacing k = 1 / 8 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid8x8x8_cellCount : grid8x8x8.cellCount = 512 := by
  simp [cellCount_def, grid8x8x8, Fin.prod_univ_three]
@[simp, grind =] theorem grid8x8x8_cellVolume : grid8x8x8.cellVolume = 1 / 512 := by
  simp only [cellVolume_def, grid8x8x8, Fin.prod_univ_three, cons_val_zero, cons_val_one,
    cons_val_two]; norm_num

/-! ### Equal-Volume Piecewise-Constant Galerkin KLE Reduction -/

/-- Piecewise-constant finite-element mass matrix `M = V • 1` for an equispaced tensor grid with
uniform cell volume `V = grid.cellVolume`. -/
@[expose] def massMatrix {d : ℕ} (grid : TensorGrid d) : Matrix (GridIdx grid) (GridIdx grid) ℝ :=
  grid.cellVolume • (1 : Matrix (GridIdx grid) (GridIdx grid) ℝ)

theorem massMatrix_def {d : ℕ} (grid : TensorGrid d) :
    grid.massMatrix = grid.cellVolume • (1 : Matrix (GridIdx grid) (GridIdx grid) ℝ) := rfl

@[simp, grind =] theorem massMatrix_apply {d : ℕ} (grid : TensorGrid d) (i j : GridIdx grid) :
    grid.massMatrix i j = if i = j then grid.cellVolume else 0 := by
  simp [massMatrix, Matrix.one_apply]

/-- The equal-volume Galerkin mass matrix is positive definite. -/
theorem massMatrix_posDef {d : ℕ} (grid : TensorGrid d) : grid.massMatrix.PosDef :=
  Matrix.PosDef.one.smul grid.cellVolume_pos

/-- Piecewise-constant Galerkin covariance stiffness matrix `G = V^2 • K` associated with the
pointwise covariance matrix `K` on the equispaced tensor grid. -/
@[expose] def galerkinCovMatrix {d : ℕ} (grid : TensorGrid d)
    (K : Matrix (GridIdx grid) (GridIdx grid) ℝ) : Matrix (GridIdx grid) (GridIdx grid) ℝ :=
  (grid.cellVolume ^ 2) • K

theorem galerkinCovMatrix_def {d : ℕ} (grid : TensorGrid d)
    (K : Matrix (GridIdx grid) (GridIdx grid) ℝ) :
    grid.galerkinCovMatrix K = (grid.cellVolume ^ 2) • K := rfl

@[simp, grind =] theorem galerkinCovMatrix_apply {d : ℕ} (grid : TensorGrid d)
    (K : Matrix (GridIdx grid) (GridIdx grid) ℝ) (i j : GridIdx grid) :
    grid.galerkinCovMatrix K i j = grid.cellVolume ^ 2 * K i j := rfl

/-- The Galerkin covariance matrix inherits positive semidefiniteness from `K`. -/
theorem galerkinCovMatrix_posSemidef {d : ℕ} (grid : TensorGrid d)
    {K : Matrix (GridIdx grid) (GridIdx grid) ℝ} (hK : K.PosSemidef) :
    (grid.galerkinCovMatrix K).PosSemidef := hK.smul (sq_nonneg grid.cellVolume)

/-- Reduction of the piecewise-constant Galerkin generalized eigenproblem `G u = μ M u` on an
equal-volume equispaced tensor grid to the standard eigenproblem `K u = (μ / V) u`. -/
theorem galerkinCovMatrix_mulVec_eq_smul_massMatrix_iff {d : ℕ} (grid : TensorGrid d)
    (K : Matrix (GridIdx grid) (GridIdx grid) ℝ) (u : GridIdx grid → ℝ) (μ : ℝ) :
    grid.galerkinCovMatrix K *ᵥ u = μ • (grid.massMatrix *ᵥ u) ↔
      K *ᵥ u = (μ / grid.cellVolume) • u := by
  have hV : grid.cellVolume ≠ 0 := grid.cellVolume_pos.ne'
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [galerkinCovMatrix, massMatrix, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
  · calc (K *ᵥ u) i = (grid.cellVolume ^ 2 * (K *ᵥ u) i) / grid.cellVolume ^ 2 := by field_simp
      _ = (μ * (grid.cellVolume * u i)) / grid.cellVolume ^ 2 := by rw [hi]
      _ = μ / grid.cellVolume * u i := by field_simp
  · rw [hi]; field_simp

/-- Mass-inner-product orthonormality scaling: rescaling Euclidean-orthonormal eigenvectors by
`(√V)⁻¹` turns them into `M`-orthonormal piecewise-constant Galerkin eigenfunctions. -/
theorem dotProduct_smul_massMatrix_mulVec_smul {d : ℕ} (grid : TensorGrid d)
    (u v : GridIdx grid → ℝ) :
    dotProduct ((Real.sqrt grid.cellVolume)⁻¹ • u)
        (grid.massMatrix *ᵥ ((Real.sqrt grid.cellVolume)⁻¹ • v)) =
      dotProduct u v := by
  simp only [massMatrix, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  calc grid.cellVolume * ((Real.sqrt grid.cellVolume)⁻¹ *
          ((Real.sqrt grid.cellVolume)⁻¹ * (u ⬝ᵥ v)))
      = (Real.sqrt grid.cellVolume)⁻¹ *
          (grid.cellVolume * (Real.sqrt grid.cellVolume)⁻¹) * (u ⬝ᵥ v) := by ring
    _ = u ⬝ᵥ v := by rw [inv_sqrt_mul_mul_inv_sqrt grid.cellVolume_pos, one_mul]

end TensorGrid

/-! ### Spectral Decomposition and Trace Bounds for Covariance Matrices -/

section SpectralDecomposition

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Matrix I I ℝ}

/-- Each eigenbasis vector `u_r` is an eigenvector of `K.toEuclideanLin` with eigenvalue `λ_r`. -/
theorem posSemidef_toEuclideanLin_eigenvectorBasis (hK : K.PosSemidef) (r : I) :
    K.toEuclideanLin (hK.isHermitian.eigenvectorBasis r) =
      hK.isHermitian.eigenvalues r • hK.isHermitian.eigenvectorBasis r := by
  ext i; simpa [Matrix.toLpLin_apply] using congrFun (hK.isHermitian.mulVec_eigenvectorBasis r) i

/-- Action of a positive-semidefinite real matrix on `EuclideanSpace ℝ I` expanded in its
orthonormal eigenbasis. -/
theorem posSemidef_toEuclideanLin_eq_sum_eigenvalues (hK : K.PosSemidef)
    (v : EuclideanSpace ℝ I) : K.toEuclideanLin v =
      ∑ r : I, (hK.isHermitian.eigenvalues r *
        ⟪hK.isHermitian.eigenvectorBasis r, v⟫) • hK.isHermitian.eigenvectorBasis r := by
  let u := hK.isHermitian.eigenvectorBasis
  conv_lhs => rw [← u.sum_repr' v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [posSemidef_toEuclideanLin_eigenvectorBasis hK r, smul_smul, mul_comm]

/-- Action of a positive-semidefinite real matrix on `I → ℝ` expanded in its eigenbasis. -/
theorem posSemidef_mulVec_eq_sum_eigenvalues (hK : K.PosSemidef) (v : I → ℝ) :
    K *ᵥ v = ∑ r : I, (hK.isHermitian.eigenvalues r *
        dotProduct (hK.isHermitian.eigenvectorBasis r).ofLp v) •
          (hK.isHermitian.eigenvectorBasis r).ofLp := by
  ext i
  simpa [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    congrArg (fun x : EuclideanSpace ℝ I ↦ x i)
      (posSemidef_toEuclideanLin_eq_sum_eigenvalues hK (WithLp.toLp 2 v))

/-- Exact spectral decomposition `K i j = ∑ r, λ_r * u_r i * u_r j`. -/
theorem posSemidef_apply_eq_sum_eigenvalues (hK : K.PosSemidef) (i j : I) :
    K i j = ∑ r : I, hK.isHermitian.eigenvalues r *
        hK.isHermitian.eigenvectorBasis r i * hK.isHermitian.eigenvectorBasis r j := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_assoc, mul_comm, mul_left_comm] using
    congrArg (fun M : Matrix I I ℝ ↦ M i j) hK.isHermitian.spectral_theorem

/-- Spectral expansion of the bilinear form `⟪x, K.toEuclideanLin y⟫`. -/
theorem posSemidef_inner_toEuclideanLin_eq_sum_eigenvalues (hK : K.PosSemidef)
    (x y : EuclideanSpace ℝ I) :
    ⟪x, K.toEuclideanLin y⟫ = ∑ r : I, hK.isHermitian.eigenvalues r *
        ⟪x, hK.isHermitian.eigenvectorBasis r⟫ * ⟪y, hK.isHermitian.eigenvectorBasis r⟫ := by
  rw [posSemidef_toEuclideanLin_eq_sum_eigenvalues hK y, inner_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (hK.isHermitian.eigenvectorBasis r) y]; ring

/-- The trace of a positive-semidefinite real matrix equals the sum of its eigenvalues. -/
theorem posSemidef_trace_eq_sum_eigenvalues (hK : K.PosSemidef) :
    K.trace = ∑ r : I, hK.isHermitian.eigenvalues r := by
  simpa using hK.isHermitian.trace_eq_sum_eigenvalues

end SpectralDecomposition

/-! ### Top-`m` Eigenmode Selection and Ky Fan Trace Bound -/

section TopEigenIdx

/-- Indices of the top `min m |I|` eigenvalues in the canonical decreasing eigenvalue ordering
`Matrix.IsHermitian.eigenvalues₀`. -/
@[expose] noncomputable def topEigenIdx (I : Type*) [Fintype I] (m : ℕ) : Finset I :=
  Finset.univ.filter fun r : I ↦
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm r : ℕ) < m

theorem topEigenIdx_def (I : Type*) [Fintype I] (m : ℕ) :
    topEigenIdx I m = Finset.univ.filter fun r : I ↦
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm r : ℕ) < m := rfl

@[simp, grind =]
theorem mem_topEigenIdx {I : Type*} [Fintype I] (m : ℕ) (r : I) :
    r ∈ topEigenIdx I m ↔
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm r : ℕ) < m := by
  simp [topEigenIdx]

/-- The cardinality of `topEigenIdx I m` is `min m (Fintype.card I)`. -/
theorem card_topEigenIdx (I : Type*) [Fintype I] (m : ℕ) :
    (topEigenIdx I m).card = min m (Fintype.card I) := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  have heq : (topEigenIdx I m).card =
      (Finset.univ.filter fun k : Fin (Fintype.card I) ↦ (k : ℕ) < m).card :=
    Finset.card_equiv e.symm (fun r ↦ by simp [topEigenIdx, e])
  rw [heq]
  refine (Finset.card_bij (fun (k : Fin (Fintype.card I)) _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hk).2 k.isLt))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, (lt_min_iff.mp (Finset.mem_range.mp hn)).2⟩,
      by simp [(lt_min_iff.mp (Finset.mem_range.mp hn)).1], rfl⟩)).trans (Finset.card_range _)

end TopEigenIdx

/-- **Ky Fan trace inequality** for a positive-semidefinite real matrix: the total Rayleigh
energy `∑ j, ⟪v j, K.toEuclideanLin (v j)⟫` of any orthonormal family `{v_j}` of size at most
`m` is bounded above by the sum of the top `m` eigenvalues of `K`. -/
theorem posSemidef_sum_inner_toEuclideanLin_le_sum_topEigenIdx {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] {K : Matrix I I ℝ} (hK : K.PosSemidef) {m : ℕ}
    {v : J → EuclideanSpace ℝ I} (hv : Orthonormal ℝ v) (hcard : Fintype.card J ≤ m) :
    ∑ j : J, ⟪v j, K.toEuclideanLin (v j)⟫ ≤
      ∑ r ∈ topEigenIdx I m, hK.isHermitian.eigenvalues r := by
  let N := Fintype.card I
  let e : Fin N ≃ I := Fintype.equivOfCardEq (Fintype.card_fin N)
  let lam0 : Fin N → ℝ := hK.isHermitian.eigenvalues₀
  let b : Fin N → EuclideanSpace ℝ I := fun k ↦ hK.isHermitian.eigenvectorBasis (e k)
  let S₀ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m
  let w : Fin N → ℝ := fun k ↦ ∑ j : J, ⟪v j, b k⟫ ^ 2
  have heig : ∀ k, hK.isHermitian.eigenvalues (e k) = lam0 k := fun k ↦ by
    simp [Matrix.IsHermitian.eigenvalues, lam0, e]
  have hw_le_one : ∀ k, w k ≤ 1 := fun k ↦ by
    have hbessel := hv.sum_inner_products_le (b k) (s := Finset.univ)
    simpa [w, b, hK.isHermitian.eigenvectorBasis.orthonormal.1 (e k)] using hbessel
  have hw_sum : ∑ k : Fin N, w k = (Fintype.card J : ℝ) := by
    calc ∑ k : Fin N, w k = ∑ j : J, ∑ k : Fin N, ⟪v j, b k⟫ ^ 2 := Finset.sum_comm
      _ = ∑ j : J, ∑ r : I, ⟪v j, hK.isHermitian.eigenvectorBasis r⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ j : J, ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hK.isHermitian.eigenvectorBasis.sum_sq_inner_left (v j)
      _ = (Fintype.card J : ℝ) := by simp [hv.norm_eq_one]
  have hlhs : ∑ j : J, ⟪v j, K.toEuclideanLin (v j)⟫ = ∑ k : Fin N, lam0 k * w k := by
    calc ∑ j : J, ⟪v j, K.toEuclideanLin (v j)⟫
          = ∑ j : J, ∑ r : I, hK.isHermitian.eigenvalues r *
              ⟪v j, hK.isHermitian.eigenvectorBasis r⟫ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [posSemidef_inner_toEuclideanLin_eq_sum_eigenvalues hK]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ j : J, ∑ k : Fin N, lam0 k * ⟪v j, b k⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦
          (Fintype.sum_equiv e _ _ fun k ↦ by simp only [heig, b]).symm
      _ = ∑ k : Fin N, lam0 k * w k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have himg : topEigenIdx I m = S₀.image e := by
    ext r; simp only [mem_topEigenIdx, Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hr ↦ ⟨e.symm r, hr, e.apply_symm_apply r⟩,
      fun ⟨k, hk, hkr⟩ ↦ by subst hkr; simpa [e] using hk⟩
  have hrhs : ∑ r ∈ topEigenIdx I m, hK.isHermitian.eigenvalues r = ∑ k ∈ S₀, lam0 k := by
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ heig k
  rw [hlhs, hrhs]
  by_cases hm : m < N
  · let t : ℝ := lam0 ⟨m, hm⟩
    have ht_nonneg : 0 ≤ t := by simpa [t, heig] using hK.eigenvalues_nonneg (e ⟨m, hm⟩)
    have hS₀_card : S₀.card = m := by
      have hc := card_topEigenIdx I m
      rw [himg, Finset.card_image_of_injective _ e.injective, min_eq_left hm.le] at hc; exact hc
    have hsplit := (Finset.sum_add_sum_compl S₀ (fun k ↦ lam0 k * w k)).symm
    have hsum_tw : t * ∑ k ∈ S₀, w k + t * ∑ k ∈ S₀ᶜ, w k = (Fintype.card J : ℝ) * t := by
      rw [← mul_add, Finset.sum_add_sum_compl, hw_sum, mul_comm]
    have hhead : (m : ℝ) * t - t * ∑ k ∈ S₀, w k ≤
        ∑ k ∈ S₀, lam0 k - ∑ k ∈ S₀, lam0 k * w k := by
      have hterm : ∀ k ∈ S₀, t * (1 - w k) ≤ lam0 k * (1 - w k) := fun k hk ↦
        mul_le_mul_of_nonneg_right
          (hK.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hk).2.le))
          (sub_nonneg.mpr (hw_le_one k))
      simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hS₀_card, mul_sub] using Finset.sum_le_sum hterm
    have htail : ∑ k ∈ S₀ᶜ, lam0 k * w k ≤ t * ∑ k ∈ S₀ᶜ, w k := by
      have hterm : ∀ k ∈ S₀ᶜ, lam0 k * w k ≤ t * w k := fun k hk ↦ by
        simp only [S₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        exact mul_le_mul_of_nonneg_right
          (hK.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hdiff_nonneg : 0 ≤ (m : ℝ) * t - (Fintype.card J : ℝ) * t := by
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard)) ht_nonneg
    linarith
  · have hS₀_univ : S₀ = Finset.univ := by
      ext k; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le k.isLt (Nat.le_of_not_lt hm)
    rw [hS₀_univ]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (by simpa [heig] using hK.eigenvalues_nonneg (e k)) (hw_le_one k)

/-! ### Finite Discrete Karhunen--Loève Expansion -/

section DiscreteKLE

variable {I Ω : Type*} [Fintype I]

/-- The `r`-th Karhunen--Loève score (normalized principal-component projection) of a random vector
`Z : Ω → EuclideanSpace ℝ I` relative to a positive-semidefinite covariance matrix `K`:
`kleScore hK Z r ω = (Real.sqrt (λ_r))⁻¹ * ⟪Z ω, u_r⟫`. -/
@[expose] noncomputable def kleScore [DecidableEq I] {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (Z : Ω → EuclideanSpace ℝ I) (r : I) (ω : Ω) : ℝ :=
  (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ * ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫

theorem kleScore_def [DecidableEq I] {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (Z : Ω → EuclideanSpace ℝ I) (r : I) :
    kleScore hK Z r = fun ω ↦ (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ *
        ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ := rfl

@[simp, grind =]
theorem kleScore_apply [DecidableEq I] {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (Z : Ω → EuclideanSpace ℝ I) (r : I) (ω : Ω) :
    kleScore hK Z r ω = (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ *
        ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ := rfl

@[fun_prop] theorem measurable_kleScore [DecidableEq I] [MeasurableSpace Ω] {K : Matrix I I ℝ}
    (hK : K.PosSemidef) {Z : Ω → EuclideanSpace ℝ I} (hZ : Measurable Z) (r : I) :
    Measurable (kleScore hK Z r) := by rw [kleScore_def]; fun_prop

@[fun_prop] theorem aemeasurable_kleScore [DecidableEq I] [MeasurableSpace Ω] {P : Measure Ω}
    {K : Matrix I I ℝ} (hK : K.PosSemidef) {Z : Ω → EuclideanSpace ℝ I}
    (hZ : AEMeasurable Z P) (r : I) : AEMeasurable (kleScore hK Z r) P := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ I ↦
      (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ * ⟪x, hK.isHermitian.eigenvectorBasis r⟫) := by
    fun_prop
  rw [kleScore_def]; exact hcont.measurable.comp_aemeasurable hZ

/-- Square-integrability of `kleScore hK Z r` for square-integrable `Z`. -/
theorem memLp_kleScore [DecidableEq I] [MeasurableSpace Ω] {P : Measure Ω} {K : Matrix I I ℝ}
    (hK : K.PosSemidef) {Z : Ω → EuclideanSpace ℝ I} (hZ : MemLp Z 2 P) (r : I) :
    MemLp (kleScore hK Z r) 2 P := by
  let L : EuclideanSpace ℝ I →L[ℝ] ℝ := (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ •
    innerSL ℝ (hK.isHermitian.eigenvectorBasis r)
  have heq : (fun ω ↦ L (Z ω)) = kleScore hK Z r := by
    ext ω; simp [L, kleScore_apply, real_inner_comm]
  rw [← heq]; exact L.comp_memLp' hZ

section Projections

variable [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ I}

private lemma memLp_inner_const (hZ2 : MemLp Z 2 P) (v : EuclideanSpace ℝ I) :
    MemLp (fun ω ↦ ⟪Z ω, v⟫) 2 P := by
  rw [show (fun ω ↦ ⟪Z ω, v⟫) = fun ω ↦ (innerSL ℝ v) (Z ω) from by
      ext ω; simp [real_inner_comm]]
  exact (innerSL ℝ v).comp_memLp' hZ2

/-- Every linear projection `⟪Z ω, v⟫` of a centered integrable random vector has mean zero. -/
theorem integral_inner_eq_zero (hZ1 : Integrable Z P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (v : EuclideanSpace ℝ I) : ∫ ω, ⟪Z ω, v⟫ ∂P = 0 := by
  rw [show (fun ω ↦ ⟪Z ω, v⟫) = fun ω ↦ (innerSL ℝ v) (Z ω) from by
      ext ω; simp [real_inner_comm],
    (innerSL ℝ v).integral_comp_comm hZ1, hZ0, map_zero]

/-- Covariance between two linear projections `⟪Z ·, v⟫` and `⟪Z ·, w⟫` equals
`⟪v, K.toEuclideanLin w⟫` when `Z` has coordinate covariance matrix `K`. -/
theorem covariance_inner_eq_inner_toEuclideanLin [DecidableEq I] [IsProbabilityMeasure P]
    {K : Matrix I I ℝ} (hZ2 : MemLp Z 2 P)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    (v w : EuclideanSpace ℝ I) :
    cov[fun ω ↦ ⟪Z ω, v⟫, fun ω ↦ ⟪Z ω, w⟫; P] = ⟪v, K.toEuclideanLin w⟫ := by
  have hcoord : ∀ i : I, MemLp (fun ω ↦ Z ω i) 2 P := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ2
  have hv_eq : (fun ω ↦ ⟪Z ω, v⟫) = fun ω ↦ ∑ i : I, v i * Z ω i := by
    ext ω; simp [PiLp.inner_apply]
  have hw_eq : (fun ω ↦ ⟪Z ω, w⟫) = fun ω ↦ ∑ j : I, w j * Z ω j := by
    ext ω; simp [PiLp.inner_apply]
  rw [hv_eq, hw_eq, covariance_fun_sum_fun_sum (fun i ↦ (hcoord i).const_mul (v i))
    (fun j ↦ (hcoord j).const_mul (w j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hZcov]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end Projections

section CenteredL2

variable [DecidableEq I] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : Matrix I I ℝ} {Z : Ω → EuclideanSpace ℝ I}

/-- The KLE projections `⟪Z ·, u_r⟫` have zero mean. -/
theorem integral_inner_eigenvectorBasis_eq_zero (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (r : I) :
    ∫ ω, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ ∂P = 0 :=
  integral_inner_eq_zero (hZ2.integrable one_le_two) hZ0 (hK.isHermitian.eigenvectorBasis r)

/-- Orthogonality of the KLE projections:
`cov[fun ω ↦ ⟪Z ω, u_r⟫, fun ω ↦ ⟪Z ω, u_s⟫; P] = if r = s then λ_r else 0`. -/
theorem covariance_inner_eigenvectorBasis (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j) (r s : I) :
    cov[fun ω ↦ ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫,
        fun ω ↦ ⟪Z ω, hK.isHermitian.eigenvectorBasis s⟫; P] =
      if r = s then hK.isHermitian.eigenvalues r else 0 := by
  rw [covariance_inner_eq_inner_toEuclideanLin hZ2 hZcov,
    posSemidef_toEuclideanLin_eigenvectorBasis hK s, inner_smul_right,
    orthonormal_iff_ite.mp hK.isHermitian.eigenvectorBasis.orthonormal r s]
  split_ifs with hrs <;> simp [hrs]

/-- The variance of the `r`-th KLE projection `⟪Z ·, u_r⟫` equals the eigenvalue `λ_r`. -/
theorem variance_inner_eigenvectorBasis (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j) (r : I) :
    Var[fun ω ↦ ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫; P] =
      hK.isHermitian.eigenvalues r := by
  have hm := (memLp_inner_const hZ2 (hK.isHermitian.eigenvectorBasis r)).aestronglyMeasurable
  rw [← covariance_self hm.aemeasurable, covariance_inner_eigenvectorBasis hK hZ2 hZcov r r]; simp

/-- Every KLE score `kleScore hK Z r` of a centered square-integrable random vector has mean zero.
-/
theorem integral_kleScore_eq_zero (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (r : I) : ∫ ω, kleScore hK Z r ω ∂P = 0 := by
  simp only [kleScore_apply, integral_const_mul,
    integral_inner_eigenvectorBasis_eq_zero hK hZ2 hZ0 r, mul_zero]

/-- Active KLE scores (`0 < λ_r`, `0 < λ_s`) are uncorrelated with unit variance:
`cov[kleScore hK Z r, kleScore hK Z s; P] = if r = s then 1 else 0`. -/
theorem covariance_kleScore (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    {r s : I} (hr : 0 < hK.isHermitian.eigenvalues r) (hs : 0 < hK.isHermitian.eigenvalues s) :
    cov[kleScore hK Z r, kleScore hK Z s; P] = if r = s then 1 else 0 := by
  rw [kleScore_def hK Z r, kleScore_def hK Z s, covariance_const_mul_left,
    covariance_const_mul_right, covariance_inner_eigenvectorBasis hK hZ2 hZcov r s]
  split_ifs with hrs
  · subst hrs
    rw [mul_comm (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹, mul_assoc]
    exact inv_sqrt_mul_mul_inv_sqrt hr
  · simp

/-- Every active KLE score (`0 < λ_r`) has unit variance. -/
theorem variance_kleScore (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    {r : I} (hr : 0 < hK.isHermitian.eigenvalues r) : Var[kleScore hK Z r; P] = 1 := by
  rw [← covariance_self (aemeasurable_kleScore hK hZ2.aestronglyMeasurable.aemeasurable r),
    covariance_kleScore hK hZ2 hZcov hr hr]; simp

/-- At any zero-eigenvalue mode `λ_r = 0`, the KLE projection `⟪Z ·, u_r⟫` vanishes
`P`-almost everywhere. -/
theorem ae_eq_zero_inner_eigenvectorBasis_of_eigenvalues_eq_zero (hK : K.PosSemidef)
    (hZ2 : MemLp Z 2 P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    {r : I} (hr : hK.isHermitian.eigenvalues r = 0) :
    ∀ᵐ ω ∂P, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ = 0 := by
  have hmem := memLp_inner_const hZ2 (hK.isHermitian.eigenvectorBasis r)
  have hvar : Var[fun ω ↦ ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫; P] = 0 := by
    rw [variance_inner_eigenvectorBasis hK hZ2 hZcov r, hr]
  have hae := ae_eq_integral_of_variance_eq_zero hmem hvar
  rwa [integral_inner_eigenvectorBasis_eq_zero hK hZ2 hZ0 r] at hae

/-- **Finite Discrete Karhunen--Loève Expansion**: `P`-almost everywhere, a centered
square-integrable random vector `Z` expands in the orthonormal eigenbasis `{u_r}` of its
covariance matrix `K` with coefficients `(λ_r)^{1/2} * kleScore hK Z r` on active modes
`0 < λ_r`. -/
theorem ae_eq_sum_kleScore (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j) :
    Z =ᵐ[P] fun ω ↦ ∑ r : I, (if 0 < hK.isHermitian.eigenvalues r then
        Real.sqrt (hK.isHermitian.eigenvalues r) * kleScore hK Z r ω else 0) •
          hK.isHermitian.eigenvectorBasis r := by
  have hae_coord : ∀ r : I, ∀ᵐ ω ∂P, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ =
      if 0 < hK.isHermitian.eigenvalues r then
        Real.sqrt (hK.isHermitian.eigenvalues r) * kleScore hK Z r ω else 0 := by
    intro r; by_cases hr : 0 < hK.isHermitian.eigenvalues r
    · refine ae_of_all P fun ω ↦ ?_
      simp [kleScore_apply, hr, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
    · have hzero : hK.isHermitian.eigenvalues r = 0 :=
        le_antisymm (not_lt.mp hr) (hK.eigenvalues_nonneg r)
      filter_upwards [ae_eq_zero_inner_eigenvectorBasis_of_eigenvalues_eq_zero hK hZ2 hZ0 hZcov
        hzero] with ω hω
      simp [hr, hω]
  filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
  refine (hK.isHermitian.eigenvectorBasis.sum_repr' (Z ω)).symm.trans
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [real_inner_comm, hω r]

end CenteredL2

end DiscreteKLE

/-! ### Gaussian Specialization of the Discrete KLE -/

section GaussianKLE

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] {P : Measure Ω}
  {K : Matrix I I ℝ}

private lemma covariance_eval_of_hasLaw_multivariateGaussian (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ I} (hZ : HasLaw Z (multivariateGaussian 0 K) P) (i j : I) :
    cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j := by
  have hm : ∀ k : I, AEMeasurable (fun x : EuclideanSpace ℝ I ↦ x k)
      (multivariateGaussian 0 K) := fun k ↦ by fun_prop
  simpa using (hZ.covariance_fun_comp (hm i) (hm j)).trans
    (covariance_eval_multivariateGaussian hK i j)

/-- For a centered multivariate Gaussian random vector `Z ~ N(0, K)`, the active KLE scores
`(kleScore hK Z r.1)_{0 < λ_r}` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_kleScore_of_hasLaw_multivariateGaussian (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ I} (hZ : HasLaw Z (multivariateGaussian 0 K) P) :
    iIndepFun (fun r : {r : I // 0 < hK.isHermitian.eigenvalues r} ↦ kleScore hK Z r.1) P := by
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let L : {r : I // 0 < hK.isHermitian.eigenvalues r} → EuclideanSpace ℝ I →L[ℝ] ℝ :=
    fun r ↦ (Real.sqrt (hK.isHermitian.eigenvalues r.1))⁻¹ •
      innerSL ℝ (hK.isHermitian.eigenvectorBasis r.1)
  let Φ : EuclideanSpace ℝ I →L[ℝ] ({r : I // 0 < hK.isHermitian.eigenvalues r} → ℝ) :=
    ContinuousLinearMap.pi L
  have hgauss : HasGaussianLaw (fun ω (r : {r : I // 0 < hK.isHermitian.eigenvalues r}) ↦
      kleScore hK Z r.1 ω) P := by
    have hmap := hZ.hasGaussianLaw.map Φ
    have heq : ⇑Φ ∘ Z = fun ω r ↦ kleScore hK Z r.1 ω := by
      ext ω r; simp [Φ, L, kleScore_apply, real_inner_comm]
    rwa [heq] at hmap
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero
    (X := fun r : {r : I // 0 < hK.isHermitian.eigenvalues r} ↦ kleScore hK Z r.1)
    hgauss fun r s hrs ↦ ?_
  have hrne : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
  rw [covariance_kleScore hK hZ.hasGaussianLaw.memLp_two
    (covariance_eval_of_hasLaw_multivariateGaussian hK hZ) r.2 s.2]; simp [hrne]

/-- For a centered multivariate Gaussian random vector `Z ~ N(0, K)`, every active KLE score
(`0 < λ_r`) has the standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_kleScore_of_hasLaw_multivariateGaussian (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ I} (hZ : HasLaw Z (multivariateGaussian 0 K) P)
    {r : I} (hr : 0 < hK.isHermitian.eigenvalues r) :
    HasLaw (kleScore hK Z r) (gaussianReal 0 1) P := by
  let q : EuclideanSpace ℝ I :=
    (Real.sqrt (hK.isHermitian.eigenvalues r))⁻¹ • hK.isHermitian.eigenvectorBasis r
  have hlaw_inner : HasLaw (fun x : EuclideanSpace ℝ I ↦ ⟪q, x⟫) (gaussianReal 0 1)
      (multivariateGaussian 0 K) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 q hK]
    have hvar : ⟪q, K.toEuclideanLin q⟫ = 1 := by
      simp only [q, map_smul, inner_smul_left, inner_smul_right,
        posSemidef_toEuclideanLin_eigenvectorBasis hK r, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hK.isHermitian.eigenvectorBasis.orthonormal.1 r, one_pow,
        mul_one]
      exact inv_sqrt_mul_mul_inv_sqrt hr
    simp [hvar]
  have heq : (fun ω ↦ ⟪q, Z ω⟫) = kleScore hK Z r := by
    ext ω; simp [q, kleScore_apply, inner_smul_left, real_inner_comm]
  rw [← heq]; exact hlaw_inner.fun_comp hZ

/-- Almost-everywhere Karhunen--Loève expansion for a centered multivariate Gaussian vector
`Z ~ N(0, K)`. -/
theorem ae_eq_sum_kleScore_of_hasLaw_multivariateGaussian (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ I} (hZ : HasLaw Z (multivariateGaussian 0 K) P) :
    Z =ᵐ[P] fun ω ↦ ∑ r : I, (if 0 < hK.isHermitian.eigenvalues r then
        Real.sqrt (hK.isHermitian.eigenvalues r) * kleScore hK Z r ω else 0) •
          hK.isHermitian.eigenvectorBasis r := by
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  exact ae_eq_sum_kleScore hK hZ.hasGaussianLaw.memLp_two
    (TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hZ)
    (covariance_eval_of_hasLaw_multivariateGaussian hK hZ)

end GaussianKLE

/-! ### Truncated KLE Mean-Square Error and Top-`m` Optimality -/

section TruncatedMSE

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Matrix I I ℝ} {Z : Ω → EuclideanSpace ℝ I}

/-- **Truncated KLE MSE formula**: for any subset `S : Finset I` of retained eigenmodes, the
expected squared truncation error equals the sum of the discarded eigenvalues `∑ r ∈ Sᶜ, λ_r`. -/
theorem integral_norm_sub_sum_eigenvectorBasis_sq (hK : K.PosSemidef)
    (hZ2 : MemLp Z 2 P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j) (S : Finset I) :
    ∫ ω, ‖Z ω - ∑ r ∈ S, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ •
        hK.isHermitian.eigenvectorBasis r‖ ^ 2 ∂P = ∑ r ∈ Sᶜ, hK.isHermitian.eigenvalues r := by
  let u := hK.isHermitian.eigenvectorBasis
  have hpoint : ∀ ω, ‖Z ω - ∑ r ∈ S, ⟪Z ω, u r⟫ • u r‖ ^ 2 = ∑ r ∈ Sᶜ, ⟪Z ω, u r⟫ ^ 2 := fun ω ↦ by
    have hrepr : Z ω = ∑ r : I, ⟪Z ω, u r⟫ • u r := by
      conv_lhs => rw [← u.sum_repr' (Z ω)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm]
    have hdiff : Z ω - ∑ r ∈ S, ⟪Z ω, u r⟫ • u r = ∑ r ∈ Sᶜ, ⟪Z ω, u r⟫ • u r := by
      conv_lhs => enter [1]; rw [hrepr, ← Finset.sum_add_sum_compl S fun r ↦ ⟪Z ω, u r⟫ • u r]
      rw [add_sub_cancel_left]
    rw [hdiff, ← real_inner_self_eq_norm_sq,
      u.orthonormal.inner_sum (fun r ↦ ⟪Z ω, u r⟫) (fun r ↦ ⟪Z ω, u r⟫) Sᶜ]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [sq]
  rw [show (fun ω ↦ ‖Z ω - ∑ r ∈ S, ⟪Z ω, u r⟫ • u r‖ ^ 2) = fun ω ↦ ∑ r ∈ Sᶜ, ⟪Z ω, u r⟫ ^ 2
      from funext hpoint,
    integral_finsetSum Sᶜ fun r _ ↦ (memLp_inner_const hZ2 (u r)).integrable_sq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← variance_of_integral_eq_zero (memLp_inner_const hZ2 (u r)).aestronglyMeasurable.aemeasurable
    (integral_inner_eigenvectorBasis_eq_zero hK hZ2 hZ0 r),
    variance_inner_eigenvectorBasis hK hZ2 hZcov r]

/-- **Eigenmode subset optimality**: among all subsets `S : Finset I` of size at most `m`, the
top-`m` eigenmode set `topEigenIdx I m` minimizes the truncated KLE mean-square error. -/
theorem integral_norm_sub_topEigenIdx_sq_le (hK : K.PosSemidef) (hZ2 : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    {m : ℕ} {S : Finset I} (hS : S.card ≤ m) :
    ∫ ω, ‖Z ω - ∑ r ∈ topEigenIdx I m, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ •
        hK.isHermitian.eigenvectorBasis r‖ ^ 2 ∂P ≤
      ∫ ω, ‖Z ω - ∑ r ∈ S, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ •
        hK.isHermitian.eigenvectorBasis r‖ ^ 2 ∂P := by
  rw [integral_norm_sub_sum_eigenvectorBasis_sq hK hZ2 hZ0 hZcov (topEigenIdx I m),
    integral_norm_sub_sum_eigenvectorBasis_sq hK hZ2 hZ0 hZcov S]
  let u := hK.isHermitian.eigenvectorBasis
  have hcapture : ∑ r ∈ S, hK.isHermitian.eigenvalues r ≤
      ∑ r ∈ topEigenIdx I m, hK.isHermitian.eigenvalues r := by
    have hkf := posSemidef_sum_inner_toEuclideanLin_le_sum_topEigenIdx hK
      (v := fun r : S ↦ u r.1) (u.orthonormal.comp Subtype.val Subtype.val_injective)
      (by simpa using hS)
    have hleft : ∑ r : S, ⟪u r.1, K.toEuclideanLin (u r.1)⟫ =
        ∑ r ∈ S, hK.isHermitian.eigenvalues r := by
      rw [Finset.sum_coe_sort S fun r ↦ ⟪u r, K.toEuclideanLin (u r)⟫]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [posSemidef_toEuclideanLin_eigenvectorBasis hK r, inner_smul_right,
        real_inner_self_eq_norm_sq, u.orthonormal.1 r, one_pow, mul_one]
    rwa [hleft] at hkf
  have htot₁ := Finset.sum_add_sum_compl (topEigenIdx I m) hK.isHermitian.eigenvalues
  have htot₂ := Finset.sum_add_sum_compl S hK.isHermitian.eigenvalues
  linarith

/-- **Subspace projection MSE formula**: for any linear subspace `V` of `EuclideanSpace ℝ I`,
the expected squared distance from `Z` to its orthogonal projection `V.starProjection Z` equals
`K.trace - ∑ j, ⟪b j, K.toEuclideanLin (b j)⟫` for an orthonormal basis `b` of `V`. -/
theorem integral_norm_sub_starProjection_sq (hZ2 : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    (V : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∫ ω, ‖Z ω - V.starProjection (Z ω)‖ ^ 2 ∂P =
      K.trace - ∑ j : Fin (Module.finrank ℝ V),
        ⟪(stdOrthonormalBasis ℝ V j : EuclideanSpace ℝ I),
          K.toEuclideanLin (stdOrthonormalBasis ℝ V j : EuclideanSpace ℝ I)⟫ := by
  let b := stdOrthonormalBasis ℝ V
  have hpoint : ∀ ω, ‖Z ω - V.starProjection (Z ω)‖ ^ 2 = ‖Z ω‖ ^ 2 -
      ∑ j : Fin (Module.finrank ℝ V), ⟪Z ω, (b j : EuclideanSpace ℝ I)⟫ ^ 2 := fun ω ↦ by
    have horth : ⟪Z ω - V.starProjection (Z ω), V.starProjection (Z ω)⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (Z ω) (V.starProjection (Z ω))
        (Submodule.coe_mem _)
    have hpyth : ‖Z ω‖ ^ 2 = ‖Z ω - V.starProjection (Z ω)‖ ^ 2 + ‖V.starProjection (Z ω)‖ ^ 2 := by
      have hsq := norm_add_sq_real (Z ω - V.starProjection (Z ω)) (V.starProjection (Z ω))
      rw [sub_add_cancel, horth, mul_zero, add_zero] at hsq; exact hsq
    have hproj : ‖V.starProjection (Z ω)‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ V), ⟪Z ω, (b j : EuclideanSpace ℝ I)⟫ ^ 2 := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_inner_right]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
    linarith
  rw [show (fun ω ↦ ‖Z ω - V.starProjection (Z ω)‖ ^ 2) =
      fun ω ↦ ‖Z ω‖ ^ 2 - ∑ j : Fin (Module.finrank ℝ V), ⟪Z ω, (b j : EuclideanSpace ℝ I)⟫ ^ 2
      from funext hpoint,
    integral_sub ((memLp_two_iff_integrable_sq_norm hZ2.aestronglyMeasurable).mp hZ2)
      (integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_inner_const hZ2 (b j : EuclideanSpace ℝ I)).integrable_sq),
    integral_finsetSum Finset.univ fun j _ ↦
      (memLp_inner_const hZ2 (b j : EuclideanSpace ℝ I)).integrable_sq]
  have hnorm_Z : ∫ ω, ‖Z ω‖ ^ 2 ∂P = K.trace := by
    have hcoord_mem : ∀ i : I, MemLp (fun ω ↦ Z ω i) 2 P := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ2
    have hcoord_zero : ∀ i : I, ∫ ω, Z ω i ∂P = 0 := fun i ↦ by
      simpa [hZ0] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hZ2.integrable one_le_two)
    rw [show (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ ∑ i : I, (Z ω i) ^ 2 from
        funext fun ω ↦ EuclideanSpace.real_norm_sq_eq (Z ω),
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord_mem i).integrable_sq]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← variance_of_integral_eq_zero (hcoord_mem i).aestronglyMeasurable.aemeasurable
      (hcoord_zero i), ← covariance_self (hcoord_mem i).aestronglyMeasurable.aemeasurable,
      hZcov i i]
  rw [hnorm_Z]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem := memLp_inner_const hZ2 (b j : EuclideanSpace ℝ I)
  rw [← variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable
      (integral_inner_eq_zero (hZ2.integrable one_le_two) hZ0 (b j : EuclideanSpace ℝ I)),
    ← covariance_self hmem.aestronglyMeasurable.aemeasurable,
    covariance_inner_eq_inner_toEuclideanLin hZ2 hZcov]

/-- **Subspace optimality of the top-`m` KLE truncation (Eckart--Young--Schmidt)**: among all
linear subspaces `V` of `EuclideanSpace ℝ I` of dimension at most `m`, the top-`m` eigenmode
truncation minimizes the expected squared reconstruction error. -/
theorem integral_norm_sub_topEigenIdx_sq_le_starProjection (hK : K.PosSemidef)
    (hZ2 : MemLp Z 2 P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hZcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = K i j)
    {m : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ I)) (hV : Module.finrank ℝ V ≤ m) :
    ∫ ω, ‖Z ω - ∑ r ∈ topEigenIdx I m, ⟪Z ω, hK.isHermitian.eigenvectorBasis r⟫ •
        hK.isHermitian.eigenvectorBasis r‖ ^ 2 ∂P ≤
      ∫ ω, ‖Z ω - V.starProjection (Z ω)‖ ^ 2 ∂P := by
  rw [integral_norm_sub_sum_eigenvectorBasis_sq hK hZ2 hZ0 hZcov (topEigenIdx I m),
    integral_norm_sub_starProjection_sq hZ2 hZ0 hZcov V]
  let b := stdOrthonormalBasis ℝ V
  have hkf : ∑ j : Fin (Module.finrank ℝ V),
      ⟪(stdOrthonormalBasis ℝ V j : EuclideanSpace ℝ I),
        K.toEuclideanLin (stdOrthonormalBasis ℝ V j : EuclideanSpace ℝ I)⟫ ≤
      ∑ r ∈ topEigenIdx I m, hK.isHermitian.eigenvalues r :=
    posSemidef_sum_inner_toEuclideanLin_le_sum_topEigenIdx hK
      (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ) (by simpa using hV)
  have htr : K.trace = (∑ r ∈ topEigenIdx I m, hK.isHermitian.eigenvalues r) +
      ∑ r ∈ (topEigenIdx I m)ᶜ, hK.isHermitian.eigenvalues r := by
    rw [posSemidef_trace_eq_sum_eigenvalues hK, Finset.sum_add_sum_compl]
  linarith

end TruncatedMSE

namespace TensorGrid

/-! ### Stationary Covariance Matrices and Toeplitz Reduction on Tensor Grids -/

/-- Stationary covariance matrix `K_{ij} = c(x_i - x_j)` evaluated on the cell points of an
equispaced tensor grid `grid`. -/
@[expose] def stationaryCovMatrix {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ) :
    Matrix (GridIdx grid) (GridIdx grid) ℝ :=
  Matrix.of fun i j ↦ c (grid.cellPoint i - grid.cellPoint j)
theorem stationaryCovMatrix_def {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ) :
    grid.stationaryCovMatrix c = Matrix.of fun i j ↦ c (grid.cellPoint i - grid.cellPoint j) :=
  rfl
@[simp, grind =] theorem stationaryCovMatrix_apply {d : ℕ} (grid : TensorGrid d)
    (c : (Fin d → ℝ) → ℝ) (i j : GridIdx grid) :
    grid.stationaryCovMatrix c i j = c (grid.cellPoint i - grid.cellPoint j) := rfl

/-- Multi-level Toeplitz shift-invariance: entries of `grid.stationaryCovMatrix c` depend only on
the coordinatewise integer index displacements `(i k : ℤ) - (j k : ℤ)`. -/
theorem stationaryCovMatrix_shift_invariant {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ)
    {i₁ j₁ i₂ j₂ : GridIdx grid}
    (hdisp : ∀ k : Fin d, (i₁ k : ℤ) - (j₁ k : ℤ) = (i₂ k : ℤ) - (j₂ k : ℤ)) :
    grid.stationaryCovMatrix c i₁ j₁ = grid.stationaryCovMatrix c i₂ j₂ := by
  simp only [stationaryCovMatrix_apply]; congr 1; ext k
  have hk : ((i₁ k : ℕ) : ℝ) - (j₁ k : ℕ) = (i₂ k : ℕ) - (j₂ k : ℕ) := by exact_mod_cast hdisp k
  simp only [Pi.sub_apply, cellPoint_apply]
  calc (i₁ k : ℝ) * grid.spacing k - (j₁ k : ℝ) * grid.spacing k
        = ((i₁ k : ℝ) - (j₁ k : ℝ)) * grid.spacing k := by ring
    _ = ((i₂ k : ℝ) - (j₂ k : ℝ)) * grid.spacing k := by rw [hk]
    _ = (i₂ k : ℝ) * grid.spacing k - (j₂ k : ℝ) * grid.spacing k := by ring

/-- If `c` is even (`c (-x) = c x`), then `grid.stationaryCovMatrix c` is symmetric. -/
theorem stationaryCovMatrix_isSymm_of_even {d : ℕ} (grid : TensorGrid d) {c : (Fin d → ℝ) → ℝ}
    (hc : ∀ x, c (-x) = c x) : (grid.stationaryCovMatrix c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stationaryCovMatrix_apply,
    ← hc (grid.cellPoint i - grid.cellPoint j), neg_sub]

/-- If `c` is even (`c (-x) = c x`), then `grid.stationaryCovMatrix c` is Hermitian. -/
theorem stationaryCovMatrix_isHermitian_of_even {d : ℕ} (grid : TensorGrid d) {c : (Fin d → ℝ) → ℝ}
    (hc : ∀ x, c (-x) = c x) : (grid.stationaryCovMatrix c).IsHermitian :=
  (isHermitian_iff_isSymm).mpr (stationaryCovMatrix_isSymm_of_even grid hc)

/-- If `x ↦ (c x : ℂ)` is difference-positive-definite, `grid.stationaryCovMatrix c` is PSD. -/
theorem stationaryCovMatrix_posSemidef_of_isPositiveDefiniteSub {d : ℕ} (grid : TensorGrid d)
    {c : (Fin d → ℝ) → ℝ}
    (hc : TauCeti.IsPositiveDefiniteSub (fun x : Fin d → ℝ ↦ (c x : ℂ))) :
    (grid.stationaryCovMatrix c).PosSemidef := by
  have hreal : Matrix.PosSemidef (Matrix.of fun a b : Fin d → ℝ ↦ c (a - b)) :=
    Matrix.posSemidef_ofReal_iff.mp hc.posSemidef
  rw [stationaryCovMatrix_def]; exact hreal.submatrix grid.cellPoint

/-- If `x ↦ (c x : ℂ)` is strictly difference-positive-definite, `grid.stationaryCovMatrix c` is
positive definite. -/
theorem stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub {d : ℕ} (grid : TensorGrid d)
    {c : (Fin d → ℝ) → ℝ}
    (hc : TauCeti.IsStrictlyPositiveDefiniteSub (fun x : Fin d → ℝ ↦ (c x : ℂ))) :
    (grid.stationaryCovMatrix c).PosDef := by
  have hstrict : Matrix.IsStrictlyPosDef (fun a b : Fin d → ℝ ↦ c (a - b)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
      (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hc)
  rw [stationaryCovMatrix_def]; exact hstrict.posDef_submatrix grid.cellPoint_injective

/-- Canonical identification of 1D tensor-grid multi-indices `GridIdx grid` with
`Fin (grid.shape 0)`. -/
@[expose] def finOneGridIdxEquiv (grid : TensorGrid 1) : GridIdx grid ≃ Fin (grid.shape 0) where
  toFun i := i 0
  invFun j k := Fin.cast (congrArg grid.shape (Fin.eq_zero k).symm) j
  left_inv i := funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl
  right_inv _ := rfl
@[simp, grind =] theorem finOneGridIdxEquiv_apply (grid : TensorGrid 1) (i : GridIdx grid) :
    finOneGridIdxEquiv grid i = i 0 := rfl
@[simp, grind =] theorem finOneGridIdxEquiv_symm_apply_zero (grid : TensorGrid 1)
    (j : Fin (grid.shape 0)) : (finOneGridIdxEquiv grid).symm j 0 = j := rfl

/-- On any 1D equispaced tensor grid, `stationaryCovMatrix` agrees with `TauCeti.toeplitzMatrix`
of the displacement-sampled kernel. -/
theorem stationaryCovMatrix_finOne_eq_toeplitzMatrix (grid : TensorGrid 1)
    (c : (Fin 1 → ℝ) → ℝ) :
    (grid.stationaryCovMatrix c).submatrix (finOneGridIdxEquiv grid).symm
        (finOneGridIdxEquiv grid).symm =
      TauCeti.toeplitzMatrix (grid.shape 0)
        (fun k : ℤ ↦ c (fun _ ↦ (k : ℝ) * grid.spacing 0)) := by
  ext i j
  simp only [Matrix.submatrix_apply, stationaryCovMatrix_apply, TauCeti.toeplitzMatrix_apply]
  congr 1; ext k; obtain rfl : k = 0 := Fin.eq_zero k
  simp only [Pi.sub_apply, cellPoint_apply, finOneGridIdxEquiv_symm_apply_zero, Int.cast_sub,
    Int.cast_natCast]; ring

/-- Positive non-vacuity benchmark: the nugget kernel `x ↦ if x = 0 then 1 else 0` produces a
positive-definite stationary covariance matrix on every equispaced tensor grid. -/
theorem stationaryCovMatrix_nugget_posDef {d : ℕ} (grid : TensorGrid d) :
    (grid.stationaryCovMatrix (fun x ↦ if x = 0 then (1 : ℝ) else 0)).PosDef := by
  refine stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub grid ?_
  have heq : (fun x : Fin d → ℝ ↦ ((if x = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      fun x : Fin d → ℝ ↦ if x = 0 then (1 : ℂ) else 0 := by ext x; split_ifs <;> simp
  rw [heq]; exact TauCeti.isStrictlyPositiveDefiniteSub_ite_zero

/-- Non-stationary rank-one linear covariance matrix `K_{ij} = x_i * x_j` on a 1D tensor grid. -/
@[expose]
def nonstationaryLinearCovMatrix (grid : TensorGrid 1) : Matrix (GridIdx grid) (GridIdx grid) ℝ :=
  Matrix.of fun i j ↦ grid.cellPoint i 0 * grid.cellPoint j 0
theorem nonstationaryLinearCovMatrix_def (grid : TensorGrid 1) :
    nonstationaryLinearCovMatrix grid =
      Matrix.of fun i j ↦ grid.cellPoint i 0 * grid.cellPoint j 0 := rfl
@[simp, grind =] theorem nonstationaryLinearCovMatrix_apply (grid : TensorGrid 1)
    (i j : GridIdx grid) :
    nonstationaryLinearCovMatrix grid i j = grid.cellPoint i 0 * grid.cellPoint j 0 := rfl

/-- `K_{ij} = x_i * x_j` is genuinely positive semidefinite on every 1D tensor grid. -/
theorem nonstationaryLinearCovMatrix_posSemidef (grid : TensorGrid 1) :
    (nonstationaryLinearCovMatrix grid).PosSemidef := by
  change (Matrix.of fun i j : GridIdx grid ↦
    star (grid.cellPoint i 0) * grid.cellPoint j 0).PosSemidef
  exact TauCeti.posSemidef_rankOne (R := ℝ) (fun i : GridIdx grid ↦ grid.cellPoint i 0)

/-- Negative witness: on a `3`-cell 1D grid, `nonstationaryLinearCovMatrix` is PSD yet cannot be
realized as `grid.stationaryCovMatrix c` or `TauCeti.toeplitzMatrix 3 φ`. -/
theorem not_exists_stationaryCovMatrix_nonstationaryLinear :
    ∃ (grid : TensorGrid 1), (nonstationaryLinearCovMatrix grid).PosSemidef ∧
        (¬ ∃ c : (Fin 1 → ℝ) → ℝ, nonstationaryLinearCovMatrix grid = grid.stationaryCovMatrix c) ∧
        (¬ ∃ φ : ℤ → ℝ,
          (nonstationaryLinearCovMatrix grid).submatrix (finOneGridIdxEquiv grid).symm
            (finOneGridIdxEquiv grid).symm = TauCeti.toeplitzMatrix (grid.shape 0) φ) := by
  let grid : TensorGrid 1 :=
    ⟨![3], fun k ↦ by fin_cases k; norm_num, ![1], fun k ↦ by fin_cases k; norm_num⟩
  refine ⟨grid, nonstationaryLinearCovMatrix_posSemidef grid, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    let i₀ : GridIdx grid := fun _ ↦ ⟨0, by simp [grid]⟩
    let i₁ : GridIdx grid := fun _ ↦ ⟨1, by simp [grid]⟩
    have h00 := congrArg (fun M : Matrix (GridIdx grid) (GridIdx grid) ℝ ↦ M i₀ i₀) hc
    have h11 := congrArg (fun M : Matrix (GridIdx grid) (GridIdx grid) ℝ ↦ M i₁ i₁) hc
    have hsame : grid.stationaryCovMatrix c i₀ i₀ = grid.stationaryCovMatrix c i₁ i₁ :=
      stationaryCovMatrix_shift_invariant grid c fun k ↦ by fin_cases k; simp [i₀, i₁]
    have hval0 : nonstationaryLinearCovMatrix grid i₀ i₀ = 0 := by
      simp [nonstationaryLinearCovMatrix_apply, i₀, grid]
    have hval1 : nonstationaryLinearCovMatrix grid i₁ i₁ = 1 := by
      simp [nonstationaryLinearCovMatrix_apply, i₁, grid]
    linarith
  · rintro ⟨φ, hφ⟩
    have h00 := congrArg (fun M : Matrix (Fin (grid.shape 0)) (Fin (grid.shape 0)) ℝ ↦
      M ⟨0, by simp [grid]⟩ ⟨0, by simp [grid]⟩) hφ
    have h11 := congrArg (fun M : Matrix (Fin (grid.shape 0)) (Fin (grid.shape 0)) ℝ ↦
      M ⟨1, by simp [grid]⟩ ⟨1, by simp [grid]⟩) hφ
    simp only [Matrix.submatrix_apply, nonstationaryLinearCovMatrix_apply, cellPoint_apply,
      TauCeti.toeplitzMatrix_apply] at h00 h11
    rw [finOneGridIdxEquiv_symm_apply_zero] at h00 h11; simp [grid] at h00 h11; linarith

end TensorGrid

/-! ### Scope Counterexamples: Non-Equispaced and Partially-Equispaced Meshes -/

section ScopeCounterexamples

/-- Smooth, even rational stationary kernel `c(h) = (1 + ∑ k, (h k)^2)⁻¹` on `Fin d → ℝ`. -/
@[expose] noncomputable def rationalStationaryKernel {d : ℕ} (h : Fin d → ℝ) : ℝ :=
  (1 + ∑ k : Fin d, (h k) ^ 2)⁻¹

theorem rationalStationaryKernel_def {d : ℕ} (h : Fin d → ℝ) :
    rationalStationaryKernel h = (1 + ∑ k : Fin d, (h k) ^ 2)⁻¹ := rfl

@[simp, grind =] theorem rationalStationaryKernel_apply {d : ℕ} (h : Fin d → ℝ) :
    rationalStationaryKernel h = (1 + ∑ k : Fin d, (h k) ^ 2)⁻¹ := rfl

/-- `rationalStationaryKernel` is an even function on `Fin d → ℝ`. -/
theorem rationalStationaryKernel_even {d : ℕ} (h : Fin d → ℝ) :
    rationalStationaryKernel (-h) = rationalStationaryKernel h := by
  simp [rationalStationaryKernel_apply]

/-- Non-uniformly spaced 1D mesh `[0, 1, 3]` modeling local refinement / unstructured spacing
(`arXiv:2609.26459`, lines 510--513). -/
@[expose] def nonuniformGrid1DPoints : Fin 3 → Fin 1 → ℝ :=
  fun i _ ↦ (![0, 1, 3] : Fin 3 → ℝ) i

theorem nonuniformGrid1DPoints_def :
    nonuniformGrid1DPoints = fun i (_ : Fin 1) ↦ (![0, 1, 3] : Fin 3 → ℝ) i := rfl

@[simp, grind =] theorem nonuniformGrid1DPoints_apply (i : Fin 3) (k : Fin 1) :
    nonuniformGrid1DPoints i k = (![0, 1, 3] : Fin 3 → ℝ) i := rfl

/-- **Non-equispaced 1D mesh counterexample** (`arXiv:2609.26459`, lines 510--513): the symmetric
positive-definite covariance matrix of the stationary kernel `rationalStationaryKernel` on the
non-uniform 1D points `[0, 1, 3]` is **not** a Toeplitz matrix (`K 0 1 = 1 / 2 ≠ 1 / 5 = K 1 2`).
-/
theorem nonuniformGrid1D_not_toeplitz :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        rationalStationaryKernel (nonuniformGrid1DPoints i - nonuniformGrid1DPoints j)
    K.PosDef ∧ ¬ ∃ φ : ℤ → ℝ, K = TauCeti.toeplitzMatrix 3 φ := by
  intro K
  have hK_eq : K = Matrix.of ![![1, 1 / 2, 1 / 10], ![1 / 2, 1, 1 / 5], ![1 / 10, 1 / 5, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, rationalStationaryKernel_apply, nonuniformGrid1DPoints_apply] <;> norm_num
  have hpd : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [hK_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hquad : star x ⬝ᵥ K *ᵥ x =
          (x 0 + (1 / 2 : ℝ) * x 1 + (1 / 10 : ℝ) * x 2) ^ 2 +
            (3 / 4 : ℝ) * (x 1 + (1 / 5 : ℝ) * x 2) ^ 2 + (24 / 25 : ℝ) * x 2 ^ 2 := by
        rw [hK_eq]
        simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply]
        norm_num; ring
      rw [hquad]
      by_cases hx2 : x 2 = 0
      · by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1, hx2])
          rw [hx2, hx1]; norm_num; exact sq_pos_of_ne_zero hx0
        · simp only [hx2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          linarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_pos_of_ne_zero hx1]
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_pos (by norm_num) (sq_pos_of_ne_zero hx2))
  refine ⟨hpd, ?_⟩
  rintro ⟨φ, hφ⟩
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hφ
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hφ
  rw [hK_eq] at h01 h12
  simp only [Matrix.of_apply, TauCeti.toeplitzMatrix_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two] at h01 h12
  norm_num at h01 h12
  linarith

/-- Partially equispaced 2D Cartesian product grid: equispaced `[0, 1]` along axis `0`, but
non-equispaced `[0, 1, 3]` along axis `1` (`arXiv:2609.26459`, lines 511--513). -/
@[expose] def partiallyEquispaced2DPoints : Fin 2 × Fin 3 → Fin 2 → ℝ :=
  fun p ↦ ![((p.1 : ℕ) : ℝ), (![0, 1, 3] : Fin 3 → ℝ) p.2]

theorem partiallyEquispaced2DPoints_def :
    partiallyEquispaced2DPoints =
      fun p : Fin 2 × Fin 3 ↦ ![((p.1 : ℕ) : ℝ), (![0, 1, 3] : Fin 3 → ℝ) p.2] := rfl

@[simp, grind =] theorem partiallyEquispaced2DPoints_apply_zero (p : Fin 2 × Fin 3) :
    partiallyEquispaced2DPoints p 0 = ((p.1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem partiallyEquispaced2DPoints_apply_one (p : Fin 2 × Fin 3) :
    partiallyEquispaced2DPoints p 1 = (![0, 1, 3] : Fin 3 → ℝ) p.2 := rfl

/-- **Partially equispaced 2D grid counterexample** (`arXiv:2609.26459`, lines 511--513):
although the grid is equispaced along axis `0` (so `K (0, b) (1, b) = 1 / 2` is constant across
every row `b`), non-uniformity along axis `1` breaks two-dimensional multi-index shift invariance:
`K (0, 0) (0, 1) = 1 / 2 ≠ 1 / 5 = K (0, 1) (0, 2)` despite identical index displacement `(0, -1)`.
-/
theorem partiallyEquispaced2D_not_shiftInvariant :
    let K : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
      Matrix.of fun p q ↦ rationalStationaryKernel
        (partiallyEquispaced2DPoints p - partiallyEquispaced2DPoints q)
    K.IsSymm ∧
      (∀ b : Fin 3, K (0, b) (1, b) = 1 / 2) ∧
      ((K (0, 0) (0, 1) ≠ K (0, 1) (0, 2)) ∧
        ¬ ∃ g : ℤ × ℤ → ℝ, ∀ p q : Fin 2 × Fin 3,
          K p q = g ((p.1 : ℤ) - (q.1 : ℤ), (p.2 : ℤ) - (q.2 : ℤ))) := by
  intro K
  have hsymm : K.IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, K, Matrix.of_apply]
    rw [← rationalStationaryKernel_even
      (partiallyEquispaced2DPoints p - partiallyEquispaced2DPoints q), neg_sub]
  have haxis0 : ∀ b : Fin 3, K (0, b) (1, b) = 1 / 2 := fun b ↦ by
    simp [K, rationalStationaryKernel_apply, Fin.sum_univ_two,
      partiallyEquispaced2DPoints_apply_zero, partiallyEquispaced2DPoints_apply_one]
    norm_num
  have h01 : K (0, 0) (0, 1) = 1 / 2 := by
    simp [K, rationalStationaryKernel_apply, Fin.sum_univ_two,
      partiallyEquispaced2DPoints_apply_zero, partiallyEquispaced2DPoints_apply_one]
    norm_num
  have h12 : K (0, 1) (0, 2) = 1 / 5 := by
    simp [K, rationalStationaryKernel_apply, Fin.sum_univ_two,
      partiallyEquispaced2DPoints_apply_zero, partiallyEquispaced2DPoints_apply_one]
    norm_num
  refine ⟨hsymm, haxis0, ?_, ?_⟩
  · linarith
  · rintro ⟨g, hg⟩
    have hg01 := hg (0, 0) (0, 1)
    have hg12 := hg (0, 1) (0, 2)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hg01 hg12
    norm_num at hg01 hg12
    linarith

end ScopeCounterexamples

end Papers.arxiv_2609_26459
