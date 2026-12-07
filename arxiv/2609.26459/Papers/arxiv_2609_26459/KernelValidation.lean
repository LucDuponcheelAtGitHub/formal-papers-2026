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

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import Papers.arxiv_2609_26459.BttbOperator
public import Papers.arxiv_2609_26459.DiscreteKLE
public import Papers.arxiv_2609_26459.KrylovSubstitution
public import Papers.arxiv_2609_26459.MaskedDomains

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Stationary Gaussian Kernels, Table 1 Validation Metrics, and Björck--Golub Principal Angles

Formalizes the covariance kernels, strict positive-definiteness proofs, Table 1 validation
metrics, Björck--Golub principal-angle equivalence, and end-to-end exact-arithmetic validation
theorems for Section 3 of `arXiv:2609.26459`:

1. **Stationary Gaussian kernels**: `squaredExpKernel`, `mahalanobisGaussianKernel`, strict
   positive definiteness via Bochner--Wendland $L^1$ positivity and
   `Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq`, the anisotropic non-separable
   matrix `paperNonsepMatrix` with strict non-separability, Table 1 tensor-grid and masked-domain
   positivity across all seven Table 1 rows, and parameter-sharpness witnesses.
2. **Table 1 validation metrics**: `relEigenvalueErr`, `maxRelEigenvalueErr`,
   `normalizedResidualNorm`, and `maxNormalizedResidualNorm`.
3. **Björck--Golub principal angle bridge**: singular-value identification
   `U₁.principalCosines U₂ = (Q₁ᵀ * Q₂).toEuclideanLin.singularValues`, Pythagorean
   principal-sine / cosine duality, and
   `U₁.maxPrincipalAngle U₂ = sSup {Real.arccos (σ_i(Q₁ᵀ Q₂)) | i : Fin m}` (`0 < m`), plus
   `m = 0`, zero-error, and `Fin 3` rank-2 witnesses.
4. **End-to-end Table 1 exact-arithmetic validation**: `Table1ExactStepAgreement`,
   `Table1ExactAgreement`, and non-vacuous joint-hypotheses instantiation witnesses connecting
   `bttbRealMatvec`, `bttbRadix2Matvec`, and `maskedFFTMatvec` directly to positive Lanczos Ritz
   values, zero `maxRelEigenvalueErr`, zero `maxPrincipalAngle`, and identical
   `maxNormalizedResidualNorm` across all seven configurations of Table 1.

## Main declarations

- `squaredExpKernel`, `mahalanobisGaussianKernel`, `paperNonsepMatrix`,
  `paperNonsepMatrix_posDef`, `paperNonsepKernel`,
  `not_exists_separable_eq_paperNonsepKernel`,
  `TensorGrid.squaredExpKernel_posDef_stationaryCovMatrix`,
  `TensorGrid.mahalanobisGaussianKernel_posDef_stationaryCovMatrix`,
  `TensorGrid.grid256OneD`, `TensorGrid.grid4096OneD`,
  `TensorGrid.grid32x32`, `TensorGrid.grid20x20`, `TensorGrid.grid2x2`,
  `TensorGrid.paper_table1_grids_posDef`.
- `relEigenvalueErr`, `maxRelEigenvalueErr`, `normalizedResidualNorm`,
  `maxNormalizedResidualNorm`, `principalCosines_range_toEuclideanLin`,
  `sq_principalSines_add_sq_singularValues_eq_one`,
  `principalAngles_range_toEuclideanLin_eq_arccos`,
  `sq_singularValue_add_projectionGap_sq_eq_one`,
  `maxPrincipalAngle_range_toEuclideanLin_eq_arccos`,
  `maxPrincipalAngle_range_toEuclideanLin_eq_sSup_arccos`,
  `bjorckGolub_finThree_rankTwo_witness`.
- `posDef_arnoldiH_of_posDef`, `topRitzValues`, `topRitzVectors`, `Table1ExactStepAgreement`,
  `Table1ExactAgreement`, `matvec_lanczos_table1_validation`, `matvec_lanczos_table1_agreement`,
  `TensorGrid.bttb_lanczos_table1_validation`,
  `TensorGrid.masked_bttb_lanczos_table1_validation`,
  `TensorGrid.paper_table1_exact_arithmetic_validation`,
  `TensorGrid.unitGrid3_negSpec_table1_validation_witness`,
  `TensorGrid.grid2x3LMask_squaredExpKernel_table1_validation_witness`,
  `TensorGrid.table1_maskedDomains_twoStep_nonvacuity_witness`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 3 (lines 280--328 and lines 421--427).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

/-! ### 1. Stationary Gaussian Kernels and Strict Positive Definiteness -/

section StationaryGaussianKernels

/-- Isotropic squared-exponential covariance kernel `c(h) = exp(-‖h‖₂² / (2 ℓ²))` on `Fin d → ℝ`.
-/
@[expose] noncomputable def squaredExpKernel {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) : ℝ :=
  Real.exp (-‖WithLp.toLp 2 h‖ ^ 2 / (2 * ℓ ^ 2))

theorem squaredExpKernel_def {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) :
    squaredExpKernel ℓ h = Real.exp (-‖WithLp.toLp 2 h‖ ^ 2 / (2 * ℓ ^ 2)) := rfl

@[simp, grind =]
theorem squaredExpKernel_zero {d : ℕ} (ℓ : ℝ) : squaredExpKernel ℓ (0 : Fin d → ℝ) = 1 := by
  simp [squaredExpKernel_def]

@[simp, grind =]
theorem squaredExpKernel_neg {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) :
    squaredExpKernel ℓ (-h) = squaredExpKernel ℓ h := by
  simp [squaredExpKernel_def, show WithLp.toLp 2 (-h) = -WithLp.toLp 2 h from rfl]

/-- Every value of `Matrix.squaredExpKernel` is strictly positive. -/
theorem squaredExpKernel_pos {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) : 0 < squaredExpKernel ℓ h :=
  Real.exp_pos _

/-- Every value of `Matrix.squaredExpKernel` is at most `1`. -/
theorem squaredExpKernel_le_one {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) : squaredExpKernel ℓ h ≤ 1 := by
  rw [squaredExpKernel_def, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

/-- Anisotropic Mahalanobis Gaussian kernel `C(h) = exp(-hᵀ A h)` on `Fin d → ℝ`. -/
@[expose] noncomputable def mahalanobisGaussianKernel {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) : ℝ :=
  Real.exp (-dotProduct h (A *ᵥ h))

theorem mahalanobisGaussianKernel_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    mahalanobisGaussianKernel A h = Real.exp (-dotProduct h (A *ᵥ h)) := rfl

@[simp, grind =]
theorem mahalanobisGaussianKernel_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    mahalanobisGaussianKernel A (0 : Fin d → ℝ) = 1 := by
  simp [mahalanobisGaussianKernel_def]

@[simp, grind =]
theorem mahalanobisGaussianKernel_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    mahalanobisGaussianKernel A (-h) = mahalanobisGaussianKernel A h := by
  simp only [mahalanobisGaussianKernel_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg]

/-- `squaredExpKernel ℓ` agrees with `mahalanobisGaussianKernel` for `(2 * ℓ ^ 2)⁻¹ • 1`. -/
theorem squaredExpKernel_eq_mahalanobisGaussianKernel {d : ℕ} (ℓ : ℝ) (h : Fin d → ℝ) :
    squaredExpKernel ℓ h =
      mahalanobisGaussianKernel ((2 * ℓ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) h := by
  have hnorm : ‖WithLp.toLp 2 h‖ ^ 2 = dotProduct h h := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
  simp only [squaredExpKernel_def, mahalanobisGaussianKernel_def, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm, div_eq_mul_inv, neg_mul, mul_comm]

/-- The coupled `2 × 2` precision matrix `A = [[18, 10], [10, 18]]` from `arXiv:2609.26459`. -/
@[expose] def paperNonsepMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![18, 10], ![10, 18]]

theorem paperNonsepMatrix_def :
    paperNonsepMatrix = Matrix.of ![![18, 10], ![10, 18]] := rfl

@[simp, grind =]
theorem paperNonsepMatrix_apply (i j : Fin 2) :
    paperNonsepMatrix i j = (![![18, 10], ![10, 18]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- `Matrix.paperNonsepMatrix` is strictly positive definite. -/
theorem paperNonsepMatrix_posDef : paperNonsepMatrix.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [paperNonsepMatrix_def]
  · have hquad : star x ⬝ᵥ paperNonsepMatrix *ᵥ x =
        18 * (x 0 + (5 / 9 : ℝ) * x 1) ^ 2 + (112 / 9 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, paperNonsepMatrix_apply,
        cons_val_zero, cons_val_one]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h, hx1])
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) (sq_pos_of_ne_zero hx1))

/-- The non-separable 2D covariance kernel `C(h) = exp(-hᵀ A h)` from `arXiv:2609.26459`. -/
@[expose] noncomputable def paperNonsepKernel : (Fin 2 → ℝ) → ℝ :=
  mahalanobisGaussianKernel paperNonsepMatrix

theorem paperNonsepKernel_def (h : Fin 2 → ℝ) :
    paperNonsepKernel h = mahalanobisGaussianKernel paperNonsepMatrix h := rfl

/-- `paperNonsepKernel` violates axial factorization at `(1, 1)` (`exp (-56) < exp (-36)`). -/
theorem paperNonsepKernel_nonseparable_pointwise :
    paperNonsepKernel ![1, 1] < paperNonsepKernel ![1, 0] * paperNonsepKernel ![0, 1] := by
  have h11 : paperNonsepKernel ![1, 1] = Real.exp (-56) := by
    simp [paperNonsepKernel_def, mahalanobisGaussianKernel_def, dotProduct, mulVec,
      Fin.sum_univ_two]; norm_num
  have h10 : paperNonsepKernel ![1, 0] = Real.exp (-18) := by
    simp [paperNonsepKernel_def, mahalanobisGaussianKernel_def, dotProduct, mulVec,
      Fin.sum_univ_two]
  have h01 : paperNonsepKernel ![0, 1] = Real.exp (-18) := by
    simp [paperNonsepKernel_def, mahalanobisGaussianKernel_def, dotProduct, mulVec,
      Fin.sum_univ_two]
  rw [h11, h10, h01, ← Real.exp_add]
  exact Real.exp_strictMono (by norm_num)

/-- No product of coordinate functions `f (h 0) * g (h 1)` can equal `paperNonsepKernel h`. -/
theorem not_exists_separable_eq_paperNonsepKernel :
    ¬ ∃ f g : ℝ → ℝ, ∀ h : Fin 2 → ℝ, paperNonsepKernel h = f (h 0) * g (h 1) := by
  rintro ⟨f, g, hfg⟩
  have h00 : paperNonsepKernel ![0, 0] = f 0 * g 0 := by simpa using hfg ![0, 0]
  have h11 : paperNonsepKernel ![1, 1] = f 1 * g 1 := by simpa using hfg ![1, 1]
  have h10 : paperNonsepKernel ![1, 0] = f 1 * g 0 := by simpa using hfg ![1, 0]
  have h01 : paperNonsepKernel ![0, 1] = f 0 * g 1 := by simpa using hfg ![0, 1]
  have hzero : paperNonsepKernel ![0, 0] = 1 := by
    rw [show (![0, 0] : Fin 2 → ℝ) = 0 from funext fun i ↦ by fin_cases i <;> rfl]
    simp [paperNonsepKernel_def]
  have heq : paperNonsepKernel ![1, 1] = paperNonsepKernel ![1, 0] * paperNonsepKernel ![0, 1] := by
    calc paperNonsepKernel ![1, 1] = 1 * (f 1 * g 1) := by rw [one_mul, h11]
      _ = (f 0 * g 0) * (f 1 * g 1) := by rw [← h00, hzero]
      _ = (f 1 * g 0) * (f 0 * g 1) := by ring
      _ = paperNonsepKernel ![1, 0] * paperNonsepKernel ![0, 1] := by rw [h10, h01]
  exact paperNonsepKernel_nonseparable_pointwise.ne heq

end StationaryGaussianKernels

section StrictPositivity

/-- On any finite-dimensional real inner-product space `V`, `v ↦ (Real.exp (-c * ‖v‖²) : ℂ)`
is strictly difference-positive-definite whenever `0 < c`. -/
theorem isStrictlyPositiveDefiniteSub_rexp_neg_mul_sq_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {c : ℝ} (hc : 0 < c) :
    TauCeti.IsStrictlyPositiveDefiniteSub
      (fun x : V ↦ (Real.exp (-(c * ‖x‖ ^ 2)) : ℂ)) := by
  let _ : MeasurableSpace V := borel V
  have hBV : BorelSpace V := ⟨rfl⟩
  have hpsd : TauCeti.IsPositiveDefiniteSub fun x : V ↦ Complex.exp (-(c * ‖x‖ ^ 2 : ℝ)) :=
    TauCeti.IsPositiveDefiniteSub.of_posSemidef (TauCeti.posSemidef_cexp_neg_mul_sq_norm hc.le)
  have hstrict := hpsd.isStrictlyPositiveDefiniteSub_of_integrable
    (TauCeti.continuous_cexp_neg_mul_sq_norm c) (TauCeti.integrable_cexp_neg_mul_sq_norm hc)
    ⟨0, Complex.exp_ne_zero _⟩
  simpa [Complex.ofReal_exp] using hstrict

/-- For every `ℓ > 0`, `Matrix.squaredExpKernel ℓ` is strictly difference-positive-definite on
`Fin d → ℝ`. -/
theorem isStrictlyPositiveDefiniteSub_squaredExpKernel {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    TauCeti.IsStrictlyPositiveDefiniteSub (fun h : Fin d → ℝ ↦ (squaredExpKernel ℓ h : ℂ)) := by
  let φ : (Fin d → ℝ) →+ EuclideanSpace ℝ (Fin d) :=
    { toFun := WithLp.toLp 2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hstrict := (isStrictlyPositiveDefiniteSub_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (c := (2 * ℓ ^ 2)⁻¹)
    (by positivity)).comp_injective_addMonoidHom φ (WithLp.toLp_injective 2)
  have heq : (fun h : Fin d → ℝ ↦ (Real.exp (-((2 * ℓ ^ 2)⁻¹ * ‖φ h‖ ^ 2)) : ℂ)) =
      fun h : Fin d → ℝ ↦ (squaredExpKernel ℓ h : ℂ) := by
    ext h
    change ((Real.exp (-((2 * ℓ ^ 2)⁻¹ * ‖WithLp.toLp 2 h‖ ^ 2)) : ℝ) : ℂ) =
      ((Real.exp (-‖WithLp.toLp 2 h‖ ^ 2 / (2 * ℓ ^ 2)) : ℝ) : ℂ)
    rw [neg_div, div_eq_mul_inv, mul_comm]
  exact heq ▸ hstrict

/-- For every positive-definite matrix `A : Matrix (Fin d) (Fin d) ℝ`,
`Matrix.mahalanobisGaussianKernel A` is strictly difference-positive-definite on `Fin d → ℝ`. -/
theorem isStrictlyPositiveDefiniteSub_mahalanobisGaussianKernel {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    TauCeti.IsStrictlyPositiveDefiniteSub
      (fun h : Fin d → ℝ ↦ (mahalanobisGaussianKernel A h : ℂ)) := by
  obtain ⟨C, hC⟩ := hA.exists_generalLinearGroup_mul_transpose_eq
  let Cm : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)
  let φ : (Fin d → ℝ) →+ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun h ↦ WithLp.toLp 2 (Cmᵀ *ᵥ h)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add] }
  have hdet : IsUnit Cmᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr C.det_ne_zero
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hmul : Cmᵀ *ᵥ x = Cmᵀ *ᵥ y := congrArg (WithLp.ofLp (p := 2)) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using
      congrArg (fun v ↦ Cmᵀ⁻¹ *ᵥ v) hmul
  have hstrict := (isStrictlyPositiveDefiniteSub_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) one_pos).comp_injective_addMonoidHom φ hφ_inj
  have heq : (fun h : Fin d → ℝ ↦ (Real.exp (-(1 * ‖φ h‖ ^ 2)) : ℂ)) =
      fun h : Fin d → ℝ ↦ (mahalanobisGaussianKernel A h : ℂ) := by
    ext h; congr 2
    have hdot : ‖φ h‖ ^ 2 = dotProduct h (A *ᵥ h) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, (Cmᵀ *ᵥ h) i ^ 2 = dotProduct (Cmᵀ *ᵥ h) (Cmᵀ *ᵥ h) := by
            simp only [dotProduct, sq]
        _ = dotProduct h ((Cm * Cmᵀ) *ᵥ h) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              dotProduct_comm]
        _ = dotProduct h (A *ᵥ h) := by rw [hC]
    rw [one_mul, hdot]
  exact heq ▸ hstrict

namespace TensorGrid

/-- On every equispaced tensor grid, the stationary covariance matrix of `squaredExpKernel ℓ`
(`0 < ℓ`) is strictly positive definite. -/
theorem squaredExpKernel_posDef_stationaryCovMatrix {d : ℕ} (grid : TensorGrid d) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : (grid.stationaryCovMatrix (squaredExpKernel ℓ)).PosDef :=
  stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub grid
    (isStrictlyPositiveDefiniteSub_squaredExpKernel hℓ)

/-- On every equispaced tensor grid, the stationary covariance matrix of
`mahalanobisGaussianKernel A` (`A.PosDef`) is strictly positive definite. -/
theorem mahalanobisGaussianKernel_posDef_stationaryCovMatrix {d : ℕ} (grid : TensorGrid d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (grid.stationaryCovMatrix (mahalanobisGaussianKernel A)).PosDef :=
  stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub grid
    (isStrictlyPositiveDefiniteSub_mahalanobisGaussianKernel hA)

/-- The `256`-cell 1D tensor grid on `[0, 1]` from Table 1 of `arXiv:2609.26459`. -/
@[expose] noncomputable def grid256OneD : TensorGrid 1 :=
  ⟨![256], fun k ↦ by fin_cases k; norm_num, ![1 / 256], fun k ↦ by fin_cases k; norm_num⟩

/-- The `4096`-cell 1D tensor grid on `[0, 1]` from Table 1 of `arXiv:2609.26459`. -/
@[expose] noncomputable def grid4096OneD : TensorGrid 1 :=
  ⟨![4096], fun k ↦ by fin_cases k; norm_num, ![1 / 4096], fun k ↦ by fin_cases k; norm_num⟩

/-- The `32 × 32` 2D tensor grid on `[0, 1]^2` (`N = 1024`) from Table 1 of `arXiv:2609.26459`. -/
@[expose] noncomputable def grid32x32 : TensorGrid 2 :=
  ⟨![32, 32], fun k ↦ by fin_cases k <;> norm_num, ![1 / 32, 1 / 32],
    fun k ↦ by fin_cases k <;> norm_num⟩

/-- The `20 × 20` 2D tensor grid on `[0, 1]^2` (`N = 400`) from Table 1 of `arXiv:2609.26459`. -/
@[expose] noncomputable def grid20x20 : TensorGrid 2 :=
  ⟨![20, 20], fun k ↦ by fin_cases k <;> norm_num, ![1 / 20, 1 / 20],
    fun k ↦ by fin_cases k <;> norm_num⟩

/-- The `2 × 2` 2D unit-spacing square tensor grid (`N = 4`). -/
@[expose] noncomputable def grid2x2 : TensorGrid 2 :=
  ⟨![2, 2], fun k ↦ by fin_cases k <;> norm_num, ![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩

@[simp, grind =] theorem grid256_1D_shape (k : Fin 1) : grid256OneD.shape k = 256 := by
  fin_cases k; rfl
@[simp, grind =] theorem grid256_1D_spacing (k : Fin 1) : grid256OneD.spacing k = 1 / 256 := by
  fin_cases k; rfl
@[simp, grind =] theorem grid256_1D_cellCount : grid256OneD.cellCount = 256 := by
  simp [cellCount_def, grid256OneD]
@[simp, grind =] theorem grid256_1D_cellVolume : grid256OneD.cellVolume = 1 / 256 := by
  simp [cellVolume_def, grid256OneD]

@[simp, grind =] theorem grid4096_1D_shape (k : Fin 1) : grid4096OneD.shape k = 4096 := by
  fin_cases k; rfl
@[simp, grind =] theorem grid4096_1D_spacing (k : Fin 1) : grid4096OneD.spacing k = 1 / 4096 := by
  fin_cases k; rfl
@[simp, grind =] theorem grid4096_1D_cellCount : grid4096OneD.cellCount = 4096 := by
  simp [cellCount_def, grid4096OneD]
@[simp, grind =] theorem grid4096_1D_cellVolume : grid4096OneD.cellVolume = 1 / 4096 := by
  simp [cellVolume_def, grid4096OneD]

@[simp, grind =] theorem grid32x32_shape (k : Fin 2) : grid32x32.shape k = 32 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid32x32_spacing (k : Fin 2) : grid32x32.spacing k = 1 / 32 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid32x32_cellCount : grid32x32.cellCount = 1024 := by
  simp [cellCount_def, grid32x32]
@[simp, grind =] theorem grid32x32_cellVolume : grid32x32.cellVolume = 1 / 1024 := by
  simp only [cellVolume_def, grid32x32, Fin.prod_univ_two, cons_val_zero, cons_val_one]; norm_num

@[simp, grind =] theorem grid20x20_shape (k : Fin 2) : grid20x20.shape k = 20 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid20x20_spacing (k : Fin 2) : grid20x20.spacing k = 1 / 20 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid20x20_cellCount : grid20x20.cellCount = 400 := by
  simp [cellCount_def, grid20x20]
@[simp, grind =] theorem grid20x20_cellVolume : grid20x20.cellVolume = 1 / 400 := by
  simp only [cellVolume_def, grid20x20, Fin.prod_univ_two, cons_val_zero, cons_val_one]; norm_num

@[simp, grind =] theorem grid2x2_shape (k : Fin 2) : grid2x2.shape k = 2 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid2x2_spacing (k : Fin 2) : grid2x2.spacing k = 1 := by
  fin_cases k <;> rfl
@[simp, grind =] theorem grid2x2_cellCount : grid2x2.cellCount = 4 := by
  simp [cellCount_def, grid2x2]
@[simp, grind =] theorem grid2x2_cellVolume : grid2x2.cellVolume = 1 := by
  simp [cellVolume_def, grid2x2]

/-- All seven Table 1 validation covariance matrices (`N = 256, 4096, 1024, 512, 400`, L-shape
mask `1728`, circular-cutout mask `1856`, plus the `48 × 48` bounding box) are strictly positive
definite at `ℓ = 0.05, 0.2, 0.15` and `paperNonsepKernel`. -/
theorem paper_table1_grids_posDef :
    (grid256OneD.stationaryCovMatrix (squaredExpKernel 0.05)).PosDef ∧
      (grid4096OneD.stationaryCovMatrix (squaredExpKernel 0.05)).PosDef ∧
      (grid32x32.stationaryCovMatrix (squaredExpKernel 0.2)).PosDef ∧
      (grid8x8x8.stationaryCovMatrix (squaredExpKernel 0.2)).PosDef ∧
      (grid20x20.stationaryCovMatrix paperNonsepKernel).PosDef ∧
      (grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15)).PosDef ∧
      (grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)).PosDef ∧
      (grid48x48.stationaryCovMatrix (squaredExpKernel 0.15)).PosDef :=
  ⟨squaredExpKernel_posDef_stationaryCovMatrix grid256OneD (by norm_num),
    squaredExpKernel_posDef_stationaryCovMatrix grid4096OneD (by norm_num),
    squaredExpKernel_posDef_stationaryCovMatrix grid32x32 (by norm_num),
    squaredExpKernel_posDef_stationaryCovMatrix grid8x8x8 (by norm_num),
    mahalanobisGaussianKernel_posDef_stationaryCovMatrix grid20x20 paperNonsepMatrix_posDef,
    grid48x48.maskedCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub lShapeMask
      (isStrictlyPositiveDefiniteSub_squaredExpKernel (by norm_num)),
    grid48x48.maskedCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub circularCutoutMask
      (isStrictlyPositiveDefiniteSub_squaredExpKernel (by norm_num)),
    squaredExpKernel_posDef_stationaryCovMatrix grid48x48 (by norm_num)⟩

/-- Sharpness negative witness: at `ℓ = 0`, `squaredExpKernel 0` degenerates to the constant-`1`
kernel, so `grid2x3.stationaryCovMatrix (squaredExpKernel 0)` is not positive definite. -/
theorem not_posDef_squaredExpKernel_grid2x3_zero :
    ¬ (grid2x3.stationaryCovMatrix (squaredExpKernel 0)).PosDef := by
  intro hpd
  let i₀ : GridIdx grid2x3 := fun k ↦ ⟨0, grid2x3.shape_pos k⟩
  let i₁ : GridIdx grid2x3 := fun k ↦
    if hk : k = 0 then ⟨1, by rw [hk, grid2x3_shape_zero]; norm_num⟩ else ⟨0, grid2x3.shape_pos k⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have h0 := congrArg (fun f : GridIdx grid2x3 ↦ (f 0 : ℕ)) h
    simp [i₀, i₁] at h0
  let v : GridIdx grid2x3 → ℝ := fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
  have hv : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 i₀; simp [v] at h
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
  have hconst : ∀ i j, grid2x3.stationaryCovMatrix (squaredExpKernel 0) i j = 1 := fun i j ↦ by
    simp [stationaryCovMatrix_apply, squaredExpKernel_def]
  have hzero : star v ⬝ᵥ (grid2x3.stationaryCovMatrix (squaredExpKernel 0)) *ᵥ v = 0 := by
    simp only [star_trivial, dotProduct, mulVec, hconst]
    have hsum : (∑ j : GridIdx grid2x3, v j) = 0 := by
      classical
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) v
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
        Finset.sum_eq_zero (fun j hj ↦ by
          have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [v, hj0, hj1])]
      simp [v, hne.symm]
    simp [hsum]
  linarith

end TensorGrid

/-- Sharpness negative witness: for the indefinite symmetric matrix `B = ![![1, 2], ![2, 1]]`,
`(x, y) ↦ mahalanobisGaussianKernel B (x - y)` fails positive semidefiniteness. -/
theorem not_posSemidef_mahalanobisGaussianKernel_indefinite :
    ¬ Matrix.PosSemidef (fun x y : Fin 2 → ℝ ↦
      mahalanobisGaussianKernel (Matrix.of ![![1, 2], ![2, 1]]) (x - y)) := by
  intro hpsd
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
  have hle : ‖mahalanobisGaussianKernel B ((![0, 0] : Fin 2 → ℝ) - ![1, -1])‖ ≤ 1 :=
    hpsd.norm_le_one_of_apply_self_eq_one
      (by simp [mahalanobisGaussianKernel_def]) (by simp [mahalanobisGaussianKernel_def])
  have hval : mahalanobisGaussianKernel B ((![0, 0] : Fin 2 → ℝ) - ![1, -1]) = Real.exp 2 := by
    simp only [B, mahalanobisGaussianKernel_def, dotProduct, mulVec, Fin.sum_univ_two,
      Pi.sub_apply, Matrix.of_apply, cons_val_zero, cons_val_one]
    norm_num
  have hgt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
  rw [hval, Real.norm_of_nonneg (Real.exp_pos _).le] at hle; linarith

end StrictPositivity

/-! ### 2. Table 1 Validation Metrics -/

section ValidationMetrics

/-- Relative eigenvalue error `|λ_approx i - λ_ref i| / λ_ref i` at index `i`. -/
@[expose] noncomputable def relEigenvalueErr {I : Type*} (lam_ref lam_approx : I → ℝ) (i : I) : ℝ :=
  |lam_approx i - lam_ref i| / lam_ref i

theorem relEigenvalueErr_def {I : Type*} (lam_ref lam_approx : I → ℝ) (i : I) :
    relEigenvalueErr lam_ref lam_approx i = |lam_approx i - lam_ref i| / lam_ref i := rfl

/-- When `0 < lam_ref i`, the relative eigenvalue error is nonnegative. -/
theorem relEigenvalueErr_nonneg {I : Type*} (lam_ref lam_approx : I → ℝ) {i : I}
    (hpos : 0 < lam_ref i) : 0 ≤ relEigenvalueErr lam_ref lam_approx i :=
  div_nonneg (abs_nonneg _) hpos.le

@[simp, grind =]
theorem relEigenvalueErr_self {I : Type*} (lam_ref : I → ℝ) (i : I) :
    relEigenvalueErr lam_ref lam_ref i = 0 := by simp [relEigenvalueErr_def]

/-- When `0 < lam_ref i`, `relEigenvalueErr lam_ref lam_approx i = 0` iff
`lam_approx i = lam_ref i`. -/
theorem relEigenvalueErr_eq_zero_iff {I : Type*} (lam_ref lam_approx : I → ℝ) {i : I}
    (hpos : 0 < lam_ref i) :
    relEigenvalueErr lam_ref lam_approx i = 0 ↔ lam_approx i = lam_ref i := by
  rw [relEigenvalueErr_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id (fun h0 ↦ absurd h0 hpos.ne'), Or.inl⟩

/-- Maximum relative eigenvalue error `max_{i < m} |λ_approx i - λ_ref i| / λ_ref i` over the
leading `m` modes. -/
@[expose] noncomputable def maxRelEigenvalueErr {m : ℕ} (lam_ref lam_approx : Fin m → ℝ) : ℝ :=
  sSup (Set.range (relEigenvalueErr lam_ref lam_approx))

theorem maxRelEigenvalueErr_def {m : ℕ} (lam_ref lam_approx : Fin m → ℝ) :
    maxRelEigenvalueErr lam_ref lam_approx =
      sSup (Set.range (relEigenvalueErr lam_ref lam_approx)) := rfl

/-- At truncation rank `m = 0`, `maxRelEigenvalueErr` vanishes. -/
theorem maxRelEigenvalueErr_zero_dim (lam_ref lam_approx : Fin 0 → ℝ) :
    maxRelEigenvalueErr lam_ref lam_approx = 0 := by simp [maxRelEigenvalueErr_def]

/-- Each entrywise relative eigenvalue error is at most `maxRelEigenvalueErr`. -/
theorem relEigenvalueErr_le_maxRelEigenvalueErr {m : ℕ} (lam_ref lam_approx : Fin m → ℝ)
    (i : Fin m) : relEigenvalueErr lam_ref lam_approx i ≤ maxRelEigenvalueErr lam_ref lam_approx :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- When `0 < m` and all reference eigenvalues are positive, `maxRelEigenvalueErr` is nonnegative.
-/
theorem maxRelEigenvalueErr_nonneg {m : ℕ} (hm : 0 < m) (lam_ref lam_approx : Fin m → ℝ)
    (hpos : ∀ i, 0 < lam_ref i) : 0 ≤ maxRelEigenvalueErr lam_ref lam_approx :=
  (relEigenvalueErr_nonneg lam_ref lam_approx (hpos ⟨0, hm⟩)).trans
    (relEigenvalueErr_le_maxRelEigenvalueErr lam_ref lam_approx ⟨0, hm⟩)

/-- For `0 < m`, `maxRelEigenvalueErr lam_ref lam_approx ≤ ε` iff every mode `i : Fin m` has
`relEigenvalueErr lam_ref lam_approx i ≤ ε`. -/
theorem maxRelEigenvalueErr_le_iff {m : ℕ} (hm : 0 < m) (lam_ref lam_approx : Fin m → ℝ) {ε : ℝ} :
    maxRelEigenvalueErr lam_ref lam_approx ≤ ε ↔
      ∀ i, relEigenvalueErr lam_ref lam_approx i ≤ ε := by
  have hne : (Set.range (relEigenvalueErr lam_ref lam_approx)).Nonempty := ⟨_, ⟨0, hm⟩, rfl⟩
  rw [maxRelEigenvalueErr_def, csSup_le_iff (Set.finite_range _).bddAbove hne]; simp

@[simp, grind =]
theorem maxRelEigenvalueErr_self {m : ℕ} (lam_ref : Fin m → ℝ) :
    maxRelEigenvalueErr lam_ref lam_ref = 0 := by
  by_cases hm : 0 < m
  · have h0 : Set.range (relEigenvalueErr lam_ref lam_ref) = {0} := by
      ext x; simp only [Set.mem_range, relEigenvalueErr_self, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hx ↦ ⟨⟨0, hm⟩, hx.symm⟩⟩
    rw [maxRelEigenvalueErr_def, h0, csSup_singleton]
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    exact maxRelEigenvalueErr_zero_dim _ _

/-- For positive reference eigenvalues, `maxRelEigenvalueErr = 0` iff all leading `m`
eigenvalues match identically. -/
theorem maxRelEigenvalueErr_eq_zero_iff {m : ℕ} (lam_ref lam_approx : Fin m → ℝ)
    (hpos : ∀ i, 0 < lam_ref i) :
    maxRelEigenvalueErr lam_ref lam_approx = 0 ↔ lam_approx = lam_ref := by
  constructor
  · intro h0; ext i
    exact (relEigenvalueErr_eq_zero_iff lam_ref lam_approx (hpos i)).mp
      (le_antisymm ((relEigenvalueErr_le_maxRelEigenvalueErr lam_ref lam_approx i).trans_eq h0)
        (relEigenvalueErr_nonneg lam_ref lam_approx (hpos i)))
  · rintro rfl; exact maxRelEigenvalueErr_self _

/-- Normalized eigenpair residual norm `‖K v - λ v‖₂ / λ₁` from Table 1 of `arXiv:2609.26459`. -/
@[expose] noncomputable def normalizedResidualNorm {I : Type*} [Fintype I] (K : Matrix I I ℝ)
    (lam₁ lam : ℝ) (v : EuclideanSpace ℝ I) : ℝ :=
  ‖WithLp.toLp 2 (K *ᵥ v.ofLp) - lam • v‖ / lam₁

theorem normalizedResidualNorm_def {I : Type*} [Fintype I] (K : Matrix I I ℝ) (lam₁ lam : ℝ)
    (v : EuclideanSpace ℝ I) :
    normalizedResidualNorm K lam₁ lam v = ‖WithLp.toLp 2 (K *ᵥ v.ofLp) - lam • v‖ / lam₁ := rfl

theorem normalizedResidualNorm_eq_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (lam₁ lam : ℝ) (v : EuclideanSpace ℝ I) :
    normalizedResidualNorm K lam₁ lam v = ‖K.toEuclideanLin v - lam • v‖ / lam₁ := rfl

/-- When `0 < lam₁`, `normalizedResidualNorm` is nonnegative. -/
theorem normalizedResidualNorm_nonneg {I : Type*} [Fintype I] (K : Matrix I I ℝ) {lam₁ : ℝ}
    (hlam₁ : 0 < lam₁) (lam : ℝ) (v : EuclideanSpace ℝ I) :
    0 ≤ normalizedResidualNorm K lam₁ lam v :=
  div_nonneg (norm_nonneg _) hlam₁.le

/-- When `0 < lam₁`, `normalizedResidualNorm K lam₁ lam v = 0` iff `K *ᵥ v = lam • v`. -/
theorem normalizedResidualNorm_eq_zero_iff {I : Type*} [Fintype I] (K : Matrix I I ℝ) {lam₁ : ℝ}
    (hlam₁ : 0 < lam₁) (lam : ℝ) (v : EuclideanSpace ℝ I) :
    normalizedResidualNorm K lam₁ lam v = 0 ↔ K *ᵥ v.ofLp = lam • v.ofLp := by
  rw [normalizedResidualNorm_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (congrArg (WithLp.ofLp (p := 2))) (fun h0 ↦ absurd h0 hlam₁.ne'),
    fun hvec ↦ Or.inl (WithLp.ofLp_injective 2 hvec)⟩

/-- An exact eigenpair `(lam, v)` has zero normalized residual norm when `0 < lam₁`. -/
theorem normalizedResidualNorm_eigenvector {I : Type*} [Fintype I] {K : Matrix I I ℝ}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) {lam : ℝ} {v : EuclideanSpace ℝ I}
    (hv : K *ᵥ v.ofLp = lam • v.ofLp) :
    normalizedResidualNorm K lam₁ lam v = 0 :=
  (normalizedResidualNorm_eq_zero_iff K hlam₁ lam v).mpr hv

/-- Maximum normalized eigenpair residual norm `max_{k < m} ‖K v_k - λ_k v_k‖₂ / λ₁` matching
Table 1 (`line 323`) of `arXiv:2609.26459`. -/
@[expose]
noncomputable def maxNormalizedResidualNorm {I : Type*} [Fintype I] {m : ℕ} (K : Matrix I I ℝ)
    (lam₁ : ℝ) (lam : Fin m → ℝ) (v : Fin m → EuclideanSpace ℝ I) : ℝ :=
  sSup (Set.range fun k : Fin m ↦ normalizedResidualNorm K lam₁ (lam k) (v k))

theorem maxNormalizedResidualNorm_def {I : Type*} [Fintype I] {m : ℕ} (K : Matrix I I ℝ)
    (lam₁ : ℝ) (lam : Fin m → ℝ) (v : Fin m → EuclideanSpace ℝ I) :
    maxNormalizedResidualNorm K lam₁ lam v =
      sSup (Set.range fun k : Fin m ↦ normalizedResidualNorm K lam₁ (lam k) (v k)) := rfl

/-- At `m = 0`, `maxNormalizedResidualNorm` vanishes. -/
theorem maxNormalizedResidualNorm_zero_dim {I : Type*} [Fintype I] (K : Matrix I I ℝ) (lam₁ : ℝ)
    (lam : Fin 0 → ℝ) (v : Fin 0 → EuclideanSpace ℝ I) :
    maxNormalizedResidualNorm K lam₁ lam v = 0 := by
  simp [maxNormalizedResidualNorm_def]

/-- Each mode's normalized residual is bounded above by `maxNormalizedResidualNorm`. -/
theorem normalizedResidualNorm_le_maxNormalizedResidualNorm {I : Type*} [Fintype I] {m : ℕ}
    (K : Matrix I I ℝ) (lam₁ : ℝ) (lam : Fin m → ℝ) (v : Fin m → EuclideanSpace ℝ I)
    (k : Fin m) :
    normalizedResidualNorm K lam₁ (lam k) (v k) ≤ maxNormalizedResidualNorm K lam₁ lam v :=
  le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

/-- When `0 < m` and `0 < lam₁`, `maxNormalizedResidualNorm` is nonnegative. -/
theorem maxNormalizedResidualNorm_nonneg {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m)
    (K : Matrix I I ℝ) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (lam : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ I) : 0 ≤ maxNormalizedResidualNorm K lam₁ lam v :=
  (normalizedResidualNorm_nonneg K hlam₁ (lam ⟨0, hm⟩) (v ⟨0, hm⟩)).trans
    (normalizedResidualNorm_le_maxNormalizedResidualNorm K lam₁ lam v ⟨0, hm⟩)

/-- For `0 < m`, `maxNormalizedResidualNorm K lam₁ lam v ≤ ε` iff every mode `k : Fin m` has
`normalizedResidualNorm K lam₁ (lam k) (v k) ≤ ε`. -/
theorem maxNormalizedResidualNorm_le_iff {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m)
    (K : Matrix I I ℝ) (lam₁ : ℝ) (lam : Fin m → ℝ) (v : Fin m → EuclideanSpace ℝ I) {ε : ℝ} :
    maxNormalizedResidualNorm K lam₁ lam v ≤ ε ↔
      ∀ k, normalizedResidualNorm K lam₁ (lam k) (v k) ≤ ε := by
  have hne : (Set.range fun k : Fin m ↦
      normalizedResidualNorm K lam₁ (lam k) (v k)).Nonempty := ⟨_, ⟨0, hm⟩, rfl⟩
  rw [maxNormalizedResidualNorm_def, csSup_le_iff (Set.finite_range _).bddAbove hne]; simp

/-- If `0 < lam₁` and every pair `(lam k, v k)` is an exact eigenpair of `K`,
`maxNormalizedResidualNorm = 0`. -/
theorem maxNormalizedResidualNorm_eigenvectors {I : Type*} [Fintype I] {m : ℕ}
    {K : Matrix I I ℝ} {lam₁ : ℝ} (hlam₁ : 0 < lam₁) {lam : Fin m → ℝ}
    {v : Fin m → EuclideanSpace ℝ I} (hv : ∀ k, K *ᵥ (v k).ofLp = lam k • (v k).ofLp) :
    maxNormalizedResidualNorm K lam₁ lam v = 0 := by
  by_cases hm : 0 < m
  · have h0 : (Set.range fun k : Fin m ↦ normalizedResidualNorm K lam₁ (lam k) (v k)) = {0} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨⟨0, hm⟩, ?_⟩⟩
      · rw [← hk, normalizedResidualNorm_eigenvector hlam₁ (hv k)]
      · rw [hx, normalizedResidualNorm_eigenvector hlam₁ (hv ⟨0, hm⟩)]
    rw [maxNormalizedResidualNorm_def, h0, csSup_singleton]
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    exact maxNormalizedResidualNorm_zero_dim K lam₁ lam v

/-- When `0 < lam₁`, `maxNormalizedResidualNorm = 0` iff all `m` pairs are exact eigenpairs of
`K`. -/
theorem maxNormalizedResidualNorm_eq_zero_iff {I : Type*} [Fintype I] {m : ℕ}
    (K : Matrix I I ℝ) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (lam : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ I) :
    maxNormalizedResidualNorm K lam₁ lam v = 0 ↔
      ∀ k, K *ᵥ (v k).ofLp = lam k • (v k).ofLp := by
  refine ⟨fun h0 k ↦ (normalizedResidualNorm_eq_zero_iff K hlam₁ (lam k) (v k)).mp ?_,
    fun hv ↦ maxNormalizedResidualNorm_eigenvectors hlam₁ hv⟩
  exact le_antisymm
    ((normalizedResidualNorm_le_maxNormalizedResidualNorm K lam₁ lam v k).trans_eq h0)
    (normalizedResidualNorm_nonneg K hlam₁ (lam k) (v k))

end ValidationMetrics

/-! ### 3. Björck--Golub Principal Angle Equivalence -/

section BjorckGolub

private noncomputable def toLinearIsometryOfTransposeMulSelf {I : Type*} [Fintype I] {m : ℕ}
    (Q : Matrix I (Fin m) ℝ) (hQ : Qᵀ * Q = 1) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ I where
  toLinearMap := Q.toEuclideanLin
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    have hdot : (∑ i : I, (Q *ᵥ x.ofLp) i * (Q *ᵥ x.ofLp) i) =
        x.ofLp ⬝ᵥ ((Qᵀ * Q) *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
    rw [hdot, hQ, Matrix.one_mulVec]; rfl

private lemma toEuclideanLin_starProjection_eq {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {Q₁ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (y : EuclideanSpace ℝ I) :
    (LinearMap.range Q₁.toEuclideanLin).starProjection y =
      Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y) := by
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  have hmem : Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y) ∈ U₁ := ⟨Q₁ᵀ.toEuclideanLin y, rfl⟩
  have horth : y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y) ∈ U₁ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨x, rfl⟩
    have hadj : ⟪Q₁.toEuclideanLin x, y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)⟫_ℝ =
        ⟪x, Q₁ᵀ.toEuclideanLin (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y))⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      calc ∑ i : I, (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)).ofLp i * (Q₁ *ᵥ x.ofLp) i
          = (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)).ofLp ⬝ᵥ (Q₁ *ᵥ x.ofLp) := rfl
        _ = (Q₁ᵀ *ᵥ (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)).ofLp) ⬝ᵥ x.ofLp := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ j : Fin m, (Q₁ᵀ *ᵥ (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)).ofLp) j *
              x.ofLp j := rfl
    have hzero : Q₁ᵀ.toEuclideanLin (y - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 Q₁ᵀ Q₁, hQ₁]
      ext i; simp [sub_self]
    rw [hadj, hzero, inner_zero_right]
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

private lemma isSymmetric_sum_adjoint_comp_eq_id {E G₁ G₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂] [FiniteDimensional ℝ G₂]
    {C : E →ₗ[ℝ] G₁} {S : E →ₗ[ℝ] G₂}
    (hpyth : ∀ x, ‖C x‖ ^ 2 + ‖S x‖ ^ 2 = ‖x‖ ^ 2) :
    LinearMap.adjoint C ∘ₗ C + LinearMap.adjoint S ∘ₗ S = LinearMap.id := by
  let T : E →ₗ[ℝ] E := LinearMap.adjoint C ∘ₗ C + LinearMap.adjoint S ∘ₗ S - LinearMap.id
  have hTsymm : T.IsSymmetric :=
    ((C.isSymmetric_adjoint_comp_self.add S.isSymmetric_adjoint_comp_self).sub
      LinearMap.IsSymmetric.id)
  have hTquad : ∀ x : E, ⟪x, T x⟫_ℝ = 0 := fun x ↦ by
    simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, inner_sub_right, inner_add_right, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, hpyth x, sub_self]
  have hTzero : T = 0 := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    have h2 : 2 * ⟪x, T y⟫_ℝ = ⟪x + y, T (x + y)⟫_ℝ - ⟪x, T x⟫_ℝ - ⟪y, T y⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      have hsym : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [real_inner_comm, hTsymm x y]
      linarith
    rw [hTquad (x + y), hTquad x, hTquad y] at h2
    have h0 : ⟪x, T y⟫_ℝ = 0 := by linarith
    simpa using h0
  exact sub_eq_zero.mp hTzero

/-- Orthonormal columns `Qᵀ * Q = 1` span an `m`-dimensional subspace of `EuclideanSpace ℝ I`. -/
theorem finrank_range_toEuclideanLin_of_transpose_mul_self {I : Type*} [Fintype I] {m : ℕ}
    {Q : Matrix I (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    Module.finrank ℝ (LinearMap.range Q.toEuclideanLin) = m := by
  have h := LinearMap.finrank_range_of_inj (toLinearIsometryOfTransposeMulSelf Q hQ).injective
  rwa [finrank_euclideanSpace_fin] at h

/-- **Björck--Golub principal cosines identity**: for matrices `Q₁, Q₂ : Matrix I (Fin m) ℝ` with
orthonormal columns (`Q₁ᵀ * Q₁ = 1`, `Q₂ᵀ * Q₂ = 1`), the principal cosines of their column
spaces equal the singular values of `(Q₁ᵀ * Q₂).toEuclideanLin`. -/
theorem principalCosines_range_toEuclideanLin {I : Type*} [Fintype I] {m : ℕ}
    {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (LinearMap.range Q₁.toEuclideanLin).principalCosines (LinearMap.range Q₂.toEuclideanLin) =
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues := by
  classical
  let W₁ := toLinearIsometryOfTransposeMulSelf Q₁ hQ₁
  let W₂ := toLinearIsometryOfTransposeMulSelf Q₂ hQ₂
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  let U₂ := LinearMap.range Q₂.toEuclideanLin
  have hR₂ : W₂.toContinuousLinearMap.range = U₂ := rfl
  have hW₂_iso : Isometry W₂.toContinuousLinearMap := W₂.isometry
  rw [Submodule.principalCosines_comm U₁ U₂, ← hR₂,
    Submodule.principalCosines_range_eq_singularValues (X := W₂.toContinuousLinearMap) U₁ hW₂_iso]
  have hcomp : (((U₁.starProjection ∘L W₂.toContinuousLinearMap : _ →L[ℝ] _) : _ →ₗ[ℝ] _)) =
      W₁.toLinearMap ∘ₗ (Q₁ᵀ * Q₂).toEuclideanLin := by
    refine LinearMap.ext fun x ↦ ?_
    change U₁.starProjection (Q₂.toEuclideanLin x) = Q₁.toEuclideanLin ((Q₁ᵀ * Q₂).toEuclideanLin x)
    rw [toEuclideanLin_starProjection_eq hQ₁ (Q₂.toEuclideanLin x),
      Matrix.toLpLin_mul_same 2 Q₁ᵀ Q₂, LinearMap.comp_apply]
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp]

/-- **Björck--Golub Pythagorean duality**: for `Q₁, Q₂ : Matrix I (Fin m) ℝ` with orthonormal
columns, `principalSines U₁ U₂ i ^ 2 + (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1 - i) ^ 2 = 1`
for every `i : Fin m`. -/
theorem sq_principalSines_add_sq_singularValues_eq_one {I : Type*} [Fintype I] {m : ℕ}
    {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (i : Fin m) :
    (LinearMap.range Q₁.toEuclideanLin).principalSines (LinearMap.range Q₂.toEuclideanLin) i ^ 2 +
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1 - i) ^ 2 = 1 := by
  classical
  let W₁ := toLinearIsometryOfTransposeMulSelf Q₁ hQ₁
  let W₂ := toLinearIsometryOfTransposeMulSelf Q₂ hQ₂
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  let U₂ := LinearMap.range Q₂.toEuclideanLin
  let C : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (Q₁ᵀ * Q₂).toEuclideanLin
  let S_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ I :=
    U₁ᗮ.starProjection ∘L W₂.toContinuousLinearMap
  let S : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ I := S_clm
  have hdim : Module.finrank ℝ U₁ = Module.finrank ℝ U₂ := by
    rw [finrank_range_toEuclideanLin_of_transpose_mul_self hQ₁,
      finrank_range_toEuclideanLin_of_transpose_mul_self hQ₂]
  have hsines : U₁.principalSines U₂ = S.singularValues := by
    have hR₂ : W₂.toContinuousLinearMap.range = U₂ := rfl
    have hW₂_iso : Isometry W₂.toContinuousLinearMap := W₂.isometry
    rw [Submodule.principalSines_comm U₁ U₂ hdim, ← hR₂]
    exact Submodule.principalSines_range_eq_singularValues
      (X := W₂.toContinuousLinearMap) U₁ hW₂_iso
  have hCW₁ : ∀ x : EuclideanSpace ℝ (Fin m), W₁ (C x) = U₁.starProjection (W₂ x) := fun x ↦ by
    change Q₁.toEuclideanLin ((Q₁ᵀ * Q₂).toEuclideanLin x) = U₁.starProjection (Q₂.toEuclideanLin x)
    rw [toEuclideanLin_starProjection_eq hQ₁ (Q₂.toEuclideanLin x),
      Matrix.toLpLin_mul_same 2 Q₁ᵀ Q₂, LinearMap.comp_apply]
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin m), ‖C x‖ ^ 2 + ‖S x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    have hCnorm : ‖C x‖ = ‖U₁.starProjection (W₂ x)‖ :=
      (W₁.norm_map (C x)).symm.trans (congrArg norm (hCW₁ x))
    have hSnorm : ‖S x‖ = ‖U₁ᗮ.starProjection (W₂ x)‖ := rfl
    rw [hCnorm, hSnorm, ← Submodule.norm_sq_eq_add_norm_sq_starProjection (W₂ x) U₁, W₂.norm_map]
  have hsum := isSymmetric_sum_adjoint_comp_eq_id hpyth
  let e : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (C.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)).reindex Fin.revPerm
  let μ : Fin m → ℝ := fun k ↦ 1 - C.singularValues (m - 1 - k) ^ 2
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    dsimp [μ]
    have hsig : C.singularValues (m - 1 - (a : ℕ)) ≤ C.singularValues (m - 1 - (b : ℕ)) :=
      C.singularValues_antitone (Nat.sub_le_sub_left hab (m - 1))
    nlinarith [C.singularValues_nonneg (m - 1 - (a : ℕ)),
      C.singularValues_nonneg (m - 1 - (b : ℕ))]
  have heig : ∀ k : Fin m, (LinearMap.adjoint S ∘ₗ S) (e k) = μ k • e k := fun k ↦ by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨m - 1 - k, by rw [finrank_euclideanSpace_fin]; omega⟩
    have hek : e k = C.rightSingularBasis idx := by
      simp only [e, OrthonormalBasis.reindex_apply]
      exact congrArg C.rightSingularBasis (Fin.ext (by simp [idx, Fin.rev]; omega))
    have hC_eig : (LinearMap.adjoint C ∘ₗ C) (e k) = (C.singularValues (m - 1 - k) ^ 2) • e k := by
      rw [hek]; simpa [idx] using C.adjoint_comp_self_rightSingularBasis idx
    have hsum_apply := congrArg (fun T : _ →ₗ[ℝ] _ ↦ T (e k)) hsum
    simp only [LinearMap.add_apply, LinearMap.id_apply, hC_eig] at hsum_apply
    rw [eq_sub_of_add_eq' hsum_apply]; dsimp only [μ]; rw [sub_smul, one_smul]
  rw [hsines, S.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig i]
  dsimp only [μ]; rw [sub_add_cancel]

/-- **Björck--Golub all-angles identity**: for `Q₁, Q₂ : Matrix I (Fin m) ℝ` with orthonormal
columns, every `i : Fin m` satisfies
`principalAngles U₁ U₂ i = Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1 - i))`. -/
theorem principalAngles_range_toEuclideanLin_eq_arccos {I : Type*} [Fintype I] {m : ℕ}
    {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (i : Fin m) :
    (LinearMap.range Q₁.toEuclideanLin).principalAngles (LinearMap.range Q₂.toEuclideanLin) i =
      Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1 - i)) := by
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  let U₂ := LinearMap.range Q₂.toEuclideanLin
  have hsq := sq_principalSines_add_sq_singularValues_eq_one hQ₁ hQ₂ i
  have hs_eq : U₁.principalSines U₂ i =
      √(1 - (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1 - i) ^ 2) := by
    rw [← Real.sqrt_sq (U₁.principalSines_nonneg U₂ i)]; congr 1; linarith
  rw [Submodule.principalAngles_apply, hs_eq,
    Real.arccos_eq_arcsin (LinearMap.singularValues_nonneg _ _)]

/-- **Björck--Golub gap identity**: for `0 < m` and `Q₁, Q₂ : Matrix I (Fin m) ℝ` with
orthonormal columns, `σ_{m-1}(Q₁ᵀ Q₂)^2 + U₁.projectionGap U₂ ^ 2 = 1`. -/
theorem sq_singularValue_add_projectionGap_sq_eq_one {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m)
    {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1) ^ 2 +
      (LinearMap.range Q₁.toEuclideanLin).projectionGap (LinearMap.range Q₂.toEuclideanLin) ^ 2 =
        1 := by
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  let U₂ := LinearMap.range Q₂.toEuclideanLin
  have hdim : Module.finrank ℝ U₁ = Module.finrank ℝ U₂ := by
    rw [finrank_range_toEuclideanLin_of_transpose_mul_self hQ₁,
      finrank_range_toEuclideanLin_of_transpose_mul_self hQ₂]
  have hgap : U₁.projectionGap U₂ = U₁.principalSines U₂ 0 := by
    rw [Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U₁ U₂ hdim,
      Submodule.principalSines_zero]
  rw [hgap]
  have hsq := sq_principalSines_add_sq_singularValues_eq_one hQ₁ hQ₂ ⟨0, hm⟩
  have hidx : (⟨0, hm⟩ : Fin m).val = 0 := rfl
  rw [hidx, Nat.sub_zero] at hsq
  exact (add_comm _ _).trans hsq

/-- **Björck--Golub largest principal angle identity**: for `0 < m` and
`Q₁, Q₂ : Matrix I (Fin m) ℝ` with orthonormal columns,
`U₁.maxPrincipalAngle U₂ = Real.arccos (σ_{m-1}(Q₁ᵀ Q₂))`. -/
theorem maxPrincipalAngle_range_toEuclideanLin_eq_arccos {I : Type*} [Fintype I] {m : ℕ}
    (hm : 0 < m) {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle (LinearMap.range Q₂.toEuclideanLin) =
      Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1)) := by
  let U₁ := LinearMap.range Q₁.toEuclideanLin
  let U₂ := LinearMap.range Q₂.toEuclideanLin
  have hdim : Module.finrank ℝ U₁ = Module.finrank ℝ U₂ := by
    rw [finrank_range_toEuclideanLin_of_transpose_mul_self hQ₁,
      finrank_range_toEuclideanLin_of_transpose_mul_self hQ₂]
  rw [Submodule.maxPrincipalAngle_eq_principalAngles_zero U₁ U₂ hdim]
  simpa using principalAngles_range_toEuclideanLin_eq_arccos hQ₁ hQ₂ ⟨0, hm⟩

/-- **Table 1 caption formula**: for `0 < m` and orthonormal-column matrices `Q₁, Q₂`,
`U₁.maxPrincipalAngle U₂` equals the largest `arccos` of the singular values of `Q₁ᵀ * Q₂`. -/
theorem maxPrincipalAngle_range_toEuclideanLin_eq_sSup_arccos {I : Type*} [Fintype I] {m : ℕ}
    (hm : 0 < m) {Q₁ Q₂ : Matrix I (Fin m) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle (LinearMap.range Q₂.toEuclideanLin) =
      sSup (Set.range fun i : Fin m ↦
        Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues i)) := by
  rw [maxPrincipalAngle_range_toEuclideanLin_eq_arccos hm hQ₁ hQ₂]
  let f : Fin m → ℝ := fun i ↦ Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues i)
  have hne : (Set.range f).Nonempty := ⟨f ⟨m - 1, Nat.sub_lt hm one_pos⟩, ⟨_, rfl⟩⟩
  refine le_antisymm (le_csSup (Set.finite_range f).bddAbove ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, rfl⟩)
    (csSup_le hne ?_)
  rintro _ ⟨i, rfl⟩
  exact Real.arccos_le_arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues_antitone (by omega))

/-- At `m = 0`, both column spaces are `⊥` and their largest principal angle vanishes. -/
theorem maxPrincipalAngle_range_toEuclideanLin_zero_dim {I : Type*} [Fintype I]
    (Q₁ Q₂ : Matrix I (Fin 0) ℝ) :
    (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle (LinearMap.range Q₂.toEuclideanLin) =
      0 := by
  have h0 : ∀ Q : Matrix I (Fin 0) ℝ, LinearMap.range Q.toEuclideanLin = ⊥ := fun Q ↦ by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩
    have hx : x = 0 := Subsingleton.elim x 0; simp [hx]
  have hgap : (LinearMap.range Q₁.toEuclideanLin).projectionGap
      (LinearMap.range Q₂.toEuclideanLin) = 0 := by
    rw [Submodule.projectionGap_def]
    simp only [h0 Q₁, h0 Q₂, sub_self, norm_zero]
  rw [Submodule.maxPrincipalAngle_def, hgap, Real.arcsin_zero]

/-- Exact subspace agreement witness: when `Q₂ = Q₁ * U` with `Uᵀ * U = 1`, the largest principal
angle is `0` and the smallest singular value of `Q₁ᵀ * Q₂` is `1` (`0 < m`). -/
theorem maxPrincipalAngle_range_toEuclideanLin_eq_zero_of_mul_orthogonal {I : Type*} [Fintype I]
    {m : ℕ} (hm : 0 < m) {Q₁ : Matrix I (Fin m) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hU : Uᵀ * U = 1) :
    let Q₂ := Q₁ * U
    (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle (LinearMap.range Q₂.toEuclideanLin) = 0 ∧
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1) = 1 := by
  intro Q₂
  classical
  have hQ₂ : Q₂ᵀ * Q₂ = 1 := by
    rw [show Q₂ = Q₁ * U from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q₁ᵀ Q₁ U, hQ₁, Matrix.one_mul, hU]
  have hrange : LinearMap.range Q₂.toEuclideanLin = LinearMap.range Q₁.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; refine ⟨U.toEuclideanLin x, ?_⟩
      change Q₁.toEuclideanLin (U.toEuclideanLin x) = (Q₁ * U).toEuclideanLin x
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 Q₁ U]
    · rintro _ ⟨x, rfl⟩; refine ⟨Uᵀ.toEuclideanLin x, ?_⟩
      change (Q₁ * U).toEuclideanLin (Uᵀ.toEuclideanLin x) = Q₁.toEuclideanLin x
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 (Q₁ * U) Uᵀ, Matrix.mul_assoc,
        mul_eq_one_comm.mpr hU, Matrix.mul_one]
  have hang : (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle
      (LinearMap.range Q₂.toEuclideanLin) = 0 :=
    (Submodule.maxPrincipalAngle_eq_zero_iff _ _).mpr hrange.symm
  refine ⟨hang, ?_⟩
  have harc := maxPrincipalAngle_range_toEuclideanLin_eq_arccos hm hQ₁ hQ₂
  rw [hang] at harc
  have hsig_le : (Q₁ᵀ * Q₂).toEuclideanLin.singularValues (m - 1) ≤ 1 := by
    have hle := (LinearMap.range Q₁.toEuclideanLin).principalCosines_le_one
      (LinearMap.range Q₂.toEuclideanLin) (m - 1)
    simpa [principalCosines_range_toEuclideanLin hQ₁ hQ₂] using hle
  have hsig_nn := LinearMap.singularValues_nonneg (Q₁ᵀ * Q₂).toEuclideanLin (m - 1)
  have hcos := congrArg Real.cos harc.symm
  rw [Real.cos_zero, Real.cos_arccos (by linarith) hsig_le] at hcos
  exact hcos

/-- Concrete `Fin 3`, rank-`2` Björck--Golub witness with orthonormal columns `Q₁, Q₂` tilted by
`π / 4`: singular values of `Q₁ᵀ * Q₂` are `1` and `1 / √2`, and `maxPrincipalAngle = π / 4`. -/
theorem bjorckGolub_finThree_rankTwo_witness :
    let Q₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let Q₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, (√2)⁻¹], ![0, (√2)⁻¹]]
    Q₁ᵀ * Q₁ = 1 ∧ Q₂ᵀ * Q₂ = 1 ∧
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues 0 = 1 ∧
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues 1 = (√2)⁻¹ ∧
      (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle (LinearMap.range Q₂.toEuclideanLin) =
        Real.pi / 4 := by
  intro Q₁ Q₂
  have hsq2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ₂ : Q₂ᵀ * Q₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₂, Matrix.mul_apply, Fin.sum_univ_three, hsq2]; norm_num
  have hprod : Q₁ᵀ * Q₂ = Matrix.diagonal ![1, (√2)⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Q₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hle : (√2)⁻¹ ≤ 1 := by
    have h12 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ h12
  have hanti : Antitone fun k : Fin 2 ↦ ‖(![1, (√2)⁻¹] : Fin 2 → ℝ) k‖ := fun i j hij ↦ by
    have h0 : ‖(![1, (√2)⁻¹] : Fin 2 → ℝ) 0‖ = 1 := by norm_num
    have h1 : ‖(![1, (√2)⁻¹] : Fin 2 → ℝ) 1‖ = (√2)⁻¹ :=
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact le_rfl
    · change ‖(![1, (√2)⁻¹] : Fin 2 → ℝ) 1‖ ≤ ‖(![1, (√2)⁻¹] : Fin 2 → ℝ) 0‖
      rw [h0, h1]; exact hle
    · exact absurd hij (by decide)
    · exact le_rfl
  have hsing : ∀ k : Fin 2,
      (Q₁ᵀ * Q₂).toEuclideanLin.singularValues k = ![1, (√2)⁻¹] k := fun k ↦ by
    have hs := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      ![1, (√2)⁻¹] (Equiv.refl (Fin 2)) hanti k
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hs
    have hk_nn : 0 ≤ (![1, (√2)⁻¹] : Fin 2 → ℝ) k := by fin_cases k <;> dsimp <;> positivity
    simpa [hprod, Real.norm_of_nonneg hk_nn] using hs
  have harc := maxPrincipalAngle_range_toEuclideanLin_eq_arccos (m := 2) (by decide) hQ₁ hQ₂
  have hpi4 : Real.arccos (√2)⁻¹ = Real.pi / 4 := by
    have hinv : (√2)⁻¹ = √2 / 2 := by
      rw [inv_eq_one_div, div_eq_div_iff (by positivity) two_ne_zero, one_mul, ← sq,
        Real.sq_sqrt (by norm_num)]
    rw [hinv, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨hQ₁, hQ₂, hsing 0, hsing 1, ?_⟩
  rw [harc, show (2 : ℕ) - 1 = 1 from rfl]
  change Real.arccos ((Q₁ᵀ * Q₂).toEuclideanLin.singularValues (1 : Fin 2)) = Real.pi / 4
  rw [hsing 1]; exact hpi4

end BjorckGolub

/-! ### 4. End-to-End Table 1 Exact-Arithmetic Validation -/

section EndToEndValidation

/-- If `K : Matrix I I ℝ` is positive definite and `k`-step Arnoldi from `v₀ ≠ 0` has no prior
breakdown (`j + 1 < k → arnoldiSubdiag ≠ 0`), then the compressed symmetric tridiagonal Ritz matrix
`H = arnoldiH L v₀ k` is itself strictly positive definite. -/
theorem posDef_arnoldiH_of_posDef {I : Type*} [Fintype I] {K : Matrix I I ℝ}
    (hKpd : K.PosDef) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) :
    (arnoldiH (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ k).PosDef := by
  classical
  let L : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let Q := arnoldiQ L v₀ k
  let H := arnoldiH L v₀ k
  have hL : ∀ v, L v = K.toEuclideanLin v := fun _ ↦ rfl
  have hdecomp := isArnoldiDecomp_arnoldi hL hv₀ hk hnd
  have hQ : Qᵀ * Q = 1 := by
    have h1 := (isArnoldiDecomp_iff.mp hdecomp).1
    rwa [show Qᴴ = Qᵀ from by ext; simp] at h1
  have hHeq : H = Qᵀ * K * Q := by
    have hcomp := hdecomp.conjTranspose_mul_mul
    change Qᴴ * K * Q = H at hcomp
    rwa [show Qᴴ = Qᵀ from by ext; simp, eq_comm] at hcomp
  have hsymm : H.IsSymm :=
    (arnoldiH_isSymm_and_tridiagonal_of_isSymm hKpd.isHermitian.isSymm hL hv₀ hnd).1
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  have hw_ne : Q *ᵥ x ≠ 0 := fun hw0 ↦ by
    have hqx : x = 0 := by
      have h := congrArg (Qᵀ *ᵥ ·) hw0
      rwa [mulVec_mulVec, hQ, one_mulVec, mulVec_zero] at h
    exact hx hqx
  have hdot : star x ⬝ᵥ H *ᵥ x = star (Q *ᵥ x) ⬝ᵥ K *ᵥ (Q *ᵥ x) := by
    rw [hHeq, star_trivial, star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  rw [hdot]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hKpd).2 hw_ne

/-- Leading `m ≤ k` sorted Ritz values extracted from a Hermitian `k × k` matrix `H`. -/
@[expose]
noncomputable def topRitzValues {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian)
    (m : ℕ) (hmk : m ≤ k) : Fin m → ℝ :=
  fun i ↦ hH.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩

theorem topRitzValues_def {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian)
    (m : ℕ) (hmk : m ≤ k) :
    topRitzValues hH m hmk =
      fun i ↦ hH.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩ := rfl

@[simp, grind =] theorem topRitzValues_apply {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (m : ℕ) (hmk : m ≤ k) (i : Fin m) :
    topRitzValues hH m hmk i =
      hH.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩ := rfl

/-- Columns of `topRitzBasisMatrix Q hH m hmk` viewed as `EuclideanSpace ℝ I` vectors. -/
@[expose] noncomputable def topRitzVectors {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hmk : m ≤ k) :
    Fin m → EuclideanSpace ℝ I :=
  fun i ↦ WithLp.toLp 2 (fun p ↦ topRitzBasisMatrix Q hH m hmk p i)

theorem topRitzVectors_def {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hmk : m ≤ k) :
    topRitzVectors Q hH m hmk =
      fun i ↦ WithLp.toLp 2 (fun p ↦ topRitzBasisMatrix Q hH m hmk p i) := rfl

@[simp, grind =] theorem topRitzVectors_apply {I : Type*} {k : ℕ} (Q : Matrix I (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (m : ℕ) (hmk : m ≤ k) (i : Fin m) :
    topRitzVectors Q hH m hmk i = WithLp.toLp 2 (fun p ↦ topRitzBasisMatrix Q hH m hmk p i) := rfl

/-- Fixed-seed (`v₀`), fixed-step (`k`) exact-arithmetic agreement between dense `K` and matrix-free
operator `mv` over the leading `m ≤ k` Lanczos Ritz modes (`0 < m`): positive dense Ritz values,
zero `maxRelEigenvalueErr`, orthonormal top-`m` bases `Q₁` and `Q₂`, zero `maxPrincipalAngle`,
identical `maxNormalizedResidualNorm`, and zero residual on exact breakdown
`arnoldiSubdiag L_dense v₀ (k - 1) = 0`. -/
@[expose] def Table1ExactStepAgreement {I : Type*} [Fintype I] (K : Matrix I I ℝ)
    (mv : (I → ℝ) → (I → ℝ)) (v₀ : EuclideanSpace ℝ I) (k m : ℕ) (hm : 0 < m)
    (hmk : m ≤ k) : Prop :=
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  ∃ (hH₁ : (arnoldiH L₁ v₀ k).IsHermitian) (hH₂ : (arnoldiH L₂ v₀ k).IsHermitian),
    let lam₁ := topRitzValues hH₁ m hmk; let lam₂ := topRitzValues hH₂ m hmk
    let Q₁ := topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk
    let Q₂ := topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk
    let v₁ := topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk
    let v₂ := topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk
    (∀ i, 0 < lam₁ i) ∧ maxRelEigenvalueErr lam₁ lam₂ = 0 ∧ Q₁ᵀ * Q₁ = 1 ∧ Q₂ᵀ * Q₂ = 1 ∧
      (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range Q₂.toEuclideanLin) = 0 ∧
      maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₂ v₂ =
        maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₁ v₁ ∧
      (arnoldiSubdiag L₁ v₀ (k - 1) = 0 →
        maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₂ v₂ = 0)

theorem table1ExactStepAgreement_iff {I : Type*} [Fintype I] (K : Matrix I I ℝ)
    (mv : (I → ℝ) → (I → ℝ)) (v₀ : EuclideanSpace ℝ I) (k m : ℕ) (hm : 0 < m)
    (hmk : m ≤ k) :
    Table1ExactStepAgreement K mv v₀ k m hm hmk ↔
      let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
      let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
      ∃ (hH₁ : (arnoldiH L₁ v₀ k).IsHermitian) (hH₂ : (arnoldiH L₂ v₀ k).IsHermitian),
        let lam₁ := topRitzValues hH₁ m hmk; let lam₂ := topRitzValues hH₂ m hmk
        let Q₁ := topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk
        let Q₂ := topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk
        let v₁ := topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk
        let v₂ := topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk
        (∀ i, 0 < lam₁ i) ∧ maxRelEigenvalueErr lam₁ lam₂ = 0 ∧ Q₁ᵀ * Q₁ = 1 ∧ Q₂ᵀ * Q₂ = 1 ∧
          (LinearMap.range Q₁.toEuclideanLin).maxPrincipalAngle
            (LinearMap.range Q₂.toEuclideanLin) = 0 ∧
          maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₂ v₂ =
            maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₁ v₁ ∧
          (arnoldiSubdiag L₁ v₀ (k - 1) = 0 →
            maxNormalizedResidualNorm K (lam₁ ⟨0, hm⟩) lam₂ v₂ = 0) := Iff.rfl

/-- Universal Table 1 exact-arithmetic validation contract at truncation rank `m` (`0 < m`):
for every nonzero starting vector `v₀` (`v₀ ≠ 0`) and every step count `k ≥ m` (`hmk`)
avoiding prior breakdown (`∀ j, j + 1 < k → arnoldiSubdiag L_dense v₀ j ≠ 0`), dense `K`
and matrix-free `mv` satisfy `Table1ExactStepAgreement K mv v₀ k m hm hmk`. -/
@[expose] def Table1ExactAgreement {I : Type*} [Fintype I] (K : Matrix I I ℝ)
    (mv : (I → ℝ) → (I → ℝ)) (m : ℕ) (hm : 0 < m) : Prop :=
  ∀ (v₀ : EuclideanSpace ℝ I), v₀ ≠ 0 → ∀ (k : ℕ) (hmk : m ≤ k),
    (∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) →
    Table1ExactStepAgreement K mv v₀ k m hm hmk

theorem table1ExactAgreement_iff {I : Type*} [Fintype I] (K : Matrix I I ℝ)
    (mv : (I → ℝ) → (I → ℝ)) (m : ℕ) (hm : 0 < m) :
    Table1ExactAgreement K mv m hm ↔
      ∀ (v₀ : EuclideanSpace ℝ I), v₀ ≠ 0 → ∀ (k : ℕ) (hmk : m ≤ k),
        (∀ j, j + 1 < k →
          arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) →
        Table1ExactStepAgreement K mv v₀ k m hm hmk := Iff.rfl

/-- **Universal exact-arithmetic validation theorem for matrix-free Lanczos**: given any
positive-definite matrix `K` (`hKpd : K.PosDef`) and matrix-free matvec `mv` satisfying
`∀ v, mv v = K *ᵥ v`, running `k`-step Lanczos from any nonzero seed `v₀` (with `0 < m ≤ k` and no
prior breakdown) satisfies `Table1ExactStepAgreement K mv v₀ k m hm hmk`. -/
theorem matvec_lanczos_table1_validation {I : Type*} [Fintype I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)}
    (hmv : ∀ v, mv v = K *ᵥ v) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k m : ℕ}
    (hm : 0 < m) (hmk : m ≤ k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) :
    Table1ExactStepAgreement K mv v₀ k m hm hmk := by
  classical
  have hk : 0 < k := hm.trans_le hmk
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  obtain ⟨-, hH₁, hH₂, hrest⟩ :=
    symmetric_ritz_substitution_invariant hKpd.isHermitian.isSymm (fun _ ↦ rfl) hmv hv₀ hk hnd
  have hHpd := posDef_arnoldiH_of_posDef hKpd hv₀ hk hnd
  have hlam_pos : ∀ i : Fin m, 0 < topRitzValues hH₁ m hmk i := fun i ↦ by
    let idx : Fin (Fintype.card (Fin k)) := ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩
    let j : Fin k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))) idx
    have heig : topRitzValues hH₁ m hmk i = hHpd.isHermitian.eigenvalues j := by
      change hH₁.eigenvalues₀ idx =
        hHpd.isHermitian.eigenvalues₀
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm j)
      rw [Equiv.symm_apply_apply]
    rw [heig]; exact hHpd.eigenvalues_pos j
  have hlam_eq : topRitzValues hH₂ m hmk = topRitzValues hH₁ m hmk := by
    ext i; exact congrFun (hrest hH₁ hH₂).1.symm _
  have hQ_eq : topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk =
      topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk := by
    ext p i; exact congrFun ((hrest hH₁ hH₂).2 _).1 p
  have hv_eq : topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk =
      topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk :=
    funext fun i ↦ WithLp.ofLp_injective 2
      (funext fun p ↦ congrArg (fun M : Matrix I (Fin m) ℝ ↦ M p i) hQ_eq.symm)
  have hQm1 : (topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk)ᵀ *
      topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk = 1 :=
    topRitzBasisMatrix_transpose_mul_self (arnoldiQ_transpose_mul_self L₁ hv₀ hnd) hH₁ m hmk
  have hQm2 : (topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk)ᵀ *
      topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk = 1 := by
    rw [← hQ_eq]; exact hQm1
  refine ⟨hH₁, hH₂, hlam_pos, ?_, hQm1, hQm2, ?_, ?_, fun hbd ↦ ?_⟩
  · rw [hlam_eq, maxRelEigenvalueErr_self]
  · exact (Submodule.maxPrincipalAngle_eq_zero_iff _ _).mpr
      (congrArg (fun M : Matrix I (Fin m) ℝ ↦ LinearMap.range M.toEuclideanLin) hQ_eq)
  · rw [hlam_eq, hv_eq]
  · have hL : ∀ v : EuclideanSpace ℝ I, L₁ v = K.toEuclideanLin v := fun _ ↦ rfl
    have hdecomp := isArnoldiDecomp_arnoldi hL hv₀ hk hnd
    have hv_eig : ∀ i : Fin m, K *ᵥ (topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk i).ofLp =
        topRitzValues hH₂ m hmk i • (topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk i).ofLp :=
      fun i ↦ by
        rw [hv_eq, hlam_eq]
        let idx : Fin (Fintype.card (Fin k)) :=
          ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩
        let j : Fin k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))) idx
        have hcol : (topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk i).ofLp =
            arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis j) := by ext p; rfl
        have hlam_i : topRitzValues hH₁ m hmk i = hH₁.eigenvalues j := by
          change hH₁.eigenvalues₀ idx =
            hH₁.eigenvalues₀
              ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm j)
          rw [Equiv.symm_apply_apply]
        rw [hcol, hlam_i]
        exact isArnoldiDecomp_mulVec_ritzVec_eq_of_subdiag_eq_zero hk hdecomp hbd
          (hH₁.mulVec_eigenvectorBasis j)
    exact maxNormalizedResidualNorm_eigenvectors (hlam_pos ⟨0, hm⟩) hv_eig

/-- Universal form of `matvec_lanczos_table1_validation` packaged as `Table1ExactAgreement`. -/
theorem matvec_lanczos_table1_agreement {I : Type*} [Fintype I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)}
    (hmv : ∀ v, mv v = K *ᵥ v) (m : ℕ) (hm : 0 < m) :
    Table1ExactAgreement K mv m hm :=
  fun _ hv₀ _ hmk hnd ↦ matvec_lanczos_table1_validation hKpd hmv hv₀ hm hmk hnd

namespace TensorGrid

/-- **End-to-end BTTB Lanczos validation** for any even kernel `c` making
`grid.stationaryCovMatrix c` positive definite and any padding `2 * grid.shape r - 1 ≤ M r`
(`grid.bttbRealMatvec M c`). -/
theorem bttb_lanczos_table1_validation {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ r, NeZero (M r)] (hM : ∀ r, 2 * grid.shape r - 1 ≤ M r) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) (hKpd : (grid.stationaryCovMatrix c).PosDef)
    {v₀ : EuclideanSpace ℝ (GridIdx grid)} (hv₀ : v₀ ≠ 0) {k m : ℕ} (hm : 0 < m)
    (hmk : m ≤ k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (grid.stationaryCovMatrix c *ᵥ v.ofLp)) v₀ j ≠ 0) :
    Table1ExactStepAgreement (grid.stationaryCovMatrix c) (grid.bttbRealMatvec M c)
      v₀ k m hm hmk :=
  matvec_lanczos_table1_validation hKpd
    (fun v ↦ (grid.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even hM hc v).symm)
    hv₀ hm hmk hnd

/-- **End-to-end masked-domain BTTB Lanczos validation** for `grid.maskedFFTMatvec Ω M c` against
`grid.maskedCovMatrix Ω c`. -/
theorem masked_bttb_lanczos_table1_validation {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {M : Fin d → ℕ} [∀ r, NeZero (M r)]
    (hM : ∀ r, 2 * grid.shape r - 1 ≤ M r) {c : (Fin d → ℝ) → ℝ}
    (hKpd : (grid.maskedCovMatrix Ω c).PosDef) {v₀ : EuclideanSpace ℝ Ω} (hv₀ : v₀ ≠ 0)
    {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (grid.maskedCovMatrix Ω c *ᵥ v.ofLp)) v₀ j ≠ 0) :
    Table1ExactStepAgreement (grid.maskedCovMatrix Ω c) (grid.maskedFFTMatvec Ω M c)
      v₀ k m hm hmk :=
  matvec_lanczos_table1_validation hKpd
    (fun v ↦ grid.maskedFFTMatvec_eq_maskedCovMatrix_mulVec Ω hM c v) hv₀ hm hmk hnd

/-- **Table 1 exact-arithmetic validation summary**: on every configuration of Table 1
(`grid256OneD`, `grid4096OneD`, `grid32x32`, `grid8x8x8`, `grid20x20` with `paperNonsepKernel`,
`lShapeMask`, and `circularCutoutMask` on `grid48x48`), the covariance matrix is `PosDef` and
exact-arithmetic BTTB / masked-FFT Lanczos with minimal padding `minPaddedShape` satisfies
`Table1ExactAgreement` (`0 < lam_dense`, `maxRelEigenvalueErr = 0`, orthonormal Ritz bases,
`maxPrincipalAngle = 0`, identical `maxNormalizedResidualNorm`, and zero residual upon exact
breakdown). -/
theorem paper_table1_exact_arithmetic_validation :
    ((grid256OneD.stationaryCovMatrix (squaredExpKernel 0.05)).PosDef ∧
      Table1ExactAgreement (grid256OneD.stationaryCovMatrix (squaredExpKernel 0.05))
        (grid256OneD.bttbRealMatvec grid256OneD.minPaddedShape (squaredExpKernel 0.05))
        15 (by decide)) ∧
    ((grid4096OneD.stationaryCovMatrix (squaredExpKernel 0.05)).PosDef ∧
      Table1ExactAgreement (grid4096OneD.stationaryCovMatrix (squaredExpKernel 0.05))
        (grid4096OneD.bttbRealMatvec grid4096OneD.minPaddedShape (squaredExpKernel 0.05))
        15 (by decide)) ∧
    ((grid32x32.stationaryCovMatrix (squaredExpKernel 0.2)).PosDef ∧
      Table1ExactAgreement (grid32x32.stationaryCovMatrix (squaredExpKernel 0.2))
        (grid32x32.bttbRealMatvec grid32x32.minPaddedShape (squaredExpKernel 0.2))
        15 (by decide)) ∧
    ((grid8x8x8.stationaryCovMatrix (squaredExpKernel 0.2)).PosDef ∧
      Table1ExactAgreement (grid8x8x8.stationaryCovMatrix (squaredExpKernel 0.2))
        (grid8x8x8.bttbRealMatvec grid8x8x8.minPaddedShape (squaredExpKernel 0.2))
        10 (by decide)) ∧
    ((grid20x20.stationaryCovMatrix paperNonsepKernel).PosDef ∧
      Table1ExactAgreement (grid20x20.stationaryCovMatrix paperNonsepKernel)
        (grid20x20.bttbRealMatvec grid20x20.minPaddedShape paperNonsepKernel)
        12 (by decide)) ∧
    ((grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15)).PosDef ∧
      Table1ExactAgreement (grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15))
        (grid48x48.maskedFFTMatvec lShapeMask grid48x48.minPaddedShape (squaredExpKernel 0.15))
        6 (by decide)) ∧
    ((grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)).PosDef ∧
      Table1ExactAgreement
        (grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15))
        (grid48x48.maskedFFTMatvec circularCutoutMask grid48x48.minPaddedShape
          (squaredExpKernel 0.15)) 6 (by decide)) := by
  refine ⟨⟨paper_table1_grids_posDef.1, fun _ hv₀ _ hmk hnd ↦
      grid256OneD.bttb_lanczos_table1_validation grid256OneD.two_mul_shape_sub_one_le_minPaddedShape
        (squaredExpKernel_neg 0.05) paper_table1_grids_posDef.1 hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.1, fun _ hv₀ _ hmk hnd ↦
      grid4096OneD.bttb_lanczos_table1_validation
        grid4096OneD.two_mul_shape_sub_one_le_minPaddedShape
        (squaredExpKernel_neg 0.05) paper_table1_grids_posDef.2.1 hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.2.1, fun _ hv₀ _ hmk hnd ↦
      grid32x32.bttb_lanczos_table1_validation grid32x32.two_mul_shape_sub_one_le_minPaddedShape
        (squaredExpKernel_neg 0.2) paper_table1_grids_posDef.2.2.1 hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.2.2.1, fun _ hv₀ _ hmk hnd ↦
      grid8x8x8.bttb_lanczos_table1_validation grid8x8x8.two_mul_shape_sub_one_le_minPaddedShape
        (squaredExpKernel_neg 0.2) paper_table1_grids_posDef.2.2.2.1 hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.2.2.2.1, fun _ hv₀ _ hmk hnd ↦
      grid20x20.bttb_lanczos_table1_validation grid20x20.two_mul_shape_sub_one_le_minPaddedShape
        (mahalanobisGaussianKernel_neg paperNonsepMatrix) paper_table1_grids_posDef.2.2.2.2.1
        hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.2.2.2.2.1, fun _ hv₀ _ hmk hnd ↦
      grid48x48.masked_bttb_lanczos_table1_validation lShapeMask
        grid48x48.two_mul_shape_sub_one_le_minPaddedShape paper_table1_grids_posDef.2.2.2.2.2.1
        hv₀ (by decide) hmk hnd⟩,
    ⟨paper_table1_grids_posDef.2.2.2.2.2.2.1, fun _ hv₀ _ hmk hnd ↦
      grid48x48.masked_bttb_lanczos_table1_validation circularCutoutMask
        grid48x48.two_mul_shape_sub_one_le_minPaddedShape paper_table1_grids_posDef.2.2.2.2.2.2.1
        hv₀ (by decide) hmk hnd⟩⟩

/-! ### 5. Non-Vacuous Joint-Hypotheses Instantiation Witnesses -/

private lemma arnoldiSubdiag_single_zero_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {p₀ p₁ : I} (hne : p₁ ≠ p₀) (hK : K p₁ p₀ ≠ 0) :
    let v₀ : EuclideanSpace ℝ I := EuclideanSpace.single p₀ 1
    v₀ ≠ 0 ∧ ∀ j, j + 1 < 2 →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0 := by
  intro v₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) p₀
    simp [v₀] at h
  refine ⟨hv₀_ne, fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by omega
  let L : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  have hnorm_v₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hq0 : arnoldiBasis L v₀ 0 = v₀ := by
    rw [arnoldiBasis_zero, hnorm_v₀, inv_one, one_smul]
  have hres_p1 : (arnoldiResidualVec L v₀ 0).ofLp p₁ = K p₁ p₀ := by
    rw [arnoldiResidualVec_def, Finset.sum_range_one, hq0]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, L, Matrix.mulVec, dotProduct, v₀,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [hne]
  intro hsub0
  have hvec0 : arnoldiResidualVec L v₀ 0 = 0 := norm_eq_zero.mp hsub0
  have hp1_zero : (arnoldiResidualVec L v₀ 0).ofLp p₁ = 0 := by rw [hvec0]; rfl
  exact hK (hres_p1.symm.trans hp1_zero)

/-- **Non-vacuous `unitGrid3` joint-hypotheses witness (`k = 3, m = 2`)**: for `unitGrid3` and
`negSpecRealKernel` (whose circulant embedding has a negative eigenvalue), the seed
`v₀ = EuclideanSpace.single 0 1` has `3` linearly independent Krylov iterates, directly
instantiating `bttb_lanczos_table1_validation` at `(k = 3, m = 2)` AND achieving exact residual
`0` at `k = 3` with zero un-discharged hypotheses. -/
theorem unitGrid3_negSpec_table1_validation_witness :
    let i₀ : GridIdx unitGrid3 := fun k ↦ ⟨0, unitGrid3.shape_pos k⟩
    let v₀ : EuclideanSpace ℝ (GridIdx unitGrid3) := EuclideanSpace.single i₀ 1
    let K := unitGrid3.stationaryCovMatrix negSpecRealKernel
    K.PosDef ∧
      Table1ExactStepAgreement K (unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel)
        v₀ 3 2 (by decide) (by decide) ∧
      Table1ExactStepAgreement K (unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel)
        v₀ 3 3 (by decide) (by decide) := by
  intro i₀ v₀ K
  have hpd := posDef_stationaryCovMatrix_unitGrid3_negSpec
  let i₁ : GridIdx unitGrid3 :=
    fun k ↦ ⟨1, by obtain rfl : k = 0 := Fin.eq_zero k; rw [unitGrid3_shape_zero]; decide⟩
  let i₂ : GridIdx unitGrid3 :=
    fun k ↦ ⟨2, by obtain rfl : k = 0 := Fin.eq_zero k; rw [unitGrid3_shape_zero]; decide⟩
  have hsum : ∀ f : GridIdx unitGrid3 → ℝ,
      ∑ j : GridIdx unitGrid3, f j = f i₀ + f i₁ + f i₂ := fun f ↦ by
    let e : Fin 3 ≃ GridIdx unitGrid3 := (finOneGridIdxEquiv unitGrid3).symm
    rw [← e.sum_comp, Fin.sum_univ_three]
    rfl
  have hK_entry : K i₀ i₀ = 1 ∧ K i₁ i₀ = 3 / 4 ∧ K i₂ i₀ = 1 / 5 ∧
      K i₁ i₁ = 1 ∧ K i₁ i₂ = 3 / 4 ∧ K i₂ i₁ = 3 / 4 ∧ K i₂ i₂ = 1 ∧ K i₀ i₁ = 3 / 4 ∧
      K i₀ i₂ = 1 / 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [K, stationaryCovMatrix_apply, negSpecRealKernel_apply, i₀, i₁, i₂] <;> norm_num
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i₀
    simp [v₀] at h
  have hv1 : (K.toEuclideanLin v₀).ofLp i₁ = 3 / 4 ∧ (K.toEuclideanLin v₀).ofLp i₂ = 1 / 5 ∧
      (K.toEuclideanLin v₀).ofLp i₀ = 1 := by
    have hmul : ∀ p : GridIdx unitGrid3, (K.toEuclideanLin v₀).ofLp p = K p i₀ := fun p ↦ by
      simp [Matrix.toLpLin_apply, v₀, EuclideanSpace.single]
    refine ⟨by rw [hmul, hK_entry.2.1], by rw [hmul, hK_entry.2.2.1], by rw [hmul, hK_entry.1]⟩
  have hv2 : (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₁ = 33 / 20 ∧
      (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₂ = 77 / 80 := by
    have hmul2 : ∀ p : GridIdx unitGrid3,
        (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp p =
          K p i₀ * 1 + K p i₁ * (3 / 4) + K p i₂ * (1 / 5) := fun p ↦
      calc (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp p
          = ∑ j : GridIdx unitGrid3, K p j * (K.toEuclideanLin v₀).ofLp j := rfl
        _ = K p i₀ * (K.toEuclideanLin v₀).ofLp i₀ +
              K p i₁ * (K.toEuclideanLin v₀).ofLp i₁ +
              K p i₂ * (K.toEuclideanLin v₀).ofLp i₂ := hsum _
        _ = K p i₀ * 1 + K p i₁ * (3 / 4) + K p i₂ * (1 / 5) := by
              rw [hv1.2.2, hv1.1, hv1.2.1]
    refine ⟨?_, ?_⟩
    · rw [hmul2 i₁, hK_entry.2.1, hK_entry.2.2.2.1, hK_entry.2.2.2.2.1]; norm_num
    · rw [hmul2 i₂, hK_entry.2.2.1, hK_entry.2.2.2.2.2.1, hK_entry.2.2.2.2.2.2.1]; norm_num
  have hlin : LinearIndependent ℝ (fun t : Fin 3 ↦ (K.toEuclideanLin^[t.1]) v₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₀
    have hc1 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₁
    have hc2 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₂
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
      Function.iterate_succ_apply', id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hc0 hc1 hc2
    have hv0_0 : v₀.ofLp i₀ = 1 := by simp [v₀]
    have hv0_1 : v₀.ofLp i₁ = 0 := by
      simp [v₀, EuclideanSpace.single, show i₁ ≠ i₀ by
        intro h; have := congrArg (fun f : GridIdx unitGrid3 ↦ (f 0).val) h; simp [i₀, i₁] at this]
    have hv0_2 : v₀.ofLp i₂ = 0 := by
      simp [v₀, EuclideanSpace.single, show i₂ ≠ i₀ by
        intro h; have := congrArg (fun f : GridIdx unitGrid3 ↦ (f 0).val) h; simp [i₀, i₂] at this]
    change c 0 * v₀.ofLp i₀ + c 1 * (K.toEuclideanLin v₀).ofLp i₀ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₀ = 0 at hc0
    change c 0 * v₀.ofLp i₁ + c 1 * (K.toEuclideanLin v₀).ofLp i₁ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₁ = 0 at hc1
    change c 0 * v₀.ofLp i₂ + c 1 * (K.toEuclideanLin v₀).ofLp i₂ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₂ = 0 at hc2
    rw [hv0_0, hv1.2.2] at hc0
    rw [hv0_1, hv1.1, hv2.1] at hc1
    rw [hv0_2, hv1.2.1, hv2.2] at hc2
    have hc2_0 : c 2 = 0 := by linarith
    have hc1_0 : c 1 = 0 := by linarith
    have hc0_0 : c 0 = 0 := by rw [hc1_0, hc2_0] at hc0; linarith
    intro t; fin_cases t <;> assumption
  have hnd : ∀ j, j + 1 < 3 → arnoldiSubdiag
      (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0 :=
    arnoldiSubdiag_ne_zero_of_linearIndependent_iterate K.toEuclideanLin hlin
  have hM6 : ∀ r : Fin 1, 2 * unitGrid3.shape r - 1 ≤ (fun _ ↦ 6 : Fin 1 → ℕ) r := fun r ↦ by
    fin_cases r; decide
  exact ⟨hpd,
    unitGrid3.bttb_lanczos_table1_validation hM6 negSpecRealKernel_even hpd hv₀_ne (by decide)
      (by decide) hnd,
    unitGrid3.bttb_lanczos_table1_validation hM6 negSpecRealKernel_even hpd hv₀_ne (by decide)
      (by decide) hnd⟩

/-- **Non-vacuous `grid2x3LMask` joint-hypotheses witness (`k = 2, m = 2`)**: instantiates
`masked_bttb_lanczos_table1_validation` unconditionally on `grid2x3LMask` with `squaredExpKernel 1`.
-/
theorem grid2x3LMask_squaredExpKernel_table1_validation_witness :
    let KΩ := grid2x3.maskedCovMatrix grid2x3LMask (squaredExpKernel 1)
    let p₀ : grid2x3LMask := ⟨grid2x3Cell 0 0, by simp [mem_grid2x3LMask]⟩
    let v₀ : EuclideanSpace ℝ grid2x3LMask := EuclideanSpace.single p₀ 1
    KΩ.PosDef ∧ v₀ ≠ 0 ∧
      (∀ j, j + 1 < 2 → arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (KΩ *ᵥ v.ofLp)) v₀ j ≠ 0) ∧
      Table1ExactStepAgreement KΩ
        (grid2x3.maskedFFTMatvec grid2x3LMask grid2x3.minPaddedShape (squaredExpKernel 1))
        v₀ 2 2 (by decide) (by decide) := by
  intro KΩ p₀ v₀
  have hpd : KΩ.PosDef := grid2x3.maskedCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub
    grid2x3LMask (isStrictlyPositiveDefiniteSub_squaredExpKernel one_pos)
  let p₁ : grid2x3LMask := ⟨grid2x3Cell 0 1, by simp [mem_grid2x3LMask]⟩
  have hne : p₁ ≠ p₀ := fun h ↦ by
    have h1 := congrArg (fun q : grid2x3LMask ↦ (q.1 1).val) h
    simp [p₀, p₁] at h1
  obtain ⟨hv₀_ne, hnd⟩ := arnoldiSubdiag_single_zero_ne_zero (K := KΩ) hne
    (by dsimp only [KΩ]; rw [maskedCovMatrix_apply]; exact (squaredExpKernel_pos 1 _).ne')
  exact ⟨hpd, hv₀_ne, hnd, grid2x3.masked_bttb_lanczos_table1_validation grid2x3LMask
    grid2x3.two_mul_shape_sub_one_le_minPaddedShape hpd hv₀_ne (by decide) (by decide) hnd⟩

/-- **Non-vacuous Table 1 masked-domain witness (`k = 2, m = 2`)**: unconditionally instantiates
`masked_bttb_lanczos_table1_validation` on both Table 1 masked configurations (`lShapeMask` and
`circularCutoutMask` on `grid48x48` with `squaredExpKernel 0.15`). -/
theorem table1_maskedDomains_twoStep_nonvacuity_witness :
    (∃ v₀ : EuclideanSpace ℝ lShapeMask, v₀ ≠ 0 ∧
      (∀ j, j + 1 < 2 → arnoldiSubdiag
        (fun v ↦ WithLp.toLp 2
          (grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15) *ᵥ v.ofLp)) v₀ j ≠ 0) ∧
      Table1ExactStepAgreement
        (grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15))
        (grid48x48.maskedFFTMatvec lShapeMask grid48x48.minPaddedShape (squaredExpKernel 0.15))
        v₀ 2 2 (by decide) (by decide)) ∧
    (∃ v₀ : EuclideanSpace ℝ circularCutoutMask, v₀ ≠ 0 ∧
      (∀ j, j + 1 < 2 → arnoldiSubdiag
        (fun v ↦ WithLp.toLp 2
          (grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15) *ᵥ v.ofLp))
        v₀ j ≠ 0) ∧
      Table1ExactStepAgreement
        (grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15))
        (grid48x48.maskedFFTMatvec circularCutoutMask grid48x48.minPaddedShape
          (squaredExpKernel 0.15))
        v₀ 2 2 (by decide) (by decide)) := by
  let c₀ : GridIdx grid48x48 := fun k ↦ ⟨0, grid48x48.shape_pos k⟩
  let c₁ : GridIdx grid48x48 := fun k ↦
    if hk : k.val = 0 then ⟨1, by rw [grid48x48_shape]; decide⟩
    else ⟨0, grid48x48.shape_pos k⟩
  have hne_c : c₁ ≠ c₀ := fun h ↦ by
    have h0 := congrArg (fun f : GridIdx grid48x48 ↦ (f 0).val) h
    simp [c₀, c₁] at h0
  have hc0_L : c₀ ∈ lShapeMask := by simp [mem_lShapeMask, c₀]
  have hc1_L : c₁ ∈ lShapeMask := by simp [mem_lShapeMask, c₁]
  have hc0_C : c₀ ∈ circularCutoutMask := by simp [mem_circularCutoutMask, c₀]
  have hc1_C : c₁ ∈ circularCutoutMask := by simp [mem_circularCutoutMask, c₁]
  obtain ⟨hvL, hndL⟩ := arnoldiSubdiag_single_zero_ne_zero
    (K := grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15))
    (p₀ := ⟨c₀, hc0_L⟩) (p₁ := ⟨c₁, hc1_L⟩)
    (fun h ↦ hne_c (congrArg Subtype.val h))
    (by rw [maskedCovMatrix_apply]; exact (squaredExpKernel_pos 0.15 _).ne')
  obtain ⟨hvC, hndC⟩ := arnoldiSubdiag_single_zero_ne_zero
    (K := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15))
    (p₀ := ⟨c₀, hc0_C⟩) (p₁ := ⟨c₁, hc1_C⟩)
    (fun h ↦ hne_c (congrArg Subtype.val h))
    (by rw [maskedCovMatrix_apply]; exact (squaredExpKernel_pos 0.15 _).ne')
  exact ⟨⟨_, hvL, hndL, grid48x48.masked_bttb_lanczos_table1_validation lShapeMask
      grid48x48.two_mul_shape_sub_one_le_minPaddedShape paper_table1_grids_posDef.2.2.2.2.2.1
      hvL (by decide) (by decide) hndL⟩,
    ⟨_, hvC, hndC, grid48x48.masked_bttb_lanczos_table1_validation circularCutoutMask
      grid48x48.two_mul_shape_sub_one_le_minPaddedShape paper_table1_grids_posDef.2.2.2.2.2.2.1
      hvC (by decide) (by decide) hndC⟩⟩

end TensorGrid

end EndToEndValidation

end Papers.arxiv_2609_26459
