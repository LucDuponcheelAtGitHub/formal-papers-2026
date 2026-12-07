/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Storror Carter, "Parameterising
   Gaussian Graphical Models", arXiv:2609.00288 (v1), https://arxiv.org/abs/2609.00288v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PartialCorrelation.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Covariance, Correlation, Precision, and Negative Partial Correlation Parameterisations

This module formalizes the matrix parameterisations and dualities of Sections 2 and 3 of
Jack Storror Carter, *Parameterising Gaussian Graphical Models* (`arXiv:2609.00288v1`):

1. **Covariance and correlation**: correlation matrices
   (`IsCorrelationMatrix`), the scaling operator `cov2cor`, diagonal congruence `scaleMatrix`,
   the bijection `\Sigma \leftrightarrow (\sigma^2, R)` via `covToVarCorr` and `varCorrToCov`,
   off-diagonal covariance non-invariance under diagonal scaling, and scale invariance of
   `cov2cor`.
2. **Precision and negative partial correlation**: the negative partial
   correlation matrix `\Delta = cov2cor(\Theta)` (`negPartialCorr`), diagonal transformation
   `\Theta(Y) = b^{-1} \Theta b^{-1}` (`scaleMatrix_inv`), scale invariance of `\Delta`, the
   `(\theta, \Delta)` parameterisation (`precToDiagPartCorr`, `diagPartCorrToPrec`), involutive
   duality `R = cov2cor(\Delta^{-1})` and `\Delta = cov2cor(R^{-1})`, and the bridge to
   `TauCeti.partialCorrelationGram`.

## Main declarations

- `IsCorrelationMatrix`, `cov2cor`, `scaleMatrix`, `covToVarCorr`, `varCorrToCov`
- `varCorrToCov_covToVarCorr`, `covToVarCorr_varCorrToCov`, `cov2cor_scaleMatrix_pos`,
  `cov2cor_scaleMatrix_ne_zero`, `cov2cor_scaleMatrix_of_mul_pos`, `cov2cor_scaleMatrix_eq_iff`
- `negPartialCorr`, `precToDiagPartCorr`, `diagPartCorrToPrec`
- `scaleMatrix_inv`, `negPartialCorr_scaleMatrix_pos`, `negPartialCorr_scaleMatrix_ne_zero`,
  `negPartialCorr_scaleMatrix_of_mul_pos`, `negPartialCorr_scaleMatrix_eq_iff`
- `diagPartCorrToPrec_precToDiagPartCorr`, `precToDiagPartCorr_diagPartCorrToPrec`
- `cov2cor_inv_negPartialCorr_eq_corr`, `cov2cor_inv_corr_eq_negPartialCorr`,
  `IsCorrelationMatrix.cov2cor_inv_cov2cor_inv`
- `isCorrelationMatrix_partialCorrelationGram`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`):
- Table 1 (`lines 79–99`)
- Section 2 (`lines 103–127`)
- Section 3 (`lines 128–149`)

## Formalization Notes

All parameterisation and duality identities in Sections 2 and 3 hold as stated once diagonal
rescaling `b_i` has uniform sign (`∀ i j, 0 < b_i * b_j`, and in particular `b_i > 0` or
`b_i < 0`, as in `cov2cor_scaleMatrix_of_mul_pos` and `negPartialCorr_scaleMatrix_of_mul_pos`;
more generally `cov2cor_scaleMatrix_eq_iff` and `negPartialCorr_scaleMatrix_eq_iff` give exact
necessary and sufficient conditions); see `README.md#formalization-notes` (item 2) and
`SingularAndErrata.lean` for `main.tex` lines 112–120 & 140–144.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix

section CovAndCorrBasic

variable {ι : Type*}

/-- A real square matrix is a correlation matrix if it is positive definite with unit diagonal. -/
def IsCorrelationMatrix (R : Matrix ι ι ℝ) : Prop :=
  R.PosDef ∧ ∀ i, R i i = 1

/-- Unfolding characterization of `IsCorrelationMatrix`. -/
@[simp, grind =]
theorem isCorrelationMatrix_iff (R : Matrix ι ι ℝ) :
    IsCorrelationMatrix R ↔ R.PosDef ∧ ∀ i, R i i = 1 :=
  Iff.rfl

/-- Every correlation matrix is positive definite. -/
theorem IsCorrelationMatrix.posDef {R : Matrix ι ι ℝ} (hR : IsCorrelationMatrix R) : R.PosDef :=
  hR.1

/-- Every diagonal entry of a correlation matrix is `1`. -/
theorem IsCorrelationMatrix.diag {R : Matrix ι ι ℝ} (hR : IsCorrelationMatrix R) (i : ι) :
    R i i = 1 :=
  hR.2 i

/-- Scale a real square matrix into a correlation-like matrix by dividing entry `(i, j)` by
`Real.sqrt (M i i * M j j)` (corresponding to `cov2cor` in R). -/
def cov2cor (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ M i j / Real.sqrt (M i i * M j j)

/-- Unapplied definition of `cov2cor`. -/
theorem cov2cor_def (M : Matrix ι ι ℝ) :
    cov2cor M = Matrix.of fun i j ↦ M i j / Real.sqrt (M i i * M j j) :=
  (rfl)

/-- Entrywise formula for `cov2cor`. -/
@[simp, grind =]
theorem cov2cor_apply (M : Matrix ι ι ℝ) (i j : ι) :
    cov2cor M i j = M i j / Real.sqrt (M i i * M j j) :=
  (rfl)

/-- `cov2cor M` is positive definite whenever `M` is positive definite. -/
theorem PosDef.cov2cor_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : (cov2cor M).PosDef := by
  classical
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, cov2cor_apply]
    have hij : M j i = M i j := by
      have h := hM.isHermitian.apply j i
      simpa [star_trivial] using h.symm
    rw [hij, mul_comm (M j j) (M i i)]
  · intro x hx
    have hs_ne : ∀ i, Real.sqrt (M i i) ≠ 0 :=
      fun i ↦ (Real.sqrt_pos.mpr hM.diag_pos).ne'
    let y : ι →₀ ℝ := Finsupp.onFinset x.support (fun i ↦ x i / Real.sqrt (M i i)) fun i hi ↦ by
      by_contra hnot
      have hx0 : x i = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hx0] at hi
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      ext i
      have hyi : y i = 0 := congrFun (congrArg DFunLike.coe hy0) i
      simpa [y, hs_ne i] using hyi
    have hy_apply : ∀ i, y i = x i / Real.sqrt (M i i) := fun _ ↦ rfl
    have hsupp : y.support = x.support := by
      ext i
      simp [y, Finsupp.mem_support_iff, hs_ne i]
    have hy_pos := hM.2 (x := y) hy_ne
    have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * cov2cor M i j * xj) =
        (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * M i j * yj) := by
      rw [Finsupp.sum, Finsupp.sum, hsupp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum, Finsupp.sum, hsupp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial, hy_apply, cov2cor_apply]
      have hi_nonneg : 0 ≤ M i i := hM.diag_pos.le
      rw [Real.sqrt_mul hi_nonneg]
      ring
    rw [hsum_eq]
    exact hy_pos

/-- The diagonal of `cov2cor M` is identically `1` when `M` is positive definite. -/
theorem PosDef.cov2cor_diag {M : Matrix ι ι ℝ} (hM : M.PosDef) (i : ι) : cov2cor M i i = 1 := by
  have hi : 0 < M i i := hM.diag_pos
  simp only [cov2cor_apply, Real.sqrt_mul_self hi.le]
  exact div_self hi.ne'

/-- `cov2cor M` is a correlation matrix whenever `M` is positive definite. -/
theorem PosDef.isCorrelationMatrix_cov2cor {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsCorrelationMatrix (cov2cor M) :=
  ⟨PosDef.cov2cor_posDef hM, PosDef.cov2cor_diag hM⟩

/-- Applying `cov2cor` to an existing correlation matrix returns the matrix itself. -/
theorem IsCorrelationMatrix.cov2cor_eq_self {R : Matrix ι ι ℝ} (hR : IsCorrelationMatrix R) :
    cov2cor R = R := by
  ext i j
  simp [cov2cor_apply, hR.diag i, hR.diag j]

end CovAndCorrBasic

section CovAndCorr

variable {ι : Type*}

/-- Diagonal congruence scaling `diagonal b * M * diagonal b` corresponding to `Y = a + b X`. -/
def scaleMatrix [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal b * M * diagonal b

/-- Unapplied definition of `scaleMatrix`. -/
theorem scaleMatrix_def [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (M : Matrix ι ι ℝ) :
    scaleMatrix b M = diagonal b * M * diagonal b :=
  (rfl)

/-- Entrywise formula for `scaleMatrix`. -/
@[simp, grind =]
theorem scaleMatrix_apply [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (M : Matrix ι ι ℝ)
    (i j : ι) : scaleMatrix b M i j = b i * M i j * b j := by
  simp only [scaleMatrix, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']

/-- Map a covariance matrix `\Sigma` to its marginal variances `\sigma^2` and correlation matrix
`cov2cor \Sigma`. -/
def covToVarCorr (sigmaMat : Matrix ι ι ℝ) : (ι → ℝ) × Matrix ι ι ℝ :=
  (sigmaMat.diag, cov2cor sigmaMat)

/-- Unfolding lemma for `covToVarCorr`. -/
theorem covToVarCorr_def (sigmaMat : Matrix ι ι ℝ) :
    covToVarCorr sigmaMat = (sigmaMat.diag, cov2cor sigmaMat) :=
  (rfl)

/-- Marginal variance projection of `covToVarCorr`. -/
@[simp]
theorem covToVarCorr_fst (sigmaMat : Matrix ι ι ℝ) :
    (covToVarCorr sigmaMat).1 = sigmaMat.diag :=
  (rfl)

/-- Correlation projection of `covToVarCorr`. -/
@[simp]
theorem covToVarCorr_snd (sigmaMat : Matrix ι ι ℝ) :
    (covToVarCorr sigmaMat).2 = cov2cor sigmaMat :=
  (rfl)

/-- Reconstruct a covariance matrix `\Sigma = \sigma R \sigma` from marginal variances `\sigma^2`
and correlation matrix `R`. -/
def varCorrToCov [Fintype ι] [DecidableEq ι] (σSq : ι → ℝ) (R : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  diagonal (fun i ↦ Real.sqrt (σSq i)) * R * diagonal (fun i ↦ Real.sqrt (σSq i))

/-- Unapplied definition of `varCorrToCov`. -/
theorem varCorrToCov_def [Fintype ι] [DecidableEq ι] (σSq : ι → ℝ) (R : Matrix ι ι ℝ) :
    varCorrToCov σSq R =
      diagonal (fun i ↦ Real.sqrt (σSq i)) * R * diagonal (fun i ↦ Real.sqrt (σSq i)) :=
  (rfl)

/-- Entrywise formula for `varCorrToCov`. -/
@[simp, grind =]
theorem varCorrToCov_apply [Fintype ι] [DecidableEq ι] (σSq : ι → ℝ) (R : Matrix ι ι ℝ)
    (i j : ι) : varCorrToCov σSq R i j = Real.sqrt (σSq i) * R i j * Real.sqrt (σSq j) := by
  simp only [varCorrToCov, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']

section CovAndCorrProps

variable [Fintype ι] [DecidableEq ι]

private lemma posDef_diagonal_congr {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : (diagonal d * M * diagonal d).PosDef := by
  have hu : IsUnit (diagonal d) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hstar : star (diagonal d) = diagonal d := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hconj := hu.posDef_star_left_conjugate_iff.mpr hM
  rwa [hstar] at hconj

/-- Positive-definite congruence preserves `PosDef` under `scaleMatrix`. -/
theorem PosDef.scaleMatrix {M : Matrix ι ι ℝ} (hM : M.PosDef) {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) :
    (scaleMatrix b M).PosDef :=
  posDef_diagonal_congr hb hM

/-- `cov2cor M` equals the symmetric diagonal congruence by `(Real.sqrt (M i i))⁻¹` when `M` is
positive definite. -/
theorem cov2cor_eq_diagonal_mul {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    cov2cor M =
      diagonal (fun i ↦ (Real.sqrt (M i i))⁻¹) * M *
        diagonal (fun i ↦ (Real.sqrt (M i i))⁻¹) := by
  ext i j
  have hi : 0 ≤ M i i := hM.diag_pos.le
  simp only [cov2cor_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [Real.sqrt_mul hi, div_eq_mul_inv, mul_inv]
  ring

/-- `varCorrToCov \sigma^2 R` is positive definite when `\sigma^2 > 0` and `R` is positive
definite. -/
theorem varCorrToCov_posDef {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {R : Matrix ι ι ℝ}
    (hR : R.PosDef) : (varCorrToCov σSq R).PosDef := by
  rw [varCorrToCov_def]
  exact posDef_diagonal_congr (fun i ↦ (Real.sqrt_pos.mpr (hσ i)).ne') hR

/-- `varCorrToCov` is a left inverse to `covToVarCorr` on positive-definite covariance matrices
(`\Sigma = \sigma R \sigma`). -/
theorem varCorrToCov_covToVarCorr {sigmaMat : Matrix ι ι ℝ} (hS : sigmaMat.PosDef) :
    varCorrToCov sigmaMat.diag (cov2cor sigmaMat) = sigmaMat := by
  ext i j
  have hi_pos : 0 ≤ sigmaMat i i := hS.diag_pos.le
  have hi : Real.sqrt (sigmaMat i i) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
  have hj : Real.sqrt (sigmaMat j j) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
  simp only [varCorrToCov_apply, diag_apply, cov2cor_apply, Real.sqrt_mul hi_pos]
  field_simp [hi, hj]

/-- `covToVarCorr` is a left inverse to `varCorrToCov` on positive marginal variances and
correlation matrices. -/
theorem covToVarCorr_varCorrToCov {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {R : Matrix ι ι ℝ}
    (hR : IsCorrelationMatrix R) :
    covToVarCorr (varCorrToCov σSq R) = (σSq, R) := by
  have hdiag : (varCorrToCov σSq R).diag = σSq := by
    ext i
    rw [diag_apply, varCorrToCov_apply, hR.diag i, mul_one, Real.mul_self_sqrt (hσ i).le]
  have hcorr : cov2cor (varCorrToCov σSq R) = R := by
    ext i j
    rw [cov2cor_apply, varCorrToCov_apply, varCorrToCov_apply, varCorrToCov_apply,
      hR.diag i, hR.diag j, mul_one, mul_one, Real.mul_self_sqrt (hσ i).le,
      Real.mul_self_sqrt (hσ j).le, Real.sqrt_mul (hσ i).le]
    have hi : Real.sqrt (σSq i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
    have hj : Real.sqrt (σSq j) ≠ 0 := (Real.sqrt_pos.mpr (hσ j)).ne'
    field_simp [hi, hj]
  exact Prod.ext hdiag hcorr

/-- The diagonal of `varCorrToCov \sigma^2 R` recovers `\sigma^2` when `\sigma^2 > 0` and `R` is
a correlation matrix. -/
theorem varCorrToCov_diag {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {R : Matrix ι ι ℝ}
    (hR : IsCorrelationMatrix R) : (varCorrToCov σSq R).diag = σSq :=
  congrArg Prod.fst (covToVarCorr_varCorrToCov hσ hR)

/-- `cov2cor` recovers `R` from `varCorrToCov \sigma^2 R` when `\sigma^2 > 0` and `R` is a
correlation matrix. -/
theorem cov2cor_varCorrToCov {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {R : Matrix ι ι ℝ}
    (hR : IsCorrelationMatrix R) : cov2cor (varCorrToCov σSq R) = R :=
  congrArg Prod.snd (covToVarCorr_varCorrToCov hσ hR)

/-- Under diagonal scaling `Y_i = a_i + b_i X_i` (`b_i \ne 0`), off-diagonal covariances transform
as `b_i b_j \Sigma_{ij}`, which is invariant for all nonzero `b_i, b_j` iff `\Sigma_{ij} = 0`. -/
theorem scaleMatrix_offDiag_invariant_iff (sigmaMat : Matrix ι ι ℝ) (i j : ι) :
    (∀ b : ι → ℝ, (∀ k, b k ≠ 0) → scaleMatrix b sigmaMat i j = sigmaMat i j) ↔
      sigmaMat i j = 0 := by
  constructor
  · intro h
    have h2 := h (fun _ ↦ 2) (fun _ ↦ by norm_num)
    simp only [scaleMatrix_apply] at h2
    linarith
  · intro h0 b _
    simp [scaleMatrix_apply, h0]

/-- `cov2cor` is invariant under strictly positive diagonal rescaling `b_i > 0`. -/
theorem cov2cor_scaleMatrix_pos (sigmaMat : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    cov2cor (scaleMatrix b sigmaMat) = cov2cor sigmaMat := by
  ext i j
  simp only [cov2cor_apply, scaleMatrix_apply]
  have hsq : Real.sqrt (b i * sigmaMat i i * b i * (b j * sigmaMat j j * b j)) =
      b i * b j * Real.sqrt (sigmaMat i i * sigmaMat j j) := by
    have heq : b i * sigmaMat i i * b i * (b j * sigmaMat j j * b j) =
        (b i * b j) ^ 2 * (sigmaMat i i * sigmaMat j j) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos (hb i) (hb j)).le]
  rw [hsq]
  have hbi : b i ≠ 0 := (hb i).ne'
  have hbj : b j ≠ 0 := (hb j).ne'
  field_simp [hbi, hbj]

/-- General signed scaling formula for `cov2cor` under arbitrary nonzero diagonal scaling
`b_i \ne 0`. -/
theorem cov2cor_scaleMatrix_ne_zero (sigmaMat : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, b i ≠ 0)
    (i j : ι) :
    cov2cor (scaleMatrix b sigmaMat) i j = (b i * b j / |b i * b j|) * cov2cor sigmaMat i j := by
  simp only [cov2cor_apply, scaleMatrix_apply]
  have hsq : Real.sqrt (b i * sigmaMat i i * b i * (b j * sigmaMat j j * b j)) =
      |b i * b j| * Real.sqrt (sigmaMat i i * sigmaMat j j) := by
    have heq : b i * sigmaMat i i * b i * (b j * sigmaMat j j * b j) =
        (b i * b j) ^ 2 * (sigmaMat i i * sigmaMat j j) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsq]
  have habs : |b i * b j| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero (hb i) (hb j))
  field_simp [habs]

/-- `cov2cor` is invariant under any uniform-sign diagonal rescaling (`0 < b_i * b_j` for all
`i, j`, covering both `b_i > 0` and `b_i < 0`). -/
theorem cov2cor_scaleMatrix_of_mul_pos (sigmaMat : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : ∀ i j, 0 < b i * b j) :
    cov2cor (scaleMatrix b sigmaMat) = cov2cor sigmaMat := by
  ext i j
  have hb_ne : ∀ k, b k ≠ 0 := fun k hk ↦ by simpa [hk] using hb k k
  rw [cov2cor_scaleMatrix_ne_zero sigmaMat hb_ne i j, abs_of_pos (hb i j),
    div_self (hb i j).ne', one_mul]

/-- Exact characterization of diagonal scaling invariance for `cov2cor`: for a matrix with
strictly positive diagonal and nonzero scales `b_i ≠ 0`, `cov2cor (scaleMatrix b M) = cov2cor M`
holds iff `b_i * b_j > 0` whenever `M_{ij} ≠ 0`. -/
theorem cov2cor_scaleMatrix_eq_iff {sigmaMat : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < sigmaMat i i)
    {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) :
    cov2cor (scaleMatrix b sigmaMat) = cov2cor sigmaMat ↔
      ∀ i j, sigmaMat i j ≠ 0 → 0 < b i * b j := by
  constructor
  · intro h i j hij
    have hij_eq := congrFun (congrFun h i) j
    rw [cov2cor_scaleMatrix_ne_zero sigmaMat hb i j] at hij_eq
    have hsqrt_ne : Real.sqrt (sigmaMat i i * sigmaMat j j) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hdiag i) (hdiag j))).ne'
    have hcor_ne : cov2cor sigmaMat i j ≠ 0 := by
      rw [cov2cor_apply]
      exact div_ne_zero hij hsqrt_ne
    have hfac : b i * b j / |b i * b j| = 1 := by
      calc
        b i * b j / |b i * b j| =
            (b i * b j / |b i * b j| * cov2cor sigmaMat i j) / cov2cor sigmaMat i j := by
          rw [mul_div_cancel_right₀ _ hcor_ne]
        _ = cov2cor sigmaMat i j / cov2cor sigmaMat i j := by rw [hij_eq]
        _ = 1 := div_self hcor_ne
    have habs_pos : 0 < |b i * b j| := abs_pos.mpr (mul_ne_zero (hb i) (hb j))
    have hmul_eq : b i * b j = |b i * b j| := by
      rw [div_eq_one_iff_eq habs_pos.ne'] at hfac
      exact hfac
    rw [← hmul_eq] at habs_pos
    exact habs_pos
  · intro h
    ext i j
    rw [cov2cor_scaleMatrix_ne_zero sigmaMat hb i j]
    by_cases hij : sigmaMat i j = 0
    · simp [cov2cor_apply, hij]
    · have hpos := h i j hij
      rw [abs_of_pos hpos, div_self hpos.ne', one_mul]

end CovAndCorrProps

end CovAndCorr

section PrecAndPartCorr

variable {ι : Type*}

/-- Negative partial correlation matrix `\Delta := cov2cor(\Theta)` associated to a precision
matrix `\Theta`. -/
def negPartialCorr (Θ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cov2cor Θ

/-- Unapplied definition of `negPartialCorr`. -/
theorem negPartialCorr_def (Θ : Matrix ι ι ℝ) :
    negPartialCorr Θ = cov2cor Θ :=
  (rfl)

/-- Entrywise formula for `negPartialCorr`. -/
@[simp, grind =]
theorem negPartialCorr_apply (Θ : Matrix ι ι ℝ) (i j : ι) :
    negPartialCorr Θ i j = Θ i j / Real.sqrt (Θ i i * Θ j j) :=
  (rfl)

/-- Parameterisation of a precision matrix `\Theta` by its diagonal `\theta = \Theta.diag` and
negative partial correlation matrix `\Delta = cov2cor \Theta`. -/
def precToDiagPartCorr (Θ : Matrix ι ι ℝ) : (ι → ℝ) × Matrix ι ι ℝ :=
  (Θ.diag, negPartialCorr Θ)

/-- Unfolding lemma for `precToDiagPartCorr`. -/
theorem precToDiagPartCorr_def (Θ : Matrix ι ι ℝ) :
    precToDiagPartCorr Θ = (Θ.diag, negPartialCorr Θ) :=
  (rfl)

/-- Diagonal precision projection of `precToDiagPartCorr`. -/
@[simp]
theorem precToDiagPartCorr_fst (Θ : Matrix ι ι ℝ) : (precToDiagPartCorr Θ).1 = Θ.diag :=
  (rfl)

/-- Negative partial correlation projection of `precToDiagPartCorr`. -/
@[simp]
theorem precToDiagPartCorr_snd (Θ : Matrix ι ι ℝ) :
    (precToDiagPartCorr Θ).2 = negPartialCorr Θ :=
  (rfl)

/-- Reconstruct a precision matrix `\Theta = \theta^{1/2} \Delta \theta^{1/2}` from its diagonal
`\theta` and negative partial correlation matrix `\Delta`. -/
def diagPartCorrToPrec [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  varCorrToCov θ Δ

/-- Unapplied definition of `diagPartCorrToPrec`. -/
theorem diagPartCorrToPrec_def [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    diagPartCorrToPrec θ Δ = varCorrToCov θ Δ :=
  (rfl)

/-- Entrywise formula for `diagPartCorrToPrec`. -/
@[simp, grind =]
theorem diagPartCorrToPrec_apply [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (Δ : Matrix ι ι ℝ)
    (i j : ι) : diagPartCorrToPrec θ Δ i j = Real.sqrt (θ i) * Δ i j * Real.sqrt (θ j) :=
  varCorrToCov_apply θ Δ i j

/-- The negative partial correlation matrix `\Delta = cov2cor(\Theta)` is a correlation matrix
whenever `\Theta` is positive definite. -/
theorem PosDef.isCorrelationMatrix_negPartialCorr {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) :
    IsCorrelationMatrix (negPartialCorr Θ) :=
  PosDef.isCorrelationMatrix_cov2cor hΘ

section PrecAndPartCorrProps

variable [Fintype ι] [DecidableEq ι]

private lemma diagonal_inv_eq {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := by
  have hu : IsUnit (diagonal d) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hdet : IsUnit (diagonal d).det := by
    rcases hu with ⟨u, hu_eq⟩
    exact ⟨u.map Matrix.detMonoidHom, by simp [hu_eq]⟩
  apply hu.mul_right_inj.mp
  rw [Matrix.mul_nonsing_inv _ hdet, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma isUnit_det_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M.det :=
  hM.det_pos.ne'.isUnit

/-- `diagPartCorrToPrec \theta \Delta` is positive definite when `\theta > 0` and `\Delta` is
positive definite. -/
theorem diagPartCorrToPrec_posDef {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {Δ : Matrix ι ι ℝ}
    (hΔ : Δ.PosDef) : (diagPartCorrToPrec θ Δ).PosDef :=
  varCorrToCov_posDef hθ hΔ

/-- Under `Y = a + b X` (`b_i \ne 0`), the precision matrix transforms as
`\Theta(Y) = b^{-1} \Theta b^{-1}`. -/
theorem scaleMatrix_inv (sigmaMat : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) :
    (scaleMatrix b sigmaMat)⁻¹ = scaleMatrix (fun i ↦ (b i)⁻¹) sigmaMat⁻¹ := by
  have hinv : (diagonal b)⁻¹ = diagonal (fun i ↦ (b i)⁻¹) := diagonal_inv_eq hb
  rw [scaleMatrix_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv, scaleMatrix_def,
    Matrix.mul_assoc]

/-- Scale invariance of `\Delta` under strictly positive diagonal rescaling `b_i > 0`. -/
theorem negPartialCorr_scaleMatrix_pos (Θ : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    negPartialCorr (scaleMatrix (fun i ↦ (b i)⁻¹) Θ) = negPartialCorr Θ :=
  cov2cor_scaleMatrix_pos Θ fun i ↦ inv_pos.mpr (hb i)

/-- General signed scaling formula for `\Delta` under arbitrary nonzero diagonal scaling
`b_i \ne 0`. -/
theorem negPartialCorr_scaleMatrix_ne_zero (Θ : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, b i ≠ 0)
    (i j : ι) :
    negPartialCorr (scaleMatrix (fun k ↦ (b k)⁻¹) Θ) i j =
      (b i * b j / |b i * b j|) * negPartialCorr Θ i j := by
  have hb_inv : ∀ k, (b k)⁻¹ ≠ 0 := fun k ↦ inv_ne_zero (hb k)
  rw [negPartialCorr_def, cov2cor_scaleMatrix_ne_zero Θ hb_inv i j, ← negPartialCorr_def]
  have hfac : (b i)⁻¹ * (b j)⁻¹ / |(b i)⁻¹ * (b j)⁻¹| = b i * b j / |b i * b j| := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hb i) (hb j)) with hneg | hpos
    · have hinv : (b i)⁻¹ * (b j)⁻¹ < 0 := by rw [← mul_inv]; exact inv_lt_zero.mpr hneg
      rw [abs_of_neg hinv, abs_of_neg hneg, div_neg, div_self hinv.ne, div_neg,
        div_self hneg.ne]
    · have hinv : 0 < (b i)⁻¹ * (b j)⁻¹ := by rw [← mul_inv]; exact inv_pos.mpr hpos
      rw [abs_of_pos hinv, abs_of_pos hpos, div_self hinv.ne', div_self hpos.ne']
  rw [hfac]

/-- Scale invariance of `\Delta` under any uniform-sign diagonal rescaling (`0 < b_i * b_j` for
all `i, j`, covering both `b_i > 0` and `b_i < 0`). -/
theorem negPartialCorr_scaleMatrix_of_mul_pos (Θ : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : ∀ i j, 0 < b i * b j) :
    negPartialCorr (scaleMatrix (fun k ↦ (b k)⁻¹) Θ) = negPartialCorr Θ :=
  cov2cor_scaleMatrix_of_mul_pos Θ fun i j ↦ by
    rw [← mul_inv]
    exact inv_pos.mpr (hb i j)

/-- Exact characterization of diagonal scaling invariance for `\Delta`: for `\Theta` with
strictly positive diagonal and nonzero scales `b_i ≠ 0`,
`negPartialCorr (scaleMatrix (fun k ↦ (b k)⁻¹) \Theta) = negPartialCorr \Theta` holds iff
`b_i * b_j > 0` whenever `\Theta_{ij} ≠ 0`. -/
theorem negPartialCorr_scaleMatrix_eq_iff {Θ : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < Θ i i)
    {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) :
    negPartialCorr (scaleMatrix (fun k ↦ (b k)⁻¹) Θ) = negPartialCorr Θ ↔
      ∀ i j, Θ i j ≠ 0 → 0 < b i * b j := by
  rw [negPartialCorr_def, negPartialCorr_def,
    cov2cor_scaleMatrix_eq_iff hdiag (fun k ↦ inv_ne_zero (hb k))]
  refine forall₃_congr fun i j _ ↦ ?_
  rw [← mul_inv, inv_pos]

/-- `diagPartCorrToPrec` and `precToDiagPartCorr` are mutual inverses on positive-definite
precision matrices. -/
theorem diagPartCorrToPrec_precToDiagPartCorr {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) :
    diagPartCorrToPrec Θ.diag (negPartialCorr Θ) = Θ :=
  varCorrToCov_covToVarCorr hΘ

/-- `precToDiagPartCorr` is a left inverse to `diagPartCorrToPrec`. -/
theorem precToDiagPartCorr_diagPartCorrToPrec {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    precToDiagPartCorr (diagPartCorrToPrec θ Δ) = (θ, Δ) :=
  covToVarCorr_varCorrToCov hθ hΔ

/-- **Duality between correlation and negative partial correlation matrices**: for `\Sigma \succ 0`,
`R = cov2cor \Sigma`, and `\Delta = cov2cor(\Sigma^{-1})`, we have `R = cov2cor(\Delta^{-1})`. -/
theorem cov2cor_inv_negPartialCorr_eq_corr {sigmaMat : Matrix ι ι ℝ} (hS : sigmaMat.PosDef) :
    cov2cor (negPartialCorr sigmaMat⁻¹)⁻¹ = cov2cor sigmaMat := by
  have hΘ : sigmaMat⁻¹.PosDef := hS.inv
  have h1 : sigmaMat⁻¹ = diagonal (fun i ↦ Real.sqrt (sigmaMat⁻¹ i i)) *
      negPartialCorr sigmaMat⁻¹ * diagonal (fun i ↦ Real.sqrt (sigmaMat⁻¹ i i)) :=
    (varCorrToCov_covToVarCorr hΘ).symm
  have hinv_diag : (diagonal fun i ↦ Real.sqrt (sigmaMat⁻¹ i i))⁻¹ =
      diagonal fun i ↦ (Real.sqrt (sigmaMat⁻¹ i i))⁻¹ :=
    diagonal_inv_eq fun i ↦ (Real.sqrt_pos.mpr hΘ.diag_pos).ne'
  have hS_eq : sigmaMat =
      scaleMatrix (fun i ↦ (Real.sqrt (sigmaMat⁻¹ i i))⁻¹) (negPartialCorr sigmaMat⁻¹)⁻¹ := by
    calc
      sigmaMat = (sigmaMat⁻¹)⁻¹ :=
          (Matrix.nonsing_inv_nonsing_inv sigmaMat (isUnit_det_of_posDef hS)).symm
      _ = (diagonal (fun i ↦ Real.sqrt (sigmaMat⁻¹ i i)) * negPartialCorr sigmaMat⁻¹ *
            diagonal (fun i ↦ Real.sqrt (sigmaMat⁻¹ i i)))⁻¹ := by rw [← h1]
      _ = diagonal (fun i ↦ (Real.sqrt (sigmaMat⁻¹ i i))⁻¹) * (negPartialCorr sigmaMat⁻¹)⁻¹ *
            diagonal (fun i ↦ (Real.sqrt (sigmaMat⁻¹ i i))⁻¹) := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_diag, Matrix.mul_assoc]
      _ = scaleMatrix (fun i ↦ (Real.sqrt (sigmaMat⁻¹ i i))⁻¹) (negPartialCorr sigmaMat⁻¹)⁻¹ :=
          rfl
  conv_rhs => rw [hS_eq]
  exact (cov2cor_scaleMatrix_pos (negPartialCorr sigmaMat⁻¹)⁻¹
    fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr hΘ.diag_pos)).symm

/-- Converse duality `\Delta = cov2cor(R^{-1})` for `\Sigma \succ 0`. -/
theorem cov2cor_inv_corr_eq_negPartialCorr {sigmaMat : Matrix ι ι ℝ} (hS : sigmaMat.PosDef) :
    cov2cor (cov2cor sigmaMat)⁻¹ = negPartialCorr sigmaMat⁻¹ := by
  have hinv : sigmaMat⁻¹⁻¹ = sigmaMat :=
    Matrix.nonsing_inv_nonsing_inv sigmaMat (isUnit_det_of_posDef hS)
  simpa [negPartialCorr_def, hinv] using cov2cor_inv_negPartialCorr_eq_corr hS.inv

/-- `cov2cor (·⁻¹)` is an involution on correlation matrices. -/
theorem IsCorrelationMatrix.cov2cor_inv_cov2cor_inv {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) :
    cov2cor (cov2cor Δ⁻¹)⁻¹ = Δ := by
  have hinv : Δ⁻¹⁻¹ = Δ := Matrix.nonsing_inv_nonsing_inv Δ (isUnit_det_of_posDef hΔ.posDef)
  have h := cov2cor_inv_corr_eq_negPartialCorr hΔ.posDef.inv
  rw [hinv, negPartialCorr_def, hΔ.cov2cor_eq_self] at h
  exact h

end PrecAndPartCorrProps

/-- Interoperability bridge with `TauCeti.partialCorrelationGram`: any partial-correlation
parameter vector `z` with `|z_{ij}| < 1` induces a valid correlation / negative partial
correlation matrix. -/
theorem isCorrelationMatrix_partialCorrelationGram {p : ℕ}
    {z : TauCeti.strictLowerTriangle p → ℝ} (hz : ∀ ij, |z ij| < 1) :
    IsCorrelationMatrix (TauCeti.partialCorrelationGram z) :=
  ⟨TauCeti.posDef_partialCorrelationGram hz,
    fun i ↦ TauCeti.partialCorrelationGram_apply_self (fun ij ↦ (hz ij).le) i⟩

end PrecAndPartCorr

end Papers.arxiv_2609_00288
