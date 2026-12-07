module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Active Standardized Coordinates and Sample Covariance Screening

This module formalizes column centering, active-column variance screening, active standardization,
scale factorization, rank characterizations, and unscreened Gram singularity from Section 3 of
`main.tex` (`arXiv:2605.09545`).

## Main declarations

* `Papers.arxiv_2605_09545.colMean`, `Papers.arxiv_2605_09545.colMean_def`,
  `Papers.arxiv_2605_09545.colMean_apply`, `Papers.arxiv_2605_09545.colMean_const`
* `Papers.arxiv_2605_09545.colCentered`, `Papers.arxiv_2605_09545.colCentered_def`,
  `Papers.arxiv_2605_09545.colCentered_apply`,
  `Papers.arxiv_2605_09545.colSum_colCentered_eq_zero`
* `Papers.arxiv_2605_09545.colVariance`, `Papers.arxiv_2605_09545.colVariance_def`,
  `Papers.arxiv_2605_09545.colVariance_apply`, `Papers.arxiv_2605_09545.colVariance_nonneg`,
  `Papers.arxiv_2605_09545.colVariance_eq_zero_iff_eq_colMean`,
  `Papers.arxiv_2605_09545.colVariance_eq_zero_iff_const`
* `Papers.arxiv_2605_09545.centeredSampleCov`,
  `Papers.arxiv_2605_09545.centeredSampleCov_def`,
  `Papers.arxiv_2605_09545.centeredSampleCov_apply`,
  `Papers.arxiv_2605_09545.centeredSampleCov_isSymm`,
  `Papers.arxiv_2605_09545.centeredSampleCov_posSemidef`
* `Papers.arxiv_2605_09545.activeCols`, `Papers.arxiv_2605_09545.activeCols_def`,
  `Papers.arxiv_2605_09545.mem_activeCols_iff`,
  `Papers.arxiv_2605_09545.activeCols_antitone`,
  `Papers.arxiv_2605_09545.activeDim`, `Papers.arxiv_2605_09545.activeDim_def`,
  `Papers.arxiv_2605_09545.activeDim_le_card`
* `Papers.arxiv_2605_09545.activeStdMatrix`, `Papers.arxiv_2605_09545.activeStdMatrix_def`,
  `Papers.arxiv_2605_09545.activeStdMatrix_apply`,
  `Papers.arxiv_2605_09545.colSum_activeStdMatrix_eq_zero`
* `Papers.arxiv_2605_09545.activeRank`, `Papers.arxiv_2605_09545.activeRank_def`,
  `Papers.arxiv_2605_09545.activeRank_le_activeDim`,
  `Papers.arxiv_2605_09545.activeRank_le_rows`
* `Papers.arxiv_2605_09545.activeSampleCov`, `Papers.arxiv_2605_09545.activeSampleCov_def`,
  `Papers.arxiv_2605_09545.activeSampleCov_apply`,
  `Papers.arxiv_2605_09545.activeSampleCov_isSymm`,
  `Papers.arxiv_2605_09545.activeSampleCov_posSemidef`,
  `Papers.arxiv_2605_09545.activeSampleCov_diag_eq_one`,
  `Papers.arxiv_2605_09545.activeSampleCov_posDef_iff_injective`,
  `Papers.arxiv_2605_09545.activeRank_eq_activeDim_iff_injective`,
  `Papers.arxiv_2605_09545.activeSampleCov_posDef_iff_activeRank_eq`
* `Papers.arxiv_2605_09545.activeScaleMatrix`,
  `Papers.arxiv_2605_09545.activeScaleMatrix_def`,
  `Papers.arxiv_2605_09545.activeScaleMatrix_apply`,
  `Papers.arxiv_2605_09545.activeScaleMatrix_apply_self`,
  `Papers.arxiv_2605_09545.activeScaleMatrix_apply_of_ne`,
  `Papers.arxiv_2605_09545.eq_one_mul_colMean_add_activeStdMatrix_mul_scale`,
  `Papers.arxiv_2605_09545.lambdaMin_centeredSampleCov_eq_zero_of_const_col`,
  `Papers.arxiv_2605_09545.lambdaMin_centeredSampleCov_eq_zero_of_colVariance_eq_zero`
* `Papers.arxiv_2605_09545.witnessMatrix`, `Papers.arxiv_2605_09545.witness_fin_four_by_three`

## Source correspondence

* `main.tex`, Section 3.1 ("Active standardized coordinates",
  lines 145–158):
  - Equations (6)–(7) and zero-variance discussion: `colMean`, `colCentered`, `colVariance`,
    `activeCols`, `activeDim`, `activeStdMatrix`, `activeScaleMatrix`, `activeRank`,
    `activeSampleCov`, `centeredSampleCov`, `eq_one_mul_colMean_add_activeStdMatrix_mul_scale`,
    `lambdaMin_centeredSampleCov_eq_zero_of_const_col`, `activeSampleCov_posDef_iff_injective`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset
open scoped Matrix MatrixOrder

/-! ### 1. Column Centering, Variance, and Sample Covariance -/

section Centering

variable {N : ℕ} {κ : Type*}

/-- Empirical column mean `(N : ℝ)⁻¹ * ∑ k, M k j` of column `j` of `M : Matrix (Fin N) κ ℝ`. -/
def colMean (M : Matrix (Fin N) κ ℝ) (j : κ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k, M k j

/-- Definitional unfolding of `colMean`. -/
lemma colMean_def (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colMean M j = (N : ℝ)⁻¹ * ∑ k, M k j := by rfl

@[simp, grind =]
lemma colMean_apply (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colMean M j = (N : ℝ)⁻¹ * ∑ k, M k j := by rfl

/-- For `0 < N`, the column mean of a constant column with value `c` equals `c`. -/
lemma colMean_const (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) {j : κ} {c : ℝ}
    (hc : ∀ k : Fin N, M k j = c) : colMean M j = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [colMean_apply, hc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- Column-centered matrix `M k j - colMean M j`. -/
def colCentered (M : Matrix (Fin N) κ ℝ) : Matrix (Fin N) κ ℝ :=
  Matrix.of fun k j ↦ M k j - colMean M j

/-- Definitional unfolding of `colCentered`. -/
lemma colCentered_def (M : Matrix (Fin N) κ ℝ) :
    colCentered M = Matrix.of fun k j ↦ M k j - colMean M j := by rfl

@[simp, grind =]
lemma colCentered_apply (M : Matrix (Fin N) κ ℝ) (k : Fin N) (j : κ) :
    colCentered M k j = M k j - colMean M j := by rfl

/-- For `0 < N`, every column of `colCentered M` sums to zero. -/
lemma colSum_colCentered_eq_zero (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (j : κ) :
    ∑ k : Fin N, colCentered M k j = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [colCentered_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, colMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, sub_self]

/-- Empirical column variance `(N : ℝ)⁻¹ * ∑ k, (colCentered M k j) ^ 2`. -/
def colVariance (M : Matrix (Fin N) κ ℝ) (j : κ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k, (colCentered M k j) ^ 2

/-- Definitional unfolding of `colVariance`. -/
lemma colVariance_def (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colVariance M j = (N : ℝ)⁻¹ * ∑ k, (colCentered M k j) ^ 2 := by rfl

@[simp, grind =]
lemma colVariance_apply (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colVariance M j = (N : ℝ)⁻¹ * ∑ k, (colCentered M k j) ^ 2 := by rfl

/-- Every column variance is nonnegative. -/
theorem colVariance_nonneg (M : Matrix (Fin N) κ ℝ) (j : κ) : 0 ≤ colVariance M j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < N`, `colVariance M j = 0` holds if and only if every row entry in column `j` equals
`colMean M j`. -/
theorem colVariance_eq_zero_iff_eq_colMean (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colVariance M j = 0 ↔ ∀ k : Fin N, M k j = colMean M j := by
  have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [colVariance_apply, mul_eq_zero, or_iff_right hNinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, colCentered_apply, sq_eq_zero_iff, sub_eq_zero]

/-- For `0 < N`, `colVariance M j = 0` holds if and only if column `j` is constant across all
sample rows. -/
theorem colVariance_eq_zero_iff_const (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (j : κ) :
    colVariance M j = 0 ↔ ∀ k₁ k₂ : Fin N, M k₁ j = M k₂ j := by
  rw [colVariance_eq_zero_iff_eq_colMean hN M j]
  constructor
  · intro h k₁ k₂
    exact (h k₁).trans (h k₂).symm
  · intro h k
    have hk : ∀ l : Fin N, M l j = M k j := fun l ↦ h l k
    rw [colMean_const hN M hk]

/-- Full centered sample covariance matrix `(N : ℝ)⁻¹ • ((colCentered M)ᵀ * colCentered M)`. -/
def centeredSampleCov (M : Matrix (Fin N) κ ℝ) : Matrix κ κ ℝ :=
  (N : ℝ)⁻¹ • ((colCentered M)ᵀ * colCentered M)

/-- Definitional unfolding of `centeredSampleCov`. -/
lemma centeredSampleCov_def (M : Matrix (Fin N) κ ℝ) :
    centeredSampleCov M = (N : ℝ)⁻¹ • ((colCentered M)ᵀ * colCentered M) := by rfl

@[simp, grind =]
lemma centeredSampleCov_apply (M : Matrix (Fin N) κ ℝ) (i j : κ) :
    centeredSampleCov M i j = (N : ℝ)⁻¹ * ∑ k : Fin N, colCentered M k i * colCentered M k j := by
  rw [centeredSampleCov_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply]

/-- `centeredSampleCov M` is symmetric. -/
theorem centeredSampleCov_isSymm (M : Matrix (Fin N) κ ℝ) : (centeredSampleCov M).IsSymm := by
  rw [centeredSampleCov_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `centeredSampleCov M` is positive semidefinite. -/
theorem centeredSampleCov_posSemidef (M : Matrix (Fin N) κ ℝ) :
    (centeredSampleCov M).PosSemidef := by
  rw [centeredSampleCov_def]
  have hgram : ((colCentered M)ᵀ * colCentered M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (colCentered M)
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

end Centering

/-! ### 2. Active Columns and Standardized Regression Matrix -/

section ActiveStandardization

variable {N : ℕ} {κ : Type*} [Fintype κ]

/-- Finset of active columns of `M` whose sample variance strictly exceeds threshold `θ`. -/
def activeCols (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : Finset κ :=
  Finset.univ.filter (fun j ↦ θ < colVariance M j)

/-- Definitional unfolding of `activeCols`. -/
lemma activeCols_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeCols M θ = Finset.univ.filter (fun j ↦ θ < colVariance M j) := by rfl

@[simp, grind =]
lemma mem_activeCols_iff (M : Matrix (Fin N) κ ℝ) (θ : ℝ) (j : κ) :
    j ∈ activeCols M θ ↔ θ < colVariance M j := by
  rw [activeCols_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ j)

/-- Increasing the variance threshold shrinks the active column set. -/
lemma activeCols_antitone (M : Matrix (Fin N) κ ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    activeCols M θ₂ ⊆ activeCols M θ₁ := by
  intro j hj
  rw [mem_activeCols_iff] at hj ⊢
  exact lt_of_le_of_lt hθ hj

/-- Number of active columns exceeding variance threshold `θ`. -/
def activeDim (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : ℕ :=
  (activeCols M θ).card

/-- Definitional unfolding of `activeDim`. -/
lemma activeDim_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeDim M θ = (activeCols M θ).card := by rfl

/-- `activeDim M θ` is bounded above by the total column count `Fintype.card κ`. -/
lemma activeDim_le_card (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeDim M θ ≤ Fintype.card κ :=
  Finset.card_le_univ _

/-- Active standardized matrix `M̄` obtained by centering columns in `activeCols M θ` and dividing
by their empirical standard deviation `Real.sqrt (colVariance M j.1)`. -/
def activeStdMatrix (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    Matrix (Fin N) {j : κ // j ∈ activeCols M θ} ℝ :=
  Matrix.of fun k j ↦ colCentered M k j.1 / Real.sqrt (colVariance M j.1)

/-- Definitional unfolding of `activeStdMatrix`. -/
lemma activeStdMatrix_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeStdMatrix M θ =
      Matrix.of fun k (j : {j : κ // j ∈ activeCols M θ}) ↦
        colCentered M k j.1 / Real.sqrt (colVariance M j.1) := by rfl

@[simp, grind =]
lemma activeStdMatrix_apply (M : Matrix (Fin N) κ ℝ) (θ : ℝ) (k : Fin N)
    (j : {j : κ // j ∈ activeCols M θ}) :
    activeStdMatrix M θ k j = colCentered M k j.1 / Real.sqrt (colVariance M j.1) := by rfl

/-- For `0 < N` and `0 ≤ θ`, every column of `activeStdMatrix M θ` sums to zero. -/
theorem colSum_activeStdMatrix_eq_zero (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (j : {j : κ // j ∈ activeCols M θ}) :
    ∑ k : Fin N, activeStdMatrix M θ k j = 0 := by
  have hvar : 0 < colVariance M j.1 := hθ.trans_lt ((mem_activeCols_iff M θ j.1).mp j.2)
  have hsqrt : Real.sqrt (colVariance M j.1) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  simp only [activeStdMatrix_apply, ← Finset.sum_div]
  rw [div_eq_iff hsqrt, zero_mul]
  exact colSum_colCentered_eq_zero hN M j.1

/-- Matrix rank of the active standardized design `activeStdMatrix M θ`. -/
def activeRank (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : ℕ :=
  (activeStdMatrix M θ).rank

/-- Definitional unfolding of `activeRank`. -/
lemma activeRank_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeRank M θ = (activeStdMatrix M θ).rank := by rfl

/-- The active rank never exceeds `activeDim M θ`. -/
theorem activeRank_le_activeDim (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeRank M θ ≤ activeDim M θ := by
  rw [activeRank_def, activeDim_def, ← Fintype.card_coe]
  exact Matrix.rank_le_card_width (activeStdMatrix M θ)

/-- The active rank never exceeds the row count `N`. -/
theorem activeRank_le_rows (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeRank M θ ≤ N := by
  rw [activeRank_def]
  exact (Matrix.rank_le_card_height (activeStdMatrix M θ)).trans_eq (Fintype.card_fin N)

/-- Active standardized sample covariance matrix
`(N : ℝ)⁻¹ • ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ)`. -/
def activeSampleCov (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    Matrix {j : κ // j ∈ activeCols M θ} {j : κ // j ∈ activeCols M θ} ℝ :=
  (N : ℝ)⁻¹ • ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ)

/-- Definitional unfolding of `activeSampleCov`. -/
lemma activeSampleCov_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeSampleCov M θ = (N : ℝ)⁻¹ • ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ) := by rfl

@[simp, grind =]
lemma activeSampleCov_apply (M : Matrix (Fin N) κ ℝ) (θ : ℝ)
    (i j : {j : κ // j ∈ activeCols M θ}) :
    activeSampleCov M θ i j =
      (N : ℝ)⁻¹ * ∑ k : Fin N, activeStdMatrix M θ k i * activeStdMatrix M θ k j := by
  rw [activeSampleCov_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply]

/-- `activeSampleCov M θ` is symmetric. -/
theorem activeSampleCov_isSymm (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    (activeSampleCov M θ).IsSymm := by
  rw [activeSampleCov_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `activeSampleCov M θ` is positive semidefinite. -/
theorem activeSampleCov_posSemidef (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    (activeSampleCov M θ).PosSemidef := by
  rw [activeSampleCov_def]
  have hgram : ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (activeStdMatrix M θ)
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- For `0 ≤ θ`, every diagonal entry of `activeSampleCov M θ` equals `1`. -/
theorem activeSampleCov_diag_eq_one (M : Matrix (Fin N) κ ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : {j : κ // j ∈ activeCols M θ}) : activeSampleCov M θ j j = 1 := by
  have hvar : 0 < colVariance M j.1 := hθ.trans_lt ((mem_activeCols_iff M θ j.1).mp j.2)
  rw [activeSampleCov_apply]
  have hsum :
      (∑ k : Fin N, activeStdMatrix M θ k j * activeStdMatrix M θ k j) =
        (∑ k : Fin N, colCentered M k j.1 ^ 2) / colVariance M j.1 := by
    simp_rw [activeStdMatrix_apply, ← sq, div_pow, Real.sq_sqrt hvar.le, ← Finset.sum_div]
  rw [hsum, mul_div_assoc', ← colVariance_apply, div_self hvar.ne']

/-- For `0 < N`, `activeSampleCov M θ` is positive definite if and only if
`(activeStdMatrix M θ).mulVec` is injective (full column rank). -/
theorem activeSampleCov_posDef_iff_injective (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    (activeSampleCov M θ).PosDef ↔ Function.Injective (activeStdMatrix M θ).mulVec := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hscale : (activeSampleCov M θ).PosDef ↔
      ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).PosDef := by
    constructor
    · intro h
      have h' := h.smul hNpos
      rwa [activeSampleCov_def, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul] at h'
    · intro h
      rw [activeSampleCov_def]
      exact h.smul hNinv
  have hgram : ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).PosDef ↔
      Function.Injective ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).mulVec := by
    have hpsd : ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (activeStdMatrix M θ)
    exact hpsd.posDef_iff_mulVec_injective
  have hker : Function.Injective ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).mulVec ↔
      Function.Injective (activeStdMatrix M θ).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm,
      LinearMap.ker_eq_bot.symm, Matrix.ker_mulVecLin_transpose_mul_self]
  exact hscale.trans (hgram.trans hker)

/-- `(activeStdMatrix M θ).mulVec` is injective if and only if `activeRank M θ = activeDim M θ`. -/
theorem activeRank_eq_activeDim_iff_injective (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeRank M θ = activeDim M θ ↔ Function.Injective (activeStdMatrix M θ).mulVec := by
  have hfin : activeRank M θ +
      Module.finrank ℝ (LinearMap.ker (activeStdMatrix M θ).mulVecLin) = activeDim M θ := by
    rw [activeRank_def, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, activeDim_def]
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero (R := ℝ)]
  omega

/-- For `0 < N`, `activeSampleCov M θ` is positive definite if and only if
`activeRank M θ = activeDim M θ`. -/
theorem activeSampleCov_posDef_iff_activeRank_eq (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    (activeSampleCov M θ).PosDef ↔ activeRank M θ = activeDim M θ :=
  (activeSampleCov_posDef_iff_injective hN M θ).trans
    (activeRank_eq_activeDim_iff_injective M θ).symm

end ActiveStandardization

/-! ### 3. Active Scale Factorization and Minimum Eigenvalue -/

section ScaleFactorizationAndSpectrum

variable {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Diagonal-embedding scale matrix `D` of size `activeDim M θ × κ` mapping active index `i` to
column `i.1` with entry `Real.sqrt (colVariance M j)`. -/
def activeScaleMatrix (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    Matrix {j : κ // j ∈ activeCols M θ} κ ℝ :=
  Matrix.of fun i j ↦ if i.1 = j then Real.sqrt (colVariance M j) else 0

/-- Definitional unfolding of `activeScaleMatrix`. -/
lemma activeScaleMatrix_def (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    activeScaleMatrix M θ =
      Matrix.of fun (i : {j : κ // j ∈ activeCols M θ}) (j : κ) ↦
        if i.1 = j then Real.sqrt (colVariance M j) else 0 := by rfl

@[simp, grind =]
lemma activeScaleMatrix_apply (M : Matrix (Fin N) κ ℝ) (θ : ℝ)
    (i : {j : κ // j ∈ activeCols M θ}) (j : κ) :
    activeScaleMatrix M θ i j = if i.1 = j then Real.sqrt (colVariance M j) else 0 := by rfl

/-- Evaluation of `activeScaleMatrix` at matching column index `i.1`. -/
lemma activeScaleMatrix_apply_self (M : Matrix (Fin N) κ ℝ) (θ : ℝ)
    (i : {j : κ // j ∈ activeCols M θ}) :
    activeScaleMatrix M θ i i.1 = Real.sqrt (colVariance M i.1) := by
  simp [activeScaleMatrix_apply]

/-- Evaluation of `activeScaleMatrix` away from `i.1`. -/
lemma activeScaleMatrix_apply_of_ne (M : Matrix (Fin N) κ ℝ) (θ : ℝ)
    {i : {j : κ // j ∈ activeCols M θ}} {j : κ} (hij : i.1 ≠ j) :
    activeScaleMatrix M θ i j = 0 := by
  simp [activeScaleMatrix_apply, hij]

/-- Exact column-mean plus active-standardized factorization
`M = 1 * μᵀ + M̄ * D` at threshold `0`. -/
theorem eq_one_mul_colMean_add_activeStdMatrix_mul_scale (M : Matrix (Fin N) κ ℝ) :
    M = Matrix.of (fun _ j ↦ colMean M j) + activeStdMatrix M 0 * activeScaleMatrix M 0 := by
  ext k j
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact k.elim0
  · simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, activeStdMatrix_apply,
      activeScaleMatrix_apply]
    by_cases hj : j ∈ activeCols M 0
    · have hvar : 0 < colVariance M j := (mem_activeCols_iff M 0 j).mp hj
      have hsqrt : Real.sqrt (colVariance M j) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
      have hsum :
          (∑ i : {j : κ // j ∈ activeCols M 0},
            (colCentered M k i.1 / Real.sqrt (colVariance M i.1)) *
              (if i.1 = j then Real.sqrt (colVariance M j) else 0)) =
            colCentered M k j := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp only [↓reduceIte]
          exact div_mul_cancel₀ _ hsqrt
        · intro i _ hi
          have hne : i.1 ≠ j := fun heq ↦ hi (Subtype.ext heq)
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsum, colCentered_apply]
      ring
    · have hle : colVariance M j ≤ 0 := by
        rw [← not_lt, ← mem_activeCols_iff]
        exact hj
      have hzero : colVariance M j = 0 := le_antisymm hle (colVariance_nonneg M j)
      have heq : M k j = colMean M j := (colVariance_eq_zero_iff_eq_colMean hN M j).mp hzero k
      have hsum :
          (∑ i : {j : κ // j ∈ activeCols M 0},
            (colCentered M k i.1 / Real.sqrt (colVariance M i.1)) *
              (if i.1 = j then Real.sqrt (colVariance M j) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : i.1 ≠ j := fun heq_ij ↦ hj (heq_ij ▸ i.2)
        simp [hne]
      rw [hsum, add_zero, heq]

/-- For `0 < N`, if `M` has a constant column `j₀`, then the smallest eigenvalue of the full
centered sample covariance matrix `centeredSampleCov M` equals `0`. -/
theorem lambdaMin_centeredSampleCov_eq_zero_of_const_col (hN : 0 < N) (M : Matrix (Fin N) κ ℝ)
    {j₀ : κ} (hj₀ : ∀ k₁ k₂ : Fin N, M k₁ j₀ = M k₂ j₀) :
    (centeredSampleCov M).lambdaMin = 0 := by
  have hpsd : (centeredSampleCov M).PosSemidef := centeredSampleCov_posSemidef M
  refine le_antisymm ?_ hpsd.lambdaMin_nonneg
  have : Nonempty κ := ⟨j₀⟩
  have hle : (centeredSampleCov M).lambdaMin • (1 : Matrix κ κ ℝ) ≤ centeredSampleCov M :=
    (hpsd.isHermitian.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  let v : κ → ℝ := Pi.single j₀ 1
  have hcol0 : ∀ k : Fin N, colCentered M k j₀ = 0 := by
    intro k
    have hk : ∀ l : Fin N, M l j₀ = M k j₀ := fun l ↦ hj₀ l k
    rw [colCentered_apply, colMean_const hN M hk, sub_self]
  have hmul : centeredSampleCov M *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, centeredSampleCov_apply, hcol0,
      mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  have hnorm : star v ⬝ᵥ v = 1 := by
    simp [v, dotProduct, Pi.single_apply]
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
  simp only [RCLike.re_to_real, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hmul, zero_sub, dotProduct_neg, dotProduct_smul, hnorm, smul_eq_mul, mul_one,
    neg_nonneg] at hq
  exact hq

/-- For `0 < N`, if any column `j₀` has zero variance, then
`(centeredSampleCov M).lambdaMin = 0`. -/
theorem lambdaMin_centeredSampleCov_eq_zero_of_colVariance_eq_zero (hN : 0 < N)
    (M : Matrix (Fin N) κ ℝ) {j₀ : κ} (hj₀ : colVariance M j₀ = 0) :
    (centeredSampleCov M).lambdaMin = 0 :=
  lambdaMin_centeredSampleCov_eq_zero_of_const_col hN M
    ((colVariance_eq_zero_iff_const hN M j₀).mp hj₀)

end ScaleFactorizationAndSpectrum

/-! ### 4. Concrete Non-Degenerate `Fin 4 × Fin 3` Witness -/

section Witnesses

/-- Non-degenerate `Fin 4 × Fin 3` matrix with constant first column (`1`) and two orthogonal
active columns (`[0, 2, 0, -2]` and `[2, 0, -2, 0]`). -/
def witnessMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1 | 0, 1 => 0  | 0, 2 => 2
    | 1, 0 => 1 | 1, 1 => 2  | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0  | 2, 2 => -2
    | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 0

/-- Definitional unfolding of `witnessMatrix`. -/
lemma witnessMatrix_def :
    witnessMatrix = Matrix.of fun k j ↦
      match k, j with
      | 0, 0 => 1 | 0, 1 => 0  | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 2  | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0  | 2, 2 => -2
      | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 0 := by rfl

@[simp, grind =]
lemma witnessMatrix_apply (k : Fin 4) (j : Fin 3) :
    witnessMatrix k j =
      (match k, j with
      | 0, 0 => 1 | 0, 1 => 0  | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 2  | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0  | 2, 2 => -2
      | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 0) := by rfl

private lemma witnessMatrix_colMean (j : Fin 3) :
    colMean witnessMatrix j = if j = 0 then 1 else 0 := by
  fin_cases j <;>
    (simp only [colMean_apply, Fin.sum_univ_four, witnessMatrix_apply]; norm_num)

private lemma witnessMatrix_colVariance (j : Fin 3) :
    colVariance witnessMatrix j = if j = 0 then 0 else 2 := by
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, witnessMatrix_colMean, witnessMatrix_apply]
  fin_cases j <;> norm_num

/-- Active columns of `witnessMatrix` at threshold `0` are `{1, 2}`. -/
lemma witnessMatrix_activeCols : activeCols witnessMatrix 0 = {1, 2} := by
  ext j
  rw [mem_activeCols_iff, witnessMatrix_colVariance]
  fin_cases j <;> simp

/-- Active dimension of `witnessMatrix` at threshold `0` is `2`. -/
theorem witnessMatrix_activeDim : activeDim witnessMatrix 0 = 2 := by
  rw [activeDim_def, witnessMatrix_activeCols]
  decide

/-- The active sample covariance of `witnessMatrix` at threshold `0` is the `2 × 2` identity
matrix. -/
theorem witnessMatrix_activeSampleCov_eq_one : activeSampleCov witnessMatrix 0 = 1 := by
  ext i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  fin_cases i <;> fin_cases j
  · exfalso
    rw [mem_activeCols_iff, witnessMatrix_colVariance] at hi
    norm_num at hi
  · exfalso
    rw [mem_activeCols_iff, witnessMatrix_colVariance] at hi
    norm_num at hi
  · exfalso
    rw [mem_activeCols_iff, witnessMatrix_colVariance] at hi
    norm_num at hi
  · exfalso
    rw [mem_activeCols_iff, witnessMatrix_colVariance] at hj
    norm_num at hj
  · rw [Matrix.one_apply_eq]
    exact activeSampleCov_diag_eq_one witnessMatrix (le_refl 0) ⟨_, hi⟩
  · rw [Matrix.one_apply_ne (fun h ↦ by simp at h)]
    simp only [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply,
      witnessMatrix_colMean, Fin.sum_univ_four, witnessMatrix_apply]
    norm_num
  · exfalso
    rw [mem_activeCols_iff, witnessMatrix_colVariance] at hj
    norm_num at hj
  · rw [Matrix.one_apply_ne (fun h ↦ by simp at h)]
    simp only [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply,
      witnessMatrix_colMean, Fin.sum_univ_four, witnessMatrix_apply]
    norm_num
  · rw [Matrix.one_apply_eq]
    exact activeSampleCov_diag_eq_one witnessMatrix (le_refl 0) ⟨_, hi⟩

/-- The active sample covariance of `witnessMatrix` at threshold `0` is positive definite. -/
theorem witnessMatrix_activeSampleCov_posDef : (activeSampleCov witnessMatrix 0).PosDef := by
  rw [witnessMatrix_activeSampleCov_eq_one]
  exact Matrix.PosDef.one

/-- Active rank of `witnessMatrix` at threshold `0` is `2`. -/
theorem witnessMatrix_activeRank : activeRank witnessMatrix 0 = 2 := by
  have hrank : activeRank witnessMatrix 0 = activeDim witnessMatrix 0 :=
    (activeSampleCov_posDef_iff_activeRank_eq (by norm_num) witnessMatrix 0).mp
      witnessMatrix_activeSampleCov_posDef
  exact hrank.trans witnessMatrix_activeDim

/-- Exact column-mean plus active-standardized factorization for `witnessMatrix`. -/
theorem witnessMatrix_factorization :
    witnessMatrix =
      Matrix.of (fun _ j ↦ colMean witnessMatrix j) +
        activeStdMatrix witnessMatrix 0 * activeScaleMatrix witnessMatrix 0 :=
  eq_one_mul_colMean_add_activeStdMatrix_mul_scale witnessMatrix

/-- The smallest eigenvalue of the unscreened centered covariance of `witnessMatrix` is `0`. -/
theorem witnessMatrix_lambdaMin_centeredSampleCov :
    (centeredSampleCov witnessMatrix).lambdaMin = 0 := by
  refine lambdaMin_centeredSampleCov_eq_zero_of_colVariance_eq_zero
    (by norm_num) witnessMatrix (j₀ := 0) ?_
  rw [witnessMatrix_colVariance]
  simp

/-- Combined non-degenerate `Fin 4 × Fin 3` witness verifying active dimension `2`, active rank `2`,
exact factorization, positive definiteness of `activeSampleCov`, and vanishing unscreened
`Matrix.lambdaMin`. -/
theorem witness_fin_four_by_three :
    activeDim witnessMatrix 0 = 2 ∧
      activeRank witnessMatrix 0 = 2 ∧
      witnessMatrix =
        Matrix.of (fun _ j ↦ colMean witnessMatrix j) +
          activeStdMatrix witnessMatrix 0 * activeScaleMatrix witnessMatrix 0 ∧
      (activeSampleCov witnessMatrix 0).PosDef ∧
      (centeredSampleCov witnessMatrix).lambdaMin = 0 :=
  ⟨witnessMatrix_activeDim, witnessMatrix_activeRank, witnessMatrix_factorization,
    witnessMatrix_activeSampleCov_posDef, witnessMatrix_lambdaMin_centeredSampleCov⟩

end Witnesses

end Papers.arxiv_2605_09545
