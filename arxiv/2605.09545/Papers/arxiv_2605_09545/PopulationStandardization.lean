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

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Population Standardization and Empirical Regression Gram Matrix

This module formalizes the population regressor standardization, population second-moment matrix,
empirical sample Gram matrix, empirical population-standardized regression isotropy certificate,
and deterministic Weyl spectral perturbation bound from Section 5.2 (lines 319–347) of
`main.tex` (`arXiv:2605.09545`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_09545.popMean`,
  `Papers.arxiv_2605_09545.popMean_def`,
  `Papers.arxiv_2605_09545.popMean_apply`
* `Papers.arxiv_2605_09545.popStdDev`,
  `Papers.arxiv_2605_09545.popStdDev_def`,
  `Papers.arxiv_2605_09545.popStdDev_apply`,
  `Papers.arxiv_2605_09545.popStdDev_nonneg`
* `Papers.arxiv_2605_09545.popStdRegressor`,
  `Papers.arxiv_2605_09545.popStdRegressor_def`,
  `Papers.arxiv_2605_09545.popStdRegressor_apply`
* `Papers.arxiv_2605_09545.popSecondMoment`,
  `Papers.arxiv_2605_09545.popSecondMoment_def`,
  `Papers.arxiv_2605_09545.popSecondMoment_apply`,
  `Papers.arxiv_2605_09545.popSecondMoment_isSymm`,
  `Papers.arxiv_2605_09545.popSecondMoment_posSemidef`,
  `Papers.arxiv_2605_09545.popMean_popStdRegressor_eq_zero`,
  `Papers.arxiv_2605_09545.popSecondMoment_popStdRegressor_diag_eq_one`
* `Papers.arxiv_2605_09545.empGramSample`,
  `Papers.arxiv_2605_09545.empGramSample_def`,
  `Papers.arxiv_2605_09545.empGramSample_apply`,
  `Papers.arxiv_2605_09545.empGramSample_isSymm`,
  `Papers.arxiv_2605_09545.empGramSample_posSemidef`
* `Papers.arxiv_2605_09545.empRegIsotropyPop`,
  `Papers.arxiv_2605_09545.empRegIsotropyPop_def`,
  `Papers.arxiv_2605_09545.empRegIsotropyPop_nonneg`
* `Papers.arxiv_2605_09545.abs_lambdaMin_sub_le_norm`,
  `Papers.arxiv_2605_09545.empRegIsotropyPop_ge_half_of_norm_sub_le`

## Source correspondence

* `main.tex`, Section 5.2 (lines 319–347):
  - Lines 323–327: `popMean`, `popStdDev`, `popStdRegressor`, `popMean_popStdRegressor_eq_zero`.
  - Lines 331–334: `popSecondMoment`, `popSecondMoment_isSymm`, `popSecondMoment_posSemidef`,
    `popSecondMoment_popStdRegressor_diag_eq_one`.
  - Lines 335–347: `empGramSample`, `empRegIsotropyPop`, `abs_lambdaMin_sub_le_norm`,
    `empRegIsotropyPop_ge_half_of_norm_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### Population Standardization -/

section PopulationStandardization

variable {Ω p : Type*} [MeasurableSpace Ω]

/-- Population coordinate mean $\mu_{\rho, j} = \mathbb{E}_\rho[\xi_j]$ of a regressor
`ξ : Ω → p → ℝ` under measure `ρ`. -/
def popMean (ρ : Measure Ω) (ξ : Ω → p → ℝ) : p → ℝ :=
  fun j ↦ ∫ ω, ξ ω j ∂ρ

/-- Definitional unfolding of `popMean`. -/
lemma popMean_def (ρ : Measure Ω) (ξ : Ω → p → ℝ) :
    popMean ρ ξ = fun j ↦ ∫ ω, ξ ω j ∂ρ := by rfl

@[simp, grind =]
lemma popMean_apply (ρ : Measure Ω) (ξ : Ω → p → ℝ) (j : p) :
    popMean ρ ξ j = ∫ ω, ξ ω j ∂ρ := by rfl

/-- Population coordinate standard deviation $\sqrt{\mathbb{E}_\rho[(\xi_j - \mu_{\rho, j})^2]}$
of `ξ : Ω → p → ℝ` under measure `ρ`. -/
def popStdDev (ρ : Measure Ω) (ξ : Ω → p → ℝ) : p → ℝ :=
  fun j ↦ √(∫ ω, (ξ ω j - popMean ρ ξ j) ^ 2 ∂ρ)

/-- Definitional unfolding of `popStdDev`. -/
lemma popStdDev_def (ρ : Measure Ω) (ξ : Ω → p → ℝ) :
    popStdDev ρ ξ = fun j ↦ √(∫ ω, (ξ ω j - popMean ρ ξ j) ^ 2 ∂ρ) := by rfl

@[simp, grind =]
lemma popStdDev_apply (ρ : Measure Ω) (ξ : Ω → p → ℝ) (j : p) :
    popStdDev ρ ξ j = √(∫ ω, (ξ ω j - popMean ρ ξ j) ^ 2 ∂ρ) := by rfl

/-- The population standard deviation is nonnegative in every coordinate. -/
lemma popStdDev_nonneg (ρ : Measure Ω) (ξ : Ω → p → ℝ) (j : p) :
    0 ≤ popStdDev ρ ξ j := by
  rw [popStdDev_apply]
  exact Real.sqrt_nonneg _

/-- Population-standardized regressor $\bar{\xi}_\rho = D_\rho^{-1}(\xi - \mu_\rho)$ obtained by
centering each coordinate by `popMean` and dividing by `popStdDev`. -/
def popStdRegressor (ρ : Measure Ω) (ξ : Ω → p → ℝ) : Ω → p → ℝ :=
  fun ω j ↦ (ξ ω j - popMean ρ ξ j) / popStdDev ρ ξ j

/-- Definitional unfolding of `popStdRegressor`. -/
lemma popStdRegressor_def (ρ : Measure Ω) (ξ : Ω → p → ℝ) :
    popStdRegressor ρ ξ = fun ω j ↦ (ξ ω j - popMean ρ ξ j) / popStdDev ρ ξ j := by rfl

@[simp, grind =]
lemma popStdRegressor_apply (ρ : Measure Ω) (ξ : Ω → p → ℝ) (ω : Ω) (j : p) :
    popStdRegressor ρ ξ ω j = (ξ ω j - popMean ρ ξ j) / popStdDev ρ ξ j := by rfl

/-- Population second-moment matrix $G_\rho = \mathbb{E}_\rho[X X^\top]$ of `X : Ω → p → ℝ` under
measure `ρ`. -/
def popSecondMoment (ρ : Measure Ω) (X : Ω → p → ℝ) : Matrix p p ℝ :=
  Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂ρ

/-- Definitional unfolding of `popSecondMoment`. -/
lemma popSecondMoment_def (ρ : Measure Ω) (X : Ω → p → ℝ) :
    popSecondMoment ρ X = Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂ρ := by rfl

@[simp, grind =]
lemma popSecondMoment_apply (ρ : Measure Ω) (X : Ω → p → ℝ) (i j : p) :
    popSecondMoment ρ X i j = ∫ ω, X ω i * X ω j ∂ρ := by rfl

/-- Every population second-moment matrix is symmetric. -/
theorem popSecondMoment_isSymm (ρ : Measure Ω) (X : Ω → p → ℝ) :
    (popSecondMoment ρ X).IsSymm := by
  ext i j
  simp only [transpose_apply, popSecondMoment_apply, mul_comm]

/-- If all coordinate products of `X` are integrable under `ρ`, then `popSecondMoment ρ X` is
positive semidefinite. -/
theorem popSecondMoment_posSemidef {ρ : Measure Ω} {X : Ω → p → ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) ρ) :
    (popSecondMoment ρ X).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (popSecondMoment_isSymm ρ X), fun v ↦ ?_⟩
  have hint (i : p) :
      Integrable (fun ω ↦ ∑ j ∈ v.support, star (v i) * (X ω i * X ω j) * v j) ρ :=
    integrable_finsetSum v.support fun j _ ↦ ((hX i j).const_mul _).mul_const _
  have hsum_int :
      (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * popSecondMoment ρ X i j * vj) =
        ∫ ω, ∑ i ∈ v.support, ∑ j ∈ v.support, star (v i) * (X ω i * X ω j) * v j ∂ρ := by
    rw [integral_finsetSum v.support fun i _ ↦ hint i]
    simp only [Finsupp.sum, popSecondMoment_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum v.support fun j _ ↦ ((hX i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
    have hmul :
        (∫ ω, X ω i * (X ω j * v j) ∂ρ) = (∫ ω, X ω i * X ω j ∂ρ) * v j := by
      simp_rw [← mul_assoc, integral_mul_const]
    rw [hmul]
  rw [hsum_int]
  refine integral_nonneg fun ω ↦ ?_
  have hsq :
      (∑ i ∈ v.support, ∑ j ∈ v.support, star (v i) * (X ω i * X ω j) * v j) =
        (∑ i ∈ v.support, v i * X ω i) ^ 2 := by
    simp only [star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

/-- Each coordinate of `popStdRegressor ρ ξ` has mean `0` when integrable under a probability
measure `ρ`. -/
theorem popMean_popStdRegressor_eq_zero {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {ξ : Ω → p → ℝ} {j : p} (hξ : Integrable (fun ω ↦ ξ ω j) ρ) :
    popMean ρ (popStdRegressor ρ ξ) j = 0 := by
  rw [popMean_apply]
  simp_rw [popStdRegressor_apply, div_eq_inv_mul, integral_const_mul]
  rw [integral_sub hξ (integrable_const _), integral_const, probReal_univ, one_smul,
    popMean_apply, sub_self, mul_zero]

/-- Each diagonal entry of `popSecondMoment ρ (popStdRegressor ρ ξ)` equals `1` provided the
corresponding population standard deviation is nonzero. -/
theorem popSecondMoment_popStdRegressor_diag_eq_one {ρ : Measure Ω} {ξ : Ω → p → ℝ} {j : p}
    (hσ : popStdDev ρ ξ j ≠ 0) :
    popSecondMoment ρ (popStdRegressor ρ ξ) j j = 1 := by
  have hσ_sq : popStdDev ρ ξ j ^ 2 = ∫ ω, (ξ ω j - popMean ρ ξ j) ^ 2 ∂ρ := by
    rw [popStdDev_apply]
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [popSecondMoment_apply]
  have hfn :
      (fun ω ↦ popStdRegressor ρ ξ ω j * popStdRegressor ρ ξ ω j) =
        fun ω ↦ (popStdDev ρ ξ j ^ 2)⁻¹ * (ξ ω j - popMean ρ ξ j) ^ 2 := by
    ext ω
    simp only [popStdRegressor_apply]
    ring
  rw [hfn, integral_const_mul, ← hσ_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hσ)

end PopulationStandardization

/-! ### Empirical Gram Matrix and Regression Isotropy -/

section EmpiricalGram

variable {Ω p : Type*}

/-- Empirical second-moment (Gram) matrix $\frac{1}{N} \sum_{k=1}^N X_k(\omega) X_k(\omega)^\top$
of `N` sample regressors. -/
def empGramSample (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) : Matrix p p ℝ :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, vecMulVec (X k ω) (X k ω)

/-- Definitional unfolding of `empGramSample`. -/
lemma empGramSample_def (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) :
    empGramSample X N ω = (N : ℝ)⁻¹ • ∑ k : Fin N, vecMulVec (X k ω) (X k ω) := by rfl

@[simp, grind =]
lemma empGramSample_apply (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) (i j : p) :
    empGramSample X N ω i j = (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω i * X k ω j := by
  rw [empGramSample_def]
  simp [Matrix.sum_apply, vecMulVec_apply]

/-- Every empirical Gram sample matrix is symmetric. -/
theorem empGramSample_isSymm (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) :
    (empGramSample X N ω).IsSymm := by
  ext i j
  simp [empGramSample_apply, mul_comm]

/-- Every empirical Gram sample matrix is positive semidefinite. -/
theorem empGramSample_posSemidef (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) :
    (empGramSample X N ω).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (empGramSample_isSymm X N ω), fun v ↦ ?_⟩
  have hquad :
      (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * empGramSample X N ω i j * vj) =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (∑ i ∈ v.support, v i * X k ω i) ^ 2 := by
    calc (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * empGramSample X N ω i j * vj)
        = ∑ i ∈ v.support, ∑ j ∈ v.support, ∑ k : Fin N,
            (N : ℝ)⁻¹ * ((v i * X k ω i) * (v j * X k ω j)) := by
          simp only [Finsupp.sum, empGramSample_apply, star_trivial, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin N, ∑ i ∈ v.support, ∑ j ∈ v.support,
            (N : ℝ)⁻¹ * ((v i * X k ω i) * (v j * X k ω j)) := by
          simp_rw [Finset.sum_comm (s := v.support) (t := Finset.univ)]
      _ = (N : ℝ)⁻¹ * ∑ k : Fin N, (∑ i ∈ v.support, v i * X k ω i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
  rw [hquad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical population-standardized regression isotropy certificate
$\lambda_{\min}(\widehat{G}_N)$. -/
def empRegIsotropyPop [Fintype p] [DecidableEq p] (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (empGramSample X N ω).lambdaMin

/-- Definitional unfolding of `empRegIsotropyPop`. -/
lemma empRegIsotropyPop_def [Fintype p] [DecidableEq p] (X : ℕ → Ω → p → ℝ) (N : ℕ) (ω : Ω) :
    empRegIsotropyPop X N ω = (empGramSample X N ω).lambdaMin := by rfl

/-- The empirical regression isotropy certificate `empRegIsotropyPop` is always nonnegative. -/
theorem empRegIsotropyPop_nonneg [Fintype p] [DecidableEq p] (X : ℕ → Ω → p → ℝ) (N : ℕ)
    (ω : Ω) : 0 ≤ empRegIsotropyPop X N ω := by
  rw [empRegIsotropyPop_def]
  exact (empGramSample_posSemidef X N ω).lambdaMin_nonneg

end EmpiricalGram

/-! ### Deterministic Spectral Perturbation -/

section SpectralPerturbation

variable {p : Type*} [Fintype p] [DecidableEq p]

private lemma isHermitian_lambdaMin_eq_eigenvalues₀_last [Nonempty p] {A : Matrix p p ℝ}
    (hA : A.IsHermitian) :
    A.lambdaMin =
      hA.eigenvalues₀ ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  set iLast : Fin (Fintype.card p) := ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  obtain ⟨j, hj⟩ := hA.exists_eigenvalues_eq_lambdaMin
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  have hj' : hA.eigenvalues₀ (e.symm j) = A.lambdaMin := by
    rw [← hj]
    exact (hA.eigenvalues_apply_equivOfCardEq (e.symm j)).symm.trans (by simp [e])
  refine le_antisymm ?_ ?_
  · have hle := hA.lambdaMin_le_eigenvalues (e iLast)
    rwa [hA.eigenvalues_apply_equivOfCardEq] at hle
  · rw [← hj']
    exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm j).2))

/-- Weyl perturbation bound for `Matrix.lambdaMin` on real symmetric matrices under
`Matrix.Norms.L2Operator`: `|A.lambdaMin - B.lambdaMin| ≤ ‖A - B‖`. -/
theorem abs_lambdaMin_sub_le_norm {A B : Matrix p p ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    |A.lambdaMin - B.lambdaMin| ≤ ‖A - B‖ := by
  by_cases hp : Nonempty p
  · have : Nonempty p := hp
    have hHA := isHermitian_iff_isSymm.mpr hA
    have hHB := isHermitian_iff_isSymm.mpr hB
    rw [isHermitian_lambdaMin_eq_eigenvalues₀_last hHA,
      isHermitian_lambdaMin_eq_eigenvalues₀_last hHB]
    exact hHA.abs_eigenvalues₀_sub_le_norm hHB _
  · have : IsEmpty p := not_nonempty_iff.mp hp
    simp

/-- Deterministic spectral perturbation bound: if `G` is symmetric with `μ₀ ≤ G.lambdaMin` and
`‖empGramSample X N ω - G‖ ≤ μ₀ / 2`, then `μ₀ / 2 ≤ empRegIsotropyPop X N ω`. -/
theorem empRegIsotropyPop_ge_half_of_norm_sub_le {Ω : Type*} {X : ℕ → Ω → p → ℝ} {N : ℕ}
    {ω : Ω} {G : Matrix p p ℝ} (hG : G.IsSymm) {μ₀ : ℝ} (hμ : μ₀ ≤ G.lambdaMin)
    (hdev : ‖empGramSample X N ω - G‖ ≤ μ₀ / 2) :
    μ₀ / 2 ≤ empRegIsotropyPop X N ω := by
  have hweyl := abs_lambdaMin_sub_le_norm (empGramSample_isSymm X N ω) hG
  rw [empRegIsotropyPop_def]
  linarith [(abs_le.mp hweyl).1]

end SpectralPerturbation

end Papers.arxiv_2605_09545
