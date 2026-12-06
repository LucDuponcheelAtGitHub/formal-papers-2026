module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_23960.Setup
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Two-Class Gaussian Mixture Discriminant, Entropy Sensitivity, and Fisher Information

Formalizes the homoscedastic two-class Gaussian discriminant model and exact Fisher-information
formulas in Section 4.1 of Wang, Wu, and McLachlan, "Learning from
Uncertainty-dependent Missing Labels for Semi-supervised Classification" (`arXiv:2608.23960v1`),
under standard Lean axioms.

1. **Homoscedastic Gaussian discriminant and posterior**: defines `gaussDiscriminant`,
   `gaussPosterior`, and `gaussJointDensity`, bridges `marginalDensity` to
   `TauCeti.Probability.gaussianMixturePDFReal`, proves that `posteriorProb` recovers
   `gaussPosterior`, and establishes the equal-prior symmetric reduction `d_θ(y) = 2 μ y / σ²`.
2. **Symmetric score, entropy sensitivity, and exact Fisher information**: defines `symGaussScore`,
   `symGaussEntropySens`, `symGaussMissingProb`, and `symGaussMixLaw` via
   `TauCeti.Probability.gaussianMixtureMeasure` (with `Real.binEntropy` for posterior entropy), and
   the discriminant-direction Fisher information quantities `symGaussICC`, `symGaussIUC`,
   `symGaussICCMiss`, `symGaussICCMissWeighted`, `symGaussIMech`, `symGaussIObs`,
   `symGaussIMCAR`, and `symGaussExpectedMissingRate`. Proves `symGaussICC δ σSq = 1 / (4 * σSq)`,
   total covariance `symGaussICC = symGaussIUC + symGaussICCMiss`, interior range, continuity, and
   budget-matching surjectivity `exists_symGaussExpectedMissingRate_eq` of
   `symGaussExpectedMissingRate` onto `(0, 1)`, and the favorable missingness criterion
   `symGaussIMCAR_lt_symGaussIObs_iff`.

The Markov-kernel joint law `symGaussJointLaw` instantiating Theorem 3.1, the
Section 4.1 numerical check, and Section 4.3 budget allocation are in
`Papers.arxiv_2608_23960.GaussianMixtureBridge`.

## Main declarations

- Gaussian LDA and symmetric score: `gaussDiscriminant`, `gaussPosterior`, `gaussJointDensity`,
  `marginalDensity_gaussJointDensity_eq_gaussianMixturePDFReal`,
  `posteriorProb_gaussJointDensity_eq_gaussPosterior`, `gaussDiscriminant_symmetric`,
  `gaussPosterior_symmetric`, `symGaussScore`, `hasDerivAt_log_gaussJointDensity_sym`,
  `symGaussScore_diff`, `symGaussCondVar_eq`, `hasDerivAt_symGaussEntropy`, `symGaussEntropySens`,
  `symGaussEntropySens_eq`.
- Mixture Fisher information and expected missingness: `symGaussMixLaw`, `integral_symGaussMixLaw`,
  `symGaussICC`, `symGaussICC_eq`, `symGaussICCMiss`, `symGaussICCMissWeighted`, `symGaussIMech`,
  `symGaussIObs`, `symGaussIMCAR`, `symGaussExpectedMissingRate`,
  `symGaussExpectedMissingRate_mem_Ioo`, `continuous_symGaussExpectedMissingRate`,
  `exists_symGaussExpectedMissingRate_eq`, `symGaussIMCAR_lt_symGaussIObs_iff`.

## Source correspondence

In `AoS_2026-07_.tex`, Section 4.1:
discriminant, posterior, symmetric reduction, entropy derivative, `A(Y; δ)`, `I_CC^(δ)`,
`I_CC^(miss),(δ)`, `I_CC^(miss,r),(δ)`, `I_mech^(δ)`, `I_obs^(δ)`, `I_MCAR^(δ)`, intercept
calibration `E[r_δ(Y)] = γ`, and the favorable missingness inequality.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators unitInterval Topology

namespace Papers.arxiv_2608_23960

/-! ### Homoscedastic Two-Class Gaussian Discriminant and Posterior -/

section GaussianLDA

/-- Linear discriminant function `log(π₁ / (1 - π₁)) + ((y - μ₂)² - (y - μ₁)²) / (2 σ²)`
for a homoscedastic two-class Gaussian model with common variance `σSq`. -/
def gaussDiscriminant (π₁ μ₁ μ₂ σSq y : ℝ) : ℝ :=
  Real.log (π₁ / (1 - π₁)) + ((y - μ₂) ^ 2 - (y - μ₁) ^ 2) / (2 * σSq)

/-- Definitional unfolding of `gaussDiscriminant`. -/
lemma gaussDiscriminant_def (π₁ μ₁ μ₂ σSq y : ℝ) :
    gaussDiscriminant π₁ μ₁ μ₂ σSq y =
      Real.log (π₁ / (1 - π₁)) + ((y - μ₂) ^ 2 - (y - μ₁) ^ 2) / (2 * σSq) := by rfl

/-- First-class posterior probability `τ₁(y) = sigmoid(gaussDiscriminant π₁ μ₁ μ₂ σSq y)`
for the homoscedastic two-class Gaussian model. -/
def gaussPosterior (π₁ μ₁ μ₂ σSq y : ℝ) : ℝ :=
  Real.sigmoid (gaussDiscriminant π₁ μ₁ μ₂ σSq y)

/-- Definitional unfolding of `gaussPosterior`. -/
lemma gaussPosterior_def (π₁ μ₁ μ₂ σSq y : ℝ) :
    gaussPosterior π₁ μ₁ μ₂ σSq y = Real.sigmoid (gaussDiscriminant π₁ μ₁ μ₂ σSq y) := by rfl

/-- Strict positivity of `gaussPosterior` everywhere. -/
lemma gaussPosterior_pos (π₁ μ₁ μ₂ σSq y : ℝ) : 0 < gaussPosterior π₁ μ₁ μ₂ σSq y :=
  Real.sigmoid_pos _

/-- Strict upper bound `gaussPosterior < 1` everywhere. -/
lemma gaussPosterior_lt_one (π₁ μ₁ μ₂ σSq y : ℝ) : gaussPosterior π₁ μ₁ μ₂ σSq y < 1 :=
  Real.sigmoid_lt_one _

/-- Joint label–feature density for the homoscedastic two-class Gaussian mixture, where `z = 0`
corresponds to class `1` (weight `π₁`, mean `μ₁`) and `z = 1` corresponds to class `2`
(weight `1 - π₁`, mean `μ₂`). -/
def gaussJointDensity (π₁ μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) (z : Fin 2) : ℝ :=
  if z = 0 then π₁ * ProbabilityTheory.gaussianPDFReal μ₁ σSq y
  else (1 - π₁) * ProbabilityTheory.gaussianPDFReal μ₂ σSq y

/-- Definitional unfolding of `gaussJointDensity`. -/
lemma gaussJointDensity_def (π₁ μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) (z : Fin 2) :
    gaussJointDensity π₁ μ₁ μ₂ σSq y z =
      if z = 0 then π₁ * ProbabilityTheory.gaussianPDFReal μ₁ σSq y
      else (1 - π₁) * ProbabilityTheory.gaussianPDFReal μ₂ σSq y := by rfl

/-- Evaluation of `gaussJointDensity` at class `z = 0`. -/
@[simp, grind =]
lemma gaussJointDensity_zero (π₁ μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) :
    gaussJointDensity π₁ μ₁ μ₂ σSq y 0 = π₁ * ProbabilityTheory.gaussianPDFReal μ₁ σSq y := by rfl

/-- Evaluation of `gaussJointDensity` at class `z = 1`. -/
@[simp, grind =]
lemma gaussJointDensity_one (π₁ μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) :
    gaussJointDensity π₁ μ₁ μ₂ σSq y 1 =
      (1 - π₁) * ProbabilityTheory.gaussianPDFReal μ₂ σSq y := by rfl

/-- Strict positivity of `gaussJointDensity` when `π₁ ∈ (0, 1)` and `0 < σSq`. -/
lemma gaussJointDensity_pos {π₁ : ℝ} (hπ : π₁ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : ℝ) {σSq : ℝ≥0}
    (hσ : 0 < σSq) (y : ℝ) (z : Fin 2) : 0 < gaussJointDensity π₁ μ₁ μ₂ σSq y z := by
  by_cases hz : z = 0
  · rw [hz, gaussJointDensity_zero]
    exact mul_pos hπ.1 (ProbabilityTheory.gaussianPDFReal_pos μ₁ σSq y hσ.ne')
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, gaussJointDensity_one]
    exact mul_pos (sub_pos.2 hπ.2) (ProbabilityTheory.gaussianPDFReal_pos μ₂ σSq y hσ.ne')

/-- Nonnegativity of `gaussJointDensity` when `π₁ ∈ [0, 1]`. -/
lemma gaussJointDensity_nonneg {π₁ : ℝ} (hπ : π₁ ∈ Set.Icc (0 : ℝ) 1) (μ₁ μ₂ : ℝ) (σSq : ℝ≥0)
    (y : ℝ) (z : Fin 2) : 0 ≤ gaussJointDensity π₁ μ₁ μ₂ σSq y z := by
  by_cases hz : z = 0
  · rw [hz, gaussJointDensity_zero]
    exact mul_nonneg hπ.1 (ProbabilityTheory.gaussianPDFReal_nonneg μ₁ σSq y)
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, gaussJointDensity_one]
    exact mul_nonneg (sub_nonneg.2 hπ.2) (ProbabilityTheory.gaussianPDFReal_nonneg μ₂ σSq y)

/-- Explicit two-term expansion of the marginal feature density for `gaussJointDensity`. -/
lemma marginalDensity_gaussJointDensity_eq (π₁ μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) :
    marginalDensity (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y =
      π₁ * ProbabilityTheory.gaussianPDFReal μ₁ σSq y +
        (1 - π₁) * ProbabilityTheory.gaussianPDFReal μ₂ σSq y := by
  rw [marginalDensity_def, Fin.sum_univ_two, gaussJointDensity_zero, gaussJointDensity_one]

/-- For simplex weights `p : StdSimplex ℝ≥0 (Fin 2)` with `π₁ = p.weights 0`, the marginal feature
density of `gaussJointDensity` equals `TauCeti.Probability.gaussianMixturePDFReal`. -/
theorem marginalDensity_gaussJointDensity_eq_gaussianMixturePDFReal
    (p : StdSimplex ℝ≥0 (Fin 2)) (μ₁ μ₂ : ℝ) (σSq : ℝ≥0) (y : ℝ) :
    marginalDensity (fun _ : Unit ↦ gaussJointDensity (p.weights 0 : ℝ) μ₁ μ₂ σSq) () y =
      TauCeti.Probability.gaussianMixturePDFReal p
        (fun i ↦ if i = 0 then μ₁ else μ₂) (fun _ ↦ σSq) y := by
  have hw1 : (p.weights 1 : ℝ) = 1 - (p.weights 0 : ℝ) := by
    have ht : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) = 1 := by exact_mod_cast p.total_fin_two
    linarith
  rw [marginalDensity_gaussJointDensity_eq, TauCeti.Probability.gaussianMixturePDFReal_def,
    Fin.sum_univ_two]
  simp [hw1]

/-- Strict positivity of the marginal feature density for `gaussJointDensity` when `π₁ ∈ (0, 1)`
and `0 < σSq`. -/
lemma marginalDensity_gaussJointDensity_pos {π₁ : ℝ} (hπ : π₁ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : ℝ)
    {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ) :
    0 < marginalDensity (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y :=
  marginalDensity_pos_of_pos (by decide : 0 < 2) (gaussJointDensity_pos hπ μ₁ μ₂ hσ y)

/-- The posterior class-0 probability `posteriorProb` induced by `gaussJointDensity` equals
`gaussPosterior` whenever `π₁ ∈ (0, 1)` and `0 < σSq`. -/
theorem posteriorProb_gaussJointDensity_eq_gaussPosterior {π₁ : ℝ} (hπ : π₁ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ) :
    posteriorProb (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y 0 =
      gaussPosterior π₁ μ₁ μ₂ (σSq : ℝ) y := by
  have hπ0 : π₁ ≠ 0 := hπ.1.ne'
  have h1π : 1 - π₁ ≠ 0 := sub_ne_zero.2 hπ.2.ne'
  have hσ_pos : (0 : ℝ) < (σSq : ℝ) := hσ
  have hsqrt : (Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  have hp0_ne : gaussJointDensity π₁ μ₁ μ₂ σSq y 0 ≠ 0 :=
    (gaussJointDensity_pos hπ μ₁ μ₂ hσ y 0).ne'
  have hlog : Real.exp (-Real.log (π₁ / (1 - π₁))) = (1 - π₁) / π₁ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hπ.1 (sub_pos.2 hπ.2)), inv_div]
  have hexp : Real.exp (-(y - μ₂) ^ 2 / (2 * (σSq : ℝ))) /
        Real.exp (-(y - μ₁) ^ 2 / (2 * (σSq : ℝ))) =
      Real.exp (-(((y - μ₂) ^ 2 - (y - μ₁) ^ 2) / (2 * (σSq : ℝ)))) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hratio : gaussJointDensity π₁ μ₁ μ₂ σSq y 1 / gaussJointDensity π₁ μ₁ μ₂ σSq y 0 =
      Real.exp (-gaussDiscriminant π₁ μ₁ μ₂ (σSq : ℝ) y) := by
    rw [gaussJointDensity_zero, gaussJointDensity_one, ProbabilityTheory.gaussianPDFReal_def,
      ProbabilityTheory.gaussianPDFReal_def, gaussDiscriminant_def, neg_add, Real.exp_add, hlog]
    calc
      ((1 - π₁) * ((Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹ *
          Real.exp (-(y - μ₂) ^ 2 / (2 * (σSq : ℝ))))) /
        (π₁ * ((Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹ *
          Real.exp (-(y - μ₁) ^ 2 / (2 * (σSq : ℝ))))) =
        ((1 - π₁) / π₁) * (Real.exp (-(y - μ₂) ^ 2 / (2 * (σSq : ℝ))) /
          Real.exp (-(y - μ₁) ^ 2 / (2 * (σSq : ℝ)))) := by field_simp
      _ = _ := by rw [hexp]
  rw [posteriorProb_def, marginalDensity_def, Fin.sum_univ_two, gaussPosterior_def,
    Real.sigmoid_def, ← hratio]
  field_simp

/-- The posterior class-1 probability induced by `gaussJointDensity` equals `1 - gaussPosterior`. -/
theorem posteriorProb_gaussJointDensity_one_eq {π₁ : ℝ} (hπ : π₁ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ) :
    posteriorProb (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y 1 =
      1 - gaussPosterior π₁ μ₁ μ₂ (σSq : ℝ) y := by
  have hm := (marginalDensity_gaussJointDensity_pos hπ μ₁ μ₂ hσ y).ne'
  have hsum : posteriorProb (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y 0 +
      posteriorProb (fun _ : Unit ↦ gaussJointDensity π₁ μ₁ μ₂ σSq) () y 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_posteriorProb_eq_one hm
  linarith [posteriorProb_gaussJointDensity_eq_gaussPosterior hπ μ₁ μ₂ hσ y]

/-- Symmetric equal-prior reduction of the Gaussian discriminant function (`π₁ = 1/2`, `μ₁ = μ`,
`μ₂ = -μ`): `gaussDiscriminant (1 / 2) μ (-μ) σSq y = 2 * μ * y / σSq`. -/
theorem gaussDiscriminant_symmetric (μ σSq y : ℝ) :
    gaussDiscriminant (1 / 2) μ (-μ) σSq y = 2 * μ * y / σSq := by
  rw [gaussDiscriminant_def]
  have hlog : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
  have hnum : (y - -μ) ^ 2 - (y - μ) ^ 2 = 2 * (2 * μ * y) := by ring
  rw [hlog, zero_add, hnum, mul_div_mul_left _ _ two_ne_zero]

/-- Separation-parameterized symmetric reduction (`μ₁ = δ / 2`, `μ₂ = -δ / 2`):
`gaussDiscriminant (1 / 2) (δ / 2) (-δ / 2) σSq y = δ * y / σSq`. -/
theorem gaussDiscriminant_symmetric_sep (δ σSq y : ℝ) :
    gaussDiscriminant (1 / 2) (δ / 2) (-δ / 2) σSq y = δ * y / σSq := by
  simpa [neg_div, show 2 * (δ / 2) = δ by ring] using
    gaussDiscriminant_symmetric (δ / 2) σSq y

/-- Symmetric equal-prior reduction of the Gaussian posterior probability (`π₁ = 1/2`, `μ₁ = μ`,
`μ₂ = -μ`): `gaussPosterior (1 / 2) μ (-μ) σSq y = Real.sigmoid (2 * μ * y / σSq)`. -/
theorem gaussPosterior_symmetric (μ σSq y : ℝ) :
    gaussPosterior (1 / 2) μ (-μ) σSq y = Real.sigmoid (2 * μ * y / σSq) := by
  rw [gaussPosterior_def, gaussDiscriminant_symmetric]

/-- Separation-parameterized symmetric reduction of the Gaussian posterior probability:
`gaussPosterior (1 / 2) (δ / 2) (-δ / 2) σSq y = Real.sigmoid (δ * y / σSq)`. -/
theorem gaussPosterior_symmetric_sep (δ σSq y : ℝ) :
    gaussPosterior (1 / 2) (δ / 2) (-δ / 2) σSq y = Real.sigmoid (δ * y / σSq) := by
  rw [gaussPosterior_def, gaussDiscriminant_symmetric_sep]

end GaussianLDA

/-! ### Symmetric Score, Entropy Derivatives, and Uncertainty Sensitivity -/

section SymmetricScoreAndEntropy

/-- Complete-data score with respect to the discriminant separation `δ = μ₁ - μ₂` for the
equal-prior symmetric homoscedastic Gaussian mixture (`μ₁ = δ / 2`, `μ₂ = -δ / 2`). -/
def symGaussScore (σSq δ y : ℝ) (z : Fin 2) : ℝ :=
  if z = 0 then (y - δ / 2) / (2 * σSq) else -(y + δ / 2) / (2 * σSq)

/-- Definitional unfolding of `symGaussScore`. -/
lemma symGaussScore_def (σSq δ y : ℝ) (z : Fin 2) :
    symGaussScore σSq δ y z =
      if z = 0 then (y - δ / 2) / (2 * σSq) else -(y + δ / 2) / (2 * σSq) := by rfl

/-- Evaluation of `symGaussScore` at class `z = 0`. -/
@[simp, grind =]
lemma symGaussScore_zero (σSq δ y : ℝ) : symGaussScore σSq δ y 0 = (y - δ / 2) / (2 * σSq) := by rfl

/-- Evaluation of `symGaussScore` at class `z = 1`. -/
@[simp, grind =]
lemma symGaussScore_one (σSq δ y : ℝ) :
    symGaussScore σSq δ y 1 = -(y + δ / 2) / (2 * σSq) := by rfl

/-- Difference between the two class scores: `S_c(y, 0; δ) - S_c(y, 1; δ) = y / σ²`. -/
theorem symGaussScore_diff (σSq δ y : ℝ) :
    symGaussScore σSq δ y 0 - symGaussScore σSq δ y 1 = y / σSq := by
  simp only [symGaussScore_zero, symGaussScore_one]
  rw [← sub_div, sub_neg_eq_add, show (y - δ / 2) + (y + δ / 2) = 2 * y by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Conditional score variance formula `τ₁ (1 - τ₁) (S_c(y, 0) - S_c(y, 1))² = τ₁ (1 - τ₁) y² / σ⁴`
with `τ₁ = Real.sigmoid (δ * y / σSq)`. -/
theorem symGaussCondVar_eq (σSq δ y : ℝ) :
    let τ₁ := Real.sigmoid (δ * y / σSq)
    τ₁ * (1 - τ₁) * (symGaussScore σSq δ y 0 - symGaussScore σSq δ y 1) ^ 2 =
      τ₁ * (1 - τ₁) * y ^ 2 / σSq ^ 2 := by
  dsimp only; rw [symGaussScore_diff, div_pow, mul_div_assoc']

/-- Expanded conditional variance of `symGaussScore` given `Y = y` under Bernoulli posterior
`τ₁ = Real.sigmoid (δ * y / σSq)`. -/
lemma symGaussCondVar_expand (σSq δ y : ℝ) :
    let τ₁ := Real.sigmoid (δ * y / σSq)
    let sy := τ₁ * symGaussScore σSq δ y 0 + (1 - τ₁) * symGaussScore σSq δ y 1
    τ₁ * (symGaussScore σSq δ y 0 - sy) ^ 2 + (1 - τ₁) * (symGaussScore σSq δ y 1 - sy) ^ 2 =
      τ₁ * (1 - τ₁) * y ^ 2 / σSq ^ 2 := by
  dsimp only; set τ := Real.sigmoid (δ * y / σSq)
  set d := symGaussScore σSq δ y 0 - symGaussScore σSq δ y 1
  have h1 : symGaussScore σSq δ y 0 -
      (τ * symGaussScore σSq δ y 0 + (1 - τ) * symGaussScore σSq δ y 1) = (1 - τ) * d := by ring
  have h2 : symGaussScore σSq δ y 1 -
      (τ * symGaussScore σSq δ y 0 + (1 - τ) * symGaussScore σSq δ y 1) = -(τ * d) := by ring
  rw [h1, h2, show τ * ((1 - τ) * d) ^ 2 + (1 - τ) * (-(τ * d)) ^ 2 = τ * (1 - τ) * d ^ 2 by ring]
  exact symGaussCondVar_eq σSq δ y

/-- Law of total variance decomposition at each `y`: conditional second moment equals squared
conditional mean plus conditional variance. -/
lemma symGaussCondSecondMoment_eq (σSq δ y : ℝ) :
    let τ₁ := Real.sigmoid (δ * y / σSq)
    let sy := τ₁ * symGaussScore σSq δ y 0 + (1 - τ₁) * symGaussScore σSq δ y 1
    τ₁ * (symGaussScore σSq δ y 0) ^ 2 + (1 - τ₁) * (symGaussScore σSq δ y 1) ^ 2 =
      sy ^ 2 + τ₁ * (1 - τ₁) * y ^ 2 / σSq ^ 2 := by
  dsimp only; rw [← symGaussCondVar_expand σSq δ y]; ring

/-- Derivative of the symmetric joint Gaussian density with respect to `δ`. -/
theorem hasDerivAt_gaussJointDensity_sym {σSq : ℝ≥0} (hσ : 0 < σSq) (δ y : ℝ) (z : Fin 2) :
    HasDerivAt (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq y z)
      (gaussJointDensity (1 / 2) (δ / 2) (-δ / 2) σSq y z *
        symGaussScore (σSq : ℝ) δ y z) δ := by
  have hσ_ne : (σSq : ℝ) ≠ 0 := (show (0 : ℝ) < (σSq : ℝ) from hσ).ne'
  by_cases hz : z = 0
  · rw [hz, gaussJointDensity_zero, symGaussScore_zero]
    have hfn : (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq y 0) =
        fun t ↦ (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹ *
          Real.exp (-(y - t / 2) ^ 2 / (2 * (σSq : ℝ)))) := by
      ext t; simp [gaussJointDensity_zero, ProbabilityTheory.gaussianPDFReal_def]
    rw [hfn, ProbabilityTheory.gaussianPDFReal_def]
    have hlin : HasDerivAt (fun t ↦ y - t / 2) (-2⁻¹) δ :=
      (((hasDerivAt_id δ).div_const 2).const_sub y).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun t ↦ -(y - t / 2) ^ 2 / (2 * (σSq : ℝ)))
        ((y - δ / 2) / (2 * (σSq : ℝ))) δ := by
      convert ((hlin.pow 2).neg.div_const (2 * (σSq : ℝ))) using 1; ring
    convert (harg.exp.const_mul (Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹).const_mul (1 / 2 : ℝ)
      using 1; ring
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, gaussJointDensity_one, symGaussScore_one]
    have hfn : (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq y 1) =
        fun t ↦ (1 - (1 / 2 : ℝ)) * ((Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹ *
          Real.exp (-(y + t / 2) ^ 2 / (2 * (σSq : ℝ)))) := by
      ext t
      simp [gaussJointDensity_one, ProbabilityTheory.gaussianPDFReal_def, sub_neg_eq_add, neg_div]
    rw [hfn, ProbabilityTheory.gaussianPDFReal_def]
    have hlin : HasDerivAt (fun t ↦ y + t / 2) (2⁻¹) δ :=
      (((hasDerivAt_id δ).div_const 2).const_add y).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun t ↦ -(y + t / 2) ^ 2 / (2 * (σSq : ℝ)))
        (-(y + δ / 2) / (2 * (σSq : ℝ))) δ := by
      convert ((hlin.pow 2).neg.div_const (2 * (σSq : ℝ))) using 1; ring
    convert (harg.exp.const_mul (Real.sqrt (2 * Real.pi * (σSq : ℝ)))⁻¹).const_mul
      (1 - (1 / 2 : ℝ)) using 1
    simp [sub_neg_eq_add, neg_div]; ring

/-- Derivative of the symmetric complete-data log-density `δ ↦ log p_δ(y, z)` equals
`symGaussScore σSq δ y z` when `0 < σSq`. -/
theorem hasDerivAt_log_gaussJointDensity_sym {σSq : ℝ≥0} (hσ : 0 < σSq) (δ y : ℝ) (z : Fin 2) :
    HasDerivAt (fun t ↦ Real.log (gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq y z))
      (symGaussScore (σSq : ℝ) δ y z) δ := by
  have hp_pos : 0 < gaussJointDensity (1 / 2) (δ / 2) (-δ / 2) σSq y z :=
    gaussJointDensity_pos ⟨by norm_num, by norm_num⟩ (δ / 2) (-δ / 2) hσ y z
  exact ((hasDerivAt_gaussJointDensity_sym hσ δ y z).log hp_pos.ne').congr_deriv
    (mul_div_cancel_left₀ _ hp_pos.ne')

/-- Posterior Shannon entropy of the symmetric Gaussian mixture equals `Real.binEntropy` at
`Real.sigmoid (δ * y / σSq)`. -/
lemma posteriorEntropy_gaussJointDensity_sym {σSq : ℝ≥0} (hσ : 0 < σSq) (δ y : ℝ) :
    posteriorEntropy (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq) δ y =
      Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) := by
  have hπ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : marginalDensity (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq) δ y ≠ 0 := by
    rw [show marginalDensity (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq) δ y =
        marginalDensity (fun _ : Unit ↦ gaussJointDensity (1 / 2) (δ / 2) (-δ / 2) σSq) () y
        from by simp only [marginalDensity_def]]
    exact (marginalDensity_gaussJointDensity_pos hπ (δ / 2) (-δ / 2) hσ y).ne'
  rw [posteriorEntropy_finTwo_eq_binEntropy hm]
  have hpost : posteriorProb (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq) δ y 0 =
      Real.sigmoid (δ * y / (σSq : ℝ)) := by
    rw [show posteriorProb (fun t ↦ gaussJointDensity (1 / 2) (t / 2) (-t / 2) σSq) δ y 0 =
        posteriorProb (fun _ : Unit ↦ gaussJointDensity (1 / 2) (δ / 2) (-δ / 2) σSq) () y 0
        from by simp only [posteriorProb_def, marginalDensity_def]]
    rw [posteriorProb_gaussJointDensity_eq_gaussPosterior hπ (δ / 2) (-δ / 2) hσ y,
      gaussPosterior_symmetric_sep]
  rw [hpost]

/-- Derivative of the posterior Shannon entropy
`δ ↦ Real.binEntropy (Real.sigmoid (δ * y / σSq))`. -/
theorem hasDerivAt_symGaussEntropy (σSq δ y : ℝ) :
    HasDerivAt (fun t ↦ Real.binEntropy (Real.sigmoid (t * y / σSq)))
      (let τ₁ := Real.sigmoid (δ * y / σSq)
       τ₁ * (1 - τ₁) * Real.log ((1 - τ₁) / τ₁) * (y / σSq)) δ := by
  have hlin : HasDerivAt (fun t ↦ t * y / σSq) (y / σSq) δ := by
    simpa [one_mul] using ((hasDerivAt_id δ).mul_const y).div_const σSq
  have hsig : HasDerivAt (fun t ↦ Real.sigmoid (t * y / σSq))
      (Real.sigmoid (δ * y / σSq) * (1 - Real.sigmoid (δ * y / σSq)) * (y / σSq)) δ := by
    change HasDerivAt (Real.sigmoid ∘ fun t ↦ t * y / σSq) _ δ
    exact HasDerivAt.comp δ (Real.hasDerivAt_sigmoid (δ * y / σSq)) hlin
  have hmem : Real.sigmoid (δ * y / σSq) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hcomp : HasDerivAt (Real.binEntropy ∘ fun t ↦ Real.sigmoid (t * y / σSq))
      (Real.log ((1 - Real.sigmoid (δ * y / σSq)) / Real.sigmoid (δ * y / σSq)) *
        (Real.sigmoid (δ * y / σSq) * (1 - Real.sigmoid (δ * y / σSq)) * (y / σSq))) δ :=
    HasDerivAt.comp δ (hasDerivAt_binEntropy_log_div hmem) hsig
  refine hcomp.congr_deriv ?_; dsimp only; ring

/-- Posterior-entropy sensitivity factor `A(y; δ) = τ₁ (1 - τ₁) log ((1 - τ₁) / τ₁)` where
`τ₁ = Real.sigmoid (δ * y / σSq)`. -/
def symGaussEntropySens (σSq δ y : ℝ) : ℝ :=
  let τ₁ := Real.sigmoid (δ * y / σSq)
  τ₁ * (1 - τ₁) * Real.log ((1 - τ₁) / τ₁)

/-- Definitional unfolding of `symGaussEntropySens`. -/
lemma symGaussEntropySens_def (σSq δ y : ℝ) :
    symGaussEntropySens σSq δ y =
      let τ₁ := Real.sigmoid (δ * y / σSq)
      τ₁ * (1 - τ₁) * Real.log ((1 - τ₁) / τ₁) := by rfl

/-- Closed form `symGaussEntropySens σSq δ y = -(τ₁ * (1 - τ₁) * (δ * y / σSq))`. -/
theorem symGaussEntropySens_eq (σSq δ y : ℝ) :
    symGaussEntropySens σSq δ y =
      -(Real.sigmoid (δ * y / σSq) * (1 - Real.sigmoid (δ * y / σSq)) * (δ * y / σSq)) := by
  rw [symGaussEntropySens_def]; dsimp only
  have hpos : Real.sigmoid (δ * y / σSq) ≠ 0 := (Real.sigmoid_pos _).ne'
  have hratio : (1 - Real.sigmoid (δ * y / σSq)) / Real.sigmoid (δ * y / σSq) =
      Real.exp (-(δ * y / σSq)) := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, mul_div_cancel_left₀ _ hpos]
  rw [hratio, Real.log_exp]; ring

/-- Uniform bound `|symGaussEntropySens σSq δ y| ≤ 1` for all `σSq`, `δ`, and `y`. -/
theorem abs_symGaussEntropySens_le_one (σSq δ y : ℝ) : |symGaussEntropySens σSq δ y| ≤ 1 := by
  set τ := Real.sigmoid (δ * y / σSq)
  have hτ0 : 0 < τ := Real.sigmoid_pos _
  have hτ1 : τ < 1 := Real.sigmoid_lt_one _
  have h1τ0 : 0 < 1 - τ := sub_pos.2 hτ1
  have h1 : 0 ≤ -τ * Real.log τ := by
    simpa [Real.negMulLog] using Real.negMulLog_nonneg hτ0.le hτ1.le
  have h2 : 0 ≤ -(1 - τ) * Real.log (1 - τ) := by
    simpa [Real.negMulLog] using Real.negMulLog_nonneg h1τ0.le (sub_le_self 1 hτ0.le)
  have hb1 : -τ * Real.log τ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hτ0)) hτ0.le
    rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hτ0.ne', mul_one] at hmul; linarith [hτ0]
  have hb2 : -(1 - τ) * Real.log (1 - τ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h1τ0)) h1τ0.le
    rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ h1τ0.ne', mul_one] at hmul; linarith [h1τ0]
  have hsplit : symGaussEntropySens σSq δ y =
      (1 - τ) * (-τ * Real.log τ) - τ * (-(1 - τ) * Real.log (1 - τ)) := by
    rw [symGaussEntropySens_def]; dsimp only; rw [Real.log_div h1τ0.ne' hτ0.ne']; ring
  rw [hsplit, abs_le]
  constructor <;> nlinarith [h1τ0, hτ1, hτ0, h1, h2, hb1, hb2]

/-- Logistic missingness probability driven by posterior Shannon entropy in the symmetric
two-class Gaussian model: `r_δ(y) = sigmoid(α₀ + α₁ * H₂(sigmoid(δ y / σ²)))`. -/
def symGaussMissingProb (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ) : ℝ :=
  Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))))

/-- Definitional unfolding of `symGaussMissingProb`. -/
lemma symGaussMissingProb_def (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ) :
    symGaussMissingProb δ σSq α₀ α₁ y =
      Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))) := by rfl

/-- Strict positivity of `symGaussMissingProb`. -/
lemma symGaussMissingProb_pos (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ) :
    0 < symGaussMissingProb δ σSq α₀ α₁ y := Real.sigmoid_pos _

/-- Strict upper bound `symGaussMissingProb < 1`. -/
lemma symGaussMissingProb_lt_one (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ) :
    symGaussMissingProb δ σSq α₀ α₁ y < 1 := Real.sigmoid_lt_one _

private lemma measurable_symGaussEntropy (δ : ℝ) (σSq : ℝ≥0) :
    Measurable (fun y : ℝ ↦ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))) :=
  Real.binEntropy_continuous.measurable.comp
    (continuous_sigmoid.measurable.comp ((measurable_const.mul measurable_id).div_const _))

/-- Measurability of `y ↦ symGaussMissingProb δ σSq α₀ α₁ y`. -/
@[fun_prop]
lemma measurable_symGaussMissingProb (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    Measurable (symGaussMissingProb δ σSq α₀ α₁) :=
  continuous_sigmoid.measurable.comp
    (measurable_const.add (measurable_const.mul (measurable_symGaussEntropy δ σSq)))

end SymmetricScoreAndEntropy

/-! ### Symmetric Mixture Law and Exact Fisher Information -/

section SymmetricFisherInfo

/-- Uniform two-class prior `(1 / 2, 1 / 2)` as an element of `StdSimplex ℝ≥0 (Fin 2)`. -/
def uniformTwoSimplex : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    norm_num

/-- Weight evaluation of `uniformTwoSimplex`: every coordinate weight equals `1 / 2`. -/
@[simp]
lemma uniformTwoSimplex_apply (i : Fin 2) :
    uniformTwoSimplex.weights i = (1 / 2 : ℝ≥0) := by rfl

/-- Equal-prior symmetric two-component Gaussian mixture measure on `ℝ` defined via
`TauCeti.Probability.gaussianMixtureMeasure` with weights `(1 / 2, 1 / 2)` and means
`(δ / 2, -δ / 2)`. -/
def symGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure uniformTwoSimplex
    (fun i ↦ if i = 0 then δ / 2 else -δ / 2) (fun _ ↦ σSq)

/-- Definitional unfolding of `symGaussMixLaw` as `TauCeti.Probability.gaussianMixtureMeasure`. -/
lemma symGaussMixLaw_def (δ : ℝ) (σSq : ℝ≥0) :
    symGaussMixLaw δ σSq =
      TauCeti.Probability.gaussianMixtureMeasure uniformTwoSimplex
        (fun i ↦ if i = 0 then δ / 2 else -δ / 2) (fun _ ↦ σSq) := by rfl

/-- Explicit two-component weighted-sum expansion of `symGaussMixLaw δ σSq`. -/
lemma symGaussMixLaw_eq_add (δ : ℝ) (σSq : ℝ≥0) :
    symGaussMixLaw δ σSq =
      ((1 / 2 : ℝ≥0∞) • gaussianReal (δ / 2) σSq) +
        ((1 / 2 : ℝ≥0∞) • gaussianReal (-δ / 2) σSq) := by
  rw [symGaussMixLaw_def, TauCeti.Probability.gaussianMixtureMeasure_def, Fin.sum_univ_two]
  simp

/-- `symGaussMixLaw δ σSq` is a probability measure for all `δ` and `σSq`. -/
instance instIsProbabilityMeasureSymGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) :
    IsProbabilityMeasure (symGaussMixLaw δ σSq) := by
  rw [symGaussMixLaw_def]; infer_instance

/-- Integrability against `symGaussMixLaw δ σSq` is equivalent to integrability against both
Gaussian components (derived from `TauCeti.Probability.integrable_gaussianMixtureMeasure_iff`). -/
lemma integrable_symGaussMixLaw_iff {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (σSq : ℝ≥0)
    {f : ℝ → E} :
    Integrable f (symGaussMixLaw δ σSq) ↔
      Integrable f (gaussianReal (δ / 2) σSq) ∧ Integrable f (gaussianReal (-δ / 2) σSq) := by
  rw [symGaussMixLaw_def, TauCeti.Probability.integrable_gaussianMixtureMeasure_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num)⟩,
    fun ⟨h0, h1⟩ i _ ↦ ?_⟩
  fin_cases i <;> simpa using ‹_›

/-- Expectation under `symGaussMixLaw δ σSq` is the average of the expectations under the two
symmetric Gaussian components (derived from `TauCeti.Probability.integral_gaussianMixtureMeasure`).
-/
theorem integral_symGaussMixLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (σSq : ℝ≥0) {f : ℝ → E}
    (hf1 : Integrable f (gaussianReal (δ / 2) σSq))
    (hf2 : Integrable f (gaussianReal (-δ / 2) σSq)) :
    ∫ y, f y ∂(symGaussMixLaw δ σSq) =
      (1 / 2 : ℝ) • ∫ y, f y ∂(gaussianReal (δ / 2) σSq) +
        (1 / 2 : ℝ) • ∫ y, f y ∂(gaussianReal (-δ / 2) σSq) := by
  have hf : Integrable f (symGaussMixLaw δ σSq) :=
    (integrable_symGaussMixLaw_iff δ σSq).mpr ⟨hf1, hf2⟩
  rw [symGaussMixLaw_def] at hf ⊢
  rw [TauCeti.Probability.integral_gaussianMixtureMeasure hf, Fin.sum_univ_two]
  simp

/-- Every monomial `y ↦ y ^ n` is integrable against `symGaussMixLaw δ σSq`
(via `TauCeti.Probability.integrable_pow_gaussianMixtureMeasure`). -/
lemma integrable_pow_symGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ n) (symGaussMixLaw δ σSq) :=
  TauCeti.Probability.integrable_pow_gaussianMixtureMeasure _ _ _ n

/-- The identity `id : ℝ → ℝ` belongs to `Lᵖ(symGaussMixLaw δ σSq)` for every finite `p`. -/
lemma memLp_id_symGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) (p : ℝ≥0) :
    MemLp id p (symGaussMixLaw δ σSq) := by
  rw [symGaussMixLaw_eq_add]
  exact ((memLp_id_gaussianReal p (μ := δ / 2) (v := σSq)).smul_measure
    (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞)).add_measure
    ((memLp_id_gaussianReal p (μ := -δ / 2) (v := σSq)).smul_measure
      (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞))

/-- Second moment of `symGaussMixLaw δ σSq`: `E[Y²] = σ² + (δ / 2)²`
(via `TauCeti.Probability.integral_sq_gaussianMixtureMeasure`). -/
theorem integral_sq_symGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) :
    ∫ y, y ^ 2 ∂(symGaussMixLaw δ σSq) = (σSq : ℝ) + (δ / 2) ^ 2 := by
  rw [symGaussMixLaw_def, TauCeti.Probability.integral_sq_gaussianMixtureMeasure, Fin.sum_univ_two]
  simp only [uniformTwoSimplex_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  ring

private lemma measurable_symGaussScore (σSq δ : ℝ) (z : Fin 2) :
    Measurable (fun y : ℝ ↦ symGaussScore σSq δ y z) := by
  by_cases hz : z = 0
  · simp only [hz, symGaussScore_zero]; fun_prop
  · have hz1 : z = 1 := Fin.ext (by omega)
    simp only [hz1, symGaussScore_one]; fun_prop

private lemma symGaussScore_abs_le (σSq δ y : ℝ) (z : Fin 2) :
    |symGaussScore σSq δ y z| ≤ |(2 * σSq)⁻¹| * |y| + |δ / 2| * |(2 * σSq)⁻¹| := by
  by_cases hz : z = 0
  · rw [hz, symGaussScore_zero, div_eq_mul_inv, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sub y (δ / 2)) (abs_nonneg _)).trans_eq (by ring)
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, symGaussScore_one, div_eq_mul_inv, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right (abs_add_le y (δ / 2)) (abs_nonneg _)).trans_eq (by ring)

private lemma symGaussScore_memLp_gaussianReal (m : ℝ) (σSq : ℝ≥0) (δ : ℝ) (z : Fin 2) :
    MemLp (fun y : ℝ ↦ symGaussScore (σSq : ℝ) δ y z) 2 (gaussianReal m σSq) := by
  by_cases hz : z = 0
  · rw [hz]
    refine (((memLp_id_gaussianReal 2 (μ := m) (v := σSq)).sub
      (memLp_const (δ / 2))).const_mul ((2 * (σSq : ℝ))⁻¹)).ae_eq
      (ae_of_all _ fun y ↦ by simp [symGaussScore_zero, div_eq_mul_inv, mul_comm])
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1]
    refine ((((memLp_id_gaussianReal 2 (μ := m) (v := σSq)).add
      (memLp_const (δ / 2))).const_mul ((2 * (σSq : ℝ))⁻¹)).neg).ae_eq (ae_of_all _ fun y ↦ by
        simp only [symGaussScore_one, div_eq_mul_inv, Pi.neg_apply, Pi.add_apply, id_eq]; ring)

private lemma integrable_bound_sq_symGaussMixLaw (δ : ℝ) (σSq : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (C₀ C₂ : ℝ) (hb : ∀ y, |f y| ≤ C₀ + C₂ * y ^ 2) :
    Integrable f (symGaussMixLaw δ σSq) :=
  ((integrable_const C₀).add ((integrable_pow_symGaussMixLaw δ σSq 2).const_mul C₂)).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)

/-- Complete-data Fisher information along `δ` under `symGaussMixLaw δ σSq`:
`I_CC^(δ) = E[τ₁(Y) S_c(Y, 0)² + (1 - τ₁(Y)) S_c(Y, 1)²]`. -/
def symGaussICC (δ : ℝ) (σSq : ℝ≥0) : ℝ :=
  ∫ y, (Real.sigmoid (δ * y / (σSq : ℝ)) * (symGaussScore (σSq : ℝ) δ y 0) ^ 2 +
    (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * (symGaussScore (σSq : ℝ) δ y 1) ^ 2)
    ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussICC`. -/
lemma symGaussICC_def (δ : ℝ) (σSq : ℝ≥0) :
    symGaussICC δ σSq =
      ∫ y, (Real.sigmoid (δ * y / (σSq : ℝ)) * (symGaussScore (σSq : ℝ) δ y 0) ^ 2 +
        (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * (symGaussScore (σSq : ℝ) δ y 1) ^ 2)
        ∂(symGaussMixLaw δ σSq) := by rfl

/-- Feature-only (unlabeled) Fisher information along `δ` under `symGaussMixLaw δ σSq`:
`I_UC^(δ) = E[S_y(Y; δ)²]`. -/
def symGaussIUC (δ : ℝ) (σSq : ℝ≥0) : ℝ :=
  ∫ y, (Real.sigmoid (δ * y / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ y 0 +
    (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ y 1) ^ 2
    ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussIUC`. -/
lemma symGaussIUC_def (δ : ℝ) (σSq : ℝ≥0) :
    symGaussIUC δ σSq =
      ∫ y, (Real.sigmoid (δ * y / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ y 0 +
        (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ y 1) ^ 2
        ∂(symGaussMixLaw δ σSq) := by rfl

/-- Nonnegativity of `symGaussIUC δ σSq`. -/
lemma symGaussIUC_nonneg (δ : ℝ) (σSq : ℝ≥0) : 0 ≤ symGaussIUC δ σSq :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Missing-label conditional score variance along `δ`:
`I_CC^(miss),(δ) = E[τ₁(Y) (1 - τ₁(Y)) Y² / σ⁴]`. -/
def symGaussICCMiss (δ : ℝ) (σSq : ℝ≥0) : ℝ :=
  ∫ y, Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * y ^ 2 /
    (σSq : ℝ) ^ 2 ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussICCMiss`. -/
lemma symGaussICCMiss_def (δ : ℝ) (σSq : ℝ≥0) :
    symGaussICCMiss δ σSq =
      ∫ y, Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * y ^ 2 /
        (σSq : ℝ) ^ 2 ∂(symGaussMixLaw δ σSq) := by rfl

/-- Nonnegativity of `symGaussICCMiss δ σSq`. -/
lemma symGaussICCMiss_nonneg (δ : ℝ) (σSq : ℝ≥0) : 0 ≤ symGaussICCMiss δ σSq :=
  integral_nonneg fun y ↦ div_nonneg
    (mul_nonneg (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.2 (Real.sigmoid_le_one _)))
      (sq_nonneg y)) (sq_nonneg _)

/-- Weighted missing-information loss along `δ` for missingness probability function `r`:
`I_CC^(miss,r),(δ) = E[r(Y) τ₁(Y) (1 - τ₁(Y)) Y² / σ⁴]`. -/
def symGaussICCMissWeighted (δ : ℝ) (σSq : ℝ≥0) (r : ℝ → ℝ) : ℝ :=
  ∫ y, r y * Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
    y ^ 2 / (σSq : ℝ) ^ 2 ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussICCMissWeighted`. -/
lemma symGaussICCMissWeighted_def (δ : ℝ) (σSq : ℝ≥0) (r : ℝ → ℝ) :
    symGaussICCMissWeighted δ σSq r =
      ∫ y, r y * Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
        y ^ 2 / (σSq : ℝ) ^ 2 ∂(symGaussMixLaw δ σSq) := by rfl

/-- With unit weight `r ≡ 1`, `symGaussICCMissWeighted` equals `symGaussICCMiss`. -/
@[simp, grind =]
lemma symGaussICCMissWeighted_one (δ : ℝ) (σSq : ℝ≥0) :
    symGaussICCMissWeighted δ σSq (fun _ ↦ 1) = symGaussICCMiss δ σSq := by
  simp [symGaussICCMissWeighted_def, symGaussICCMiss_def]

/-- With constant weight `r ≡ γ`, `symGaussICCMissWeighted` equals `γ * symGaussICCMiss`. -/
theorem symGaussICCMissWeighted_const (δ : ℝ) (σSq : ℝ≥0) (γ : ℝ) :
    symGaussICCMissWeighted δ σSq (fun _ ↦ γ) = γ * symGaussICCMiss δ σSq := by
  rw [symGaussICCMissWeighted_def, symGaussICCMiss_def, ← integral_const_mul]
  congr 1 with y; ring

private lemma integrable_symGaussICCMiss (δ : ℝ) (σSq : ℝ≥0) :
    Integrable (fun y : ℝ ↦
      Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * y ^ 2 /
        (σSq : ℝ) ^ 2) (symGaussMixLaw δ σSq) := by
  have hm : Measurable (fun y : ℝ ↦
      Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * y ^ 2 /
        (σSq : ℝ) ^ 2) :=
    ((((continuous_sigmoid.measurable.comp (by fun_prop)).mul
      (measurable_const.sub (continuous_sigmoid.measurable.comp (by fun_prop)))).mul
      (measurable_id.pow_const 2)).div_const _)
  refine integrable_bound_sq_symGaussMixLaw δ σSq hm 0 (1 / (4 * (σSq : ℝ) ^ 2)) fun y ↦ ?_
  have hvar : Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) ≤ 1 / 4 :=
    by simpa [binaryPosteriorVar_def] using binaryPosteriorVar_le_quarter _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.sigmoid_nonneg _)
    (sub_nonneg.2 (Real.sigmoid_le_one _))) (sq_nonneg y)) (sq_nonneg _)), zero_add]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvar (sq_nonneg y))
    (sq_nonneg _)).trans_eq (by ring)

private lemma integrable_symGaussIUC (δ : ℝ) (σSq : ℝ≥0) :
    Integrable (fun y : ℝ ↦
      (Real.sigmoid (δ * y / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ y 0 +
        (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ y 1) ^ 2)
      (symGaussMixLaw δ σSq) := by
  have hτ : Measurable (fun y : ℝ ↦ Real.sigmoid (δ * y / (σSq : ℝ))) :=
    continuous_sigmoid.measurable.comp (by fun_prop)
  have hm : Measurable (fun y : ℝ ↦
      (Real.sigmoid (δ * y / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ y 0 +
        (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ y 1) ^ 2) :=
    ((hτ.mul (measurable_symGaussScore (σSq : ℝ) δ 0)).add
      ((measurable_const.sub hτ).mul (measurable_symGaussScore (σSq : ℝ) δ 1))).pow_const 2
  let a : ℝ := (2 * (σSq : ℝ))⁻¹
  let b : ℝ := |δ / 2| * |a|
  refine integrable_bound_sq_symGaussMixLaw δ σSq hm (2 * b ^ 2) (2 * a ^ 2) fun y ↦ ?_
  set τ := Real.sigmoid (δ * y / (σSq : ℝ))
  have hsy : |τ * symGaussScore (σSq : ℝ) δ y 0 + (1 - τ) * symGaussScore (σSq : ℝ) δ y 1| ≤
      |a| * |y| + b := by
    calc
      _ ≤ τ * |symGaussScore (σSq : ℝ) δ y 0| + (1 - τ) * |symGaussScore (σSq : ℝ) δ y 1| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _),
            abs_of_nonneg (sub_nonneg.2 (Real.sigmoid_le_one _))]
      _ ≤ τ * (|a| * |y| + b) + (1 - τ) * (|a| * |y| + b) :=
          add_le_add (mul_le_mul_of_nonneg_left (symGaussScore_abs_le _ _ _ 0)
              (Real.sigmoid_nonneg _))
            (mul_le_mul_of_nonneg_left (symGaussScore_abs_le _ _ _ 1)
              (sub_nonneg.2 (Real.sigmoid_le_one _)))
      _ = _ := by ring
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (τ * _ + _)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hsy 2).trans (by
    nlinarith [sq_nonneg (|a| * |y| - b), sq_abs a, sq_abs y])

/-- Whenever `r y ≤ 1` everywhere and `r` is measurable,
`symGaussICCMissWeighted δ σSq r ≤ symGaussICCMiss δ σSq`. -/
theorem symGaussICCMissWeighted_le_symGaussICCMiss (δ : ℝ) (σSq : ℝ≥0) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) (hr_le : ∀ y, r y ≤ 1) :
    symGaussICCMissWeighted δ σSq r ≤ symGaussICCMiss δ σSq := by
  have hm : Measurable (fun y : ℝ ↦
      r y * Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
        y ^ 2 / (σSq : ℝ) ^ 2) :=
    ((((hr_meas.mul (continuous_sigmoid.measurable.comp (by fun_prop))).mul
      (measurable_const.sub (continuous_sigmoid.measurable.comp (by fun_prop)))).mul
      (measurable_id.pow_const 2)).div_const _)
  have hle_pt : ∀ y : ℝ,
      r y * Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
          y ^ 2 / (σSq : ℝ) ^ 2 ≤
        Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
          y ^ 2 / (σSq : ℝ) ^ 2 := fun y ↦ by
    have hnn : 0 ≤ Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
        y ^ 2 / (σSq : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.sigmoid_nonneg _)
        (sub_nonneg.2 (Real.sigmoid_le_one _))) (sq_nonneg y)) (sq_nonneg _)
    calc
      _ = r y * (Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
          y ^ 2 / (σSq : ℝ) ^ 2) := by ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hr_le y) hnn
      _ = _ := one_mul _
  have hint : Integrable (fun y : ℝ ↦
      r y * Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
        y ^ 2 / (σSq : ℝ) ^ 2) (symGaussMixLaw δ σSq) := by
    refine (integrable_symGaussICCMiss δ σSq).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (hr_nonneg y) (Real.sigmoid_nonneg _)) (sub_nonneg.2 (Real.sigmoid_le_one _)))
      (sq_nonneg y)) (sq_nonneg _))]
    exact hle_pt y
  exact integral_mono hint (integrable_symGaussICCMiss δ σSq) hle_pt

/-- Mechanism curvature along `δ` under the logistic entropy missingness mechanism:
`I_mech^(δ)(α₀, α₁) = (α₁² / σ⁴) * E[r(Y)(1 - r(Y)) Y² A(Y; δ)²]`. -/
def symGaussIMech (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : ℝ :=
  (α₁ ^ 2 / (σSq : ℝ) ^ 2) *
    ∫ y, symGaussMissingProb δ σSq α₀ α₁ y * (1 - symGaussMissingProb δ σSq α₀ α₁ y) *
      y ^ 2 * (symGaussEntropySens (σSq : ℝ) δ y) ^ 2 ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussIMech`. -/
lemma symGaussIMech_def (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    symGaussIMech δ σSq α₀ α₁ =
      (α₁ ^ 2 / (σSq : ℝ) ^ 2) *
        ∫ y, symGaussMissingProb δ σSq α₀ α₁ y * (1 - symGaussMissingProb δ σSq α₀ α₁ y) *
          y ^ 2 * (symGaussEntropySens (σSq : ℝ) δ y) ^ 2 ∂(symGaussMixLaw δ σSq) := by rfl

/-- Nonnegativity of `symGaussIMech δ σSq α₀ α₁`. -/
lemma symGaussIMech_nonneg (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : 0 ≤ symGaussIMech δ σSq α₀ α₁ := by
  rw [symGaussIMech_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun y ↦ ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (symGaussMissingProb_pos _ _ _ _ _).le
    (sub_nonneg.2 (symGaussMissingProb_lt_one _ _ _ _ _).le)) (sq_nonneg y)) (sq_nonneg _)

/-- Observed-data Fisher information along `δ` under the symmetric Gaussian mixture and logistic
entropy missingness mechanism: `I_obs^(δ) = I_CC^(δ) - I_CC^(miss,r),(δ) + I_mech^(δ)`. -/
def symGaussIObs (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : ℝ :=
  symGaussICC δ σSq - symGaussICCMissWeighted δ σSq (symGaussMissingProb δ σSq α₀ α₁) +
    symGaussIMech δ σSq α₀ α₁

/-- Definitional unfolding of `symGaussIObs`. -/
lemma symGaussIObs_def (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    symGaussIObs δ σSq α₀ α₁ =
      symGaussICC δ σSq - symGaussICCMissWeighted δ σSq (symGaussMissingProb δ σSq α₀ α₁) +
        symGaussIMech δ σSq α₀ α₁ := by rfl

/-- Non-informative (MCAR) partial-labeling Fisher information baseline with missingness rate `γ`:
`I_MCAR^(δ) = I_CC^(δ) - γ * I_CC^(miss),(δ)`. -/
def symGaussIMCAR (δ : ℝ) (σSq : ℝ≥0) (γ : ℝ) : ℝ :=
  symGaussICC δ σSq - γ * symGaussICCMiss δ σSq

/-- Definitional unfolding of `symGaussIMCAR`. -/
lemma symGaussIMCAR_def (δ : ℝ) (σSq : ℝ≥0) (γ : ℝ) :
    symGaussIMCAR δ σSq γ = symGaussICC δ σSq - γ * symGaussICCMiss δ σSq := by rfl

/-- Expected missingness rate `γ = E[r_δ(Y)]` under `symGaussMixLaw δ σSq`. -/
def symGaussExpectedMissingRate (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : ℝ :=
  ∫ y, symGaussMissingProb δ σSq α₀ α₁ y ∂(symGaussMixLaw δ σSq)

/-- Definitional unfolding of `symGaussExpectedMissingRate`. -/
lemma symGaussExpectedMissingRate_def (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    symGaussExpectedMissingRate δ σSq α₀ α₁ =
      ∫ y, symGaussMissingProb δ σSq α₀ α₁ y ∂(symGaussMixLaw δ σSq) := by rfl

private lemma integral_sq_symGaussScore (σSq : ℝ≥0) (hσ : 0 < σSq) (δ : ℝ) (z : Fin 2) :
    ∫ y, (symGaussScore (σSq : ℝ) δ y z) ^ 2
        ∂(gaussianReal (if z = 0 then δ / 2 else -δ / 2) σSq) =
      1 / (4 * (σSq : ℝ)) := by
  have hσ_pos : (0 : ℝ) < (σSq : ℝ) := hσ
  have hvar := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
    (if z = 0 then δ / 2 else -δ / 2) σSq 1
  simp only [mul_one, pow_one, Nat.reduceSub, Nat.doubleFactorial] at hvar
  have hint : ∫ y, (symGaussScore (σSq : ℝ) δ y z) ^ 2
        ∂(gaussianReal (if z = 0 then δ / 2 else -δ / 2) σSq) =
      (∫ y, (y - (if z = 0 then δ / 2 else -δ / 2)) ^ 2
        ∂(gaussianReal (if z = 0 then δ / 2 else -δ / 2) σSq)) / (2 * (σSq : ℝ)) ^ 2 := by
    rw [← integral_div]; congr 1 with y
    split_ifs with hz
    · rw [hz, symGaussScore_zero, div_pow]
    · have hz1 : z = 1 := Fin.ext (by omega)
      rw [hz1, symGaussScore_one, neg_div, neg_sq, div_pow, show y - -δ / 2 = y + δ / 2 by ring]
  rw [hint, hvar]; norm_num; field_simp; ring

/-- Exact complete-data Fisher information along `δ` in the symmetric homoscedastic two-class
Gaussian mixture: `I_CC^(δ) = 1 / (4 σ²)` whenever `0 < σSq`. -/
theorem symGaussICC_eq (δ : ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) :
    symGaussICC δ σSq = 1 / (4 * (σSq : ℝ)) := by
  have hπ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun y ↦
    Real.sigmoid (δ * y / (σSq : ℝ)) * (symGaussScore (σSq : ℝ) δ y 0) ^ 2 +
      (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * (symGaussScore (σSq : ℝ) δ y 1) ^ 2
  have hf_int : ∀ m : ℝ, Integrable f (gaussianReal m σSq) := fun m ↦ by
    have hτ : Measurable (fun y : ℝ ↦ Real.sigmoid (δ * y / (σSq : ℝ))) :=
      continuous_sigmoid.measurable.comp (by fun_prop)
    refine ((symGaussScore_memLp_gaussianReal m σSq δ 0).integrable_sq.add
      (symGaussScore_memLp_gaussianReal m σSq δ 1).integrable_sq).mono'
      (((hτ.mul ((measurable_symGaussScore (σSq : ℝ) δ 0).pow_const 2)).add
        ((measurable_const.sub hτ).mul
          ((measurable_symGaussScore (σSq : ℝ) δ 1).pow_const 2))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ f y := add_nonneg (mul_nonneg (Real.sigmoid_nonneg _) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.2 (Real.sigmoid_le_one _)) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; simp only [f, Pi.add_apply]
    nlinarith [Real.sigmoid_pos (δ * y / (σSq : ℝ)), Real.sigmoid_lt_one (δ * y / (σSq : ℝ)),
      sq_nonneg (symGaussScore (σSq : ℝ) δ y 0), sq_nonneg (symGaussScore (σSq : ℝ) δ y 1)]
  have hcomp0 : Integrable (fun y : ℝ ↦ gaussianPDFReal (δ / 2) σSq y *
      (symGaussScore (σSq : ℝ) δ y 0) ^ 2) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (E := ℝ)
        hσ.ne').1 (symGaussScore_memLp_gaussianReal (δ / 2) σSq δ 0).integrable_sq
  have hcomp1 : Integrable (fun y : ℝ ↦ gaussianPDFReal (-δ / 2) σSq y *
      (symGaussScore (σSq : ℝ) δ y 1) ^ 2) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (E := ℝ)
        hσ.ne').1 (symGaussScore_memLp_gaussianReal (-δ / 2) σSq δ 1).integrable_sq
  have hL1 : Integrable (fun y : ℝ ↦ gaussianPDFReal (δ / 2) σSq y * f y) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (E := ℝ)
        hσ.ne').1 (hf_int (δ / 2))
  have hL2 : Integrable (fun y : ℝ ↦ gaussianPDFReal (-δ / 2) σSq y * f y) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (E := ℝ)
        hσ.ne').1 (hf_int (-δ / 2))
  have h_pt : ∀ y : ℝ, (1 / 2 : ℝ) * (gaussianPDFReal (δ / 2) σSq y * f y) +
        (1 / 2 : ℝ) * (gaussianPDFReal (-δ / 2) σSq y * f y) =
      (1 / 2 : ℝ) * (gaussianPDFReal (δ / 2) σSq y * (symGaussScore (σSq : ℝ) δ y 0) ^ 2) +
        (1 / 2 : ℝ) * (gaussianPDFReal (-δ / 2) σSq y * (symGaussScore (σSq : ℝ) δ y 1) ^ 2) := by
    intro y
    set p := fun (_ : Unit) ↦ gaussJointDensity (1 / 2) (δ / 2) (-δ / 2) σSq
    have hm_pos := marginalDensity_gaussJointDensity_pos hπ (δ / 2) (-δ / 2) hσ y
    have hτ0 : posteriorProb p () y 0 = Real.sigmoid (δ * y / (σSq : ℝ)) := by
      rw [posteriorProb_gaussJointDensity_eq_gaussPosterior hπ (δ / 2) (-δ / 2) hσ y,
        gaussPosterior_symmetric_sep]
    have hτ1 : posteriorProb p () y 1 = 1 - Real.sigmoid (δ * y / (σSq : ℝ)) := by
      rw [posteriorProb_gaussJointDensity_one_eq hπ (δ / 2) (-δ / 2) hσ y,
        gaussPosterior_symmetric_sep]
    have hp0 := posteriorProb_mul_marginalDensity p hm_pos.ne' 0
    have hp1 := posteriorProb_mul_marginalDensity p hm_pos.ne' 1
    simp only [p, gaussJointDensity_zero, gaussJointDensity_one] at hp0 hp1
    have hmarg : marginalDensity p () y = (1 / 2 : ℝ) * gaussianPDFReal (δ / 2) σSq y +
        (1 / 2 : ℝ) * gaussianPDFReal (-δ / 2) σSq y := by
      rw [marginalDensity_gaussJointDensity_eq]; norm_num [neg_div]
    calc
      _ = marginalDensity p () y * (posteriorProb p () y 0 * (symGaussScore (σSq : ℝ) δ y 0) ^ 2 +
          posteriorProb p () y 1 * (symGaussScore (σSq : ℝ) δ y 1) ^ 2) := by
          simp only [f]; rw [hmarg, hτ0, hτ1]; ring
      _ = (posteriorProb p () y 0 * marginalDensity p () y) * (symGaussScore (σSq : ℝ) δ y 0) ^ 2 +
          (posteriorProb p () y 1 * marginalDensity p () y) *
            (symGaussScore (σSq : ℝ) δ y 1) ^ 2 := by ring
      _ = _ := by rw [hp0, hp1]; norm_num [neg_div]; ring
  rw [symGaussICC_def]
  calc
    ∫ y, f y ∂(symGaussMixLaw δ σSq) = (1 / 2 : ℝ) * ∫ y, f y ∂(gaussianReal (δ / 2) σSq) +
        (1 / 2 : ℝ) * ∫ y, f y ∂(gaussianReal (-δ / 2) σSq) := by
      simpa [smul_eq_mul] using integral_symGaussMixLaw δ σSq (hf_int (δ / 2)) (hf_int (-δ / 2))
    _ = ∫ y, ((1 / 2 : ℝ) * (gaussianPDFReal (δ / 2) σSq y * f y) +
          (1 / 2 : ℝ) * (gaussianPDFReal (-δ / 2) σSq y * f y)) := by
      rw [integral_gaussianReal_eq_integral_smul hσ.ne',
        integral_gaussianReal_eq_integral_smul hσ.ne']
      simp only [smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hL1.const_mul _) (hL2.const_mul _)]
    _ = ∫ y, ((1 / 2 : ℝ) * (gaussianPDFReal (δ / 2) σSq y * (symGaussScore (σSq : ℝ) δ y 0) ^ 2) +
          (1 / 2 : ℝ) * (gaussianPDFReal (-δ / 2) σSq y *
            (symGaussScore (σSq : ℝ) δ y 1) ^ 2)) := by congr 1 with y; exact h_pt y
    _ = (1 / 2 : ℝ) * ∫ y, (symGaussScore (σSq : ℝ) δ y 0) ^ 2 ∂(gaussianReal (δ / 2) σSq) +
          (1 / 2 : ℝ) * ∫ y, (symGaussScore (σSq : ℝ) δ y 1) ^ 2 ∂(gaussianReal (-δ / 2) σSq) := by
      rw [integral_add (hcomp0.const_mul _) (hcomp1.const_mul _), integral_const_mul,
        integral_const_mul, integral_gaussianReal_eq_integral_smul hσ.ne',
        integral_gaussianReal_eq_integral_smul hσ.ne']; simp only [smul_eq_mul]
    _ = 1 / (4 * (σSq : ℝ)) := by
      have h0 := integral_sq_symGaussScore σSq hσ δ 0
      have h1 := integral_sq_symGaussScore σSq hσ δ 1
      simp only [ite_true, show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at h0 h1
      rw [h0, h1]; ring

/-- Scalar law of total covariance for the symmetric Gaussian mixture:
`symGaussICC δ σSq = symGaussIUC δ σSq + symGaussICCMiss δ σSq`. -/
theorem symGaussICC_eq_add_symGaussICCMiss (δ : ℝ) (σSq : ℝ≥0) :
    symGaussICC δ σSq = symGaussIUC δ σSq + symGaussICCMiss δ σSq := by
  rw [symGaussICC_def, symGaussIUC_def, symGaussICCMiss_def,
    ← integral_add (integrable_symGaussIUC δ σSq) (integrable_symGaussICCMiss δ σSq)]
  congr 1 with y; exact symGaussCondSecondMoment_eq (σSq : ℝ) δ y

/-- Total-covariance upper bound `symGaussICCMiss δ σSq ≤ symGaussICC δ σSq`. -/
theorem symGaussICCMiss_le_symGaussICC (δ : ℝ) (σSq : ℝ≥0) :
    symGaussICCMiss δ σSq ≤ symGaussICC δ σSq := by
  rw [symGaussICC_eq_add_symGaussICCMiss]
  exact le_add_of_nonneg_left (symGaussIUC_nonneg δ σSq)

/-- Upper bound `symGaussICCMiss δ σSq ≤ 1 / (4 σ²)` whenever `0 < σSq`. -/
theorem symGaussICCMiss_le_inv_four_mul (δ : ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) :
    symGaussICCMiss δ σSq ≤ 1 / (4 * (σSq : ℝ)) :=
  (symGaussICCMiss_le_symGaussICC δ σSq).trans_eq (symGaussICC_eq δ hσ)

/-- Elementary variance upper bound `symGaussICCMiss δ σSq ≤ (σ² + (δ / 2)²) / (4 σ⁴)`
obtained from `τ₁ (1 - τ₁) ≤ 1 / 4` and `E[Y²] = σ² + (δ / 2)²`. -/
theorem symGaussICCMiss_le_var_bound (δ : ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) :
    symGaussICCMiss δ σSq ≤ ((σSq : ℝ) + (δ / 2) ^ 2) / (4 * (σSq : ℝ) ^ 2) := by
  have hσ_pos : (0 : ℝ) < (σSq : ℝ) := hσ
  have hdom : Integrable (fun y : ℝ ↦ y ^ 2 / (4 * (σSq : ℝ) ^ 2)) (symGaussMixLaw δ σSq) :=
    (integrable_pow_symGaussMixLaw δ σSq 2).div_const _
  have hle : symGaussICCMiss δ σSq ≤ ∫ y, y ^ 2 / (4 * (σSq : ℝ) ^ 2) ∂(symGaussMixLaw δ σSq) := by
    refine integral_mono (integrable_symGaussICCMiss δ σSq) hdom fun y ↦ ?_
    have hvar : Real.sigmoid (δ * y / (σSq : ℝ)) * (1 - Real.sigmoid (δ * y / (σSq : ℝ))) ≤ 1 / 4 :=
      by simpa [binaryPosteriorVar_def] using binaryPosteriorVar_le_quarter _
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvar (sq_nonneg y))
      (sq_nonneg _)).trans_eq (by ring)
  refine hle.trans_eq ?_; rw [integral_div, integral_sq_symGaussMixLaw]

/-- Favorable missingness criterion in the discriminant direction:
`I_MCAR^(δ) < I_obs^(δ) ↔ I_CC^(miss,r),(δ) - γ I_CC^(miss),(δ) < I_mech^(δ)`. -/
theorem symGaussIMCAR_lt_symGaussIObs_iff (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ γ : ℝ) :
    symGaussIMCAR δ σSq γ < symGaussIObs δ σSq α₀ α₁ ↔
      symGaussICCMissWeighted δ σSq (symGaussMissingProb δ σSq α₀ α₁) -
        γ * symGaussICCMiss δ σSq < symGaussIMech δ σSq α₀ α₁ := by
  rw [symGaussIMCAR_def, symGaussIObs_def]
  constructor <;> intro h <;> linarith

/-- Expected missingness rate `symGaussExpectedMissingRate δ σSq α₀ α₁` lies strictly in `(0, 1)`.
-/
theorem symGaussExpectedMissingRate_mem_Ioo (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    symGaussExpectedMissingRate δ σSq α₀ α₁ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [symGaussExpectedMissingRate_def]
  let M : ℝ := |α₀| + |α₁| * Real.log 2
  have hb_lo : ∀ y : ℝ, Real.sigmoid (-M) ≤ symGaussMissingProb δ σSq α₀ α₁ y := fun y ↦ by
    rw [symGaussMissingProb_def]
    refine Real.sigmoid_strictMono.monotone ?_
    have hbe_nn : 0 ≤ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) :=
      Real.binEntropy_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    have hbe_le : Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤ Real.log 2 :=
      Real.binEntropy_le_log_two
    have hmul : -(|α₁| * Real.log 2) ≤
        α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) := by
      have habs := le_abs_self (-α₁)
      nlinarith [neg_abs_le α₁, mul_le_mul_of_nonneg_left hbe_le (abs_nonneg α₁)]
    linarith [neg_abs_le α₀]
  have hb_hi : ∀ y : ℝ, symGaussMissingProb δ σSq α₀ α₁ y ≤ Real.sigmoid M := fun y ↦ by
    rw [symGaussMissingProb_def]
    refine Real.sigmoid_strictMono.monotone ?_
    have hbe_nn : 0 ≤ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) :=
      Real.binEntropy_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    have hbe_le : Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤ Real.log 2 :=
      Real.binEntropy_le_log_two
    have hmul : α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤
        |α₁| * Real.log 2 := by
      nlinarith [le_abs_self α₁, mul_le_mul_of_nonneg_left hbe_le (abs_nonneg α₁)]
    linarith [le_abs_self α₀]
  have hint : Integrable (symGaussMissingProb δ σSq α₀ α₁) (symGaussMixLaw δ σSq) :=
    Integrable.of_bound (measurable_symGaussMissingProb δ σSq α₀ α₁).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (symGaussMissingProb_pos _ _ _ _ _).le]
        exact (symGaussMissingProb_lt_one _ _ _ _ _).le)
  have hlo :
      Real.sigmoid (-M) ≤ ∫ y, symGaussMissingProb δ σSq α₀ α₁ y ∂(symGaussMixLaw δ σSq) := by
    have hc : ∫ _y, Real.sigmoid (-M) ∂(symGaussMixLaw δ σSq) = Real.sigmoid (-M) := by
      simp [measureReal_def, measure_univ]
    rw [← hc]
    exact integral_mono (integrable_const _) hint hb_lo
  have hhi :
      ∫ y, symGaussMissingProb δ σSq α₀ α₁ y ∂(symGaussMixLaw δ σSq) ≤ Real.sigmoid M := by
    have hc : ∫ _y, Real.sigmoid M ∂(symGaussMixLaw δ σSq) = Real.sigmoid M := by
      simp [measureReal_def, measure_univ]
    rw [← hc]
    exact integral_mono hint (integrable_const _) hb_hi
  exact ⟨(Real.sigmoid_pos _).trans_le hlo, hhi.trans_lt (Real.sigmoid_lt_one _)⟩

/-- Continuity of `α₀ ↦ symGaussExpectedMissingRate δ σSq α₀ α₁`. -/
theorem continuous_symGaussExpectedMissingRate (δ : ℝ) (σSq : ℝ≥0) (α₁ : ℝ) :
    Continuous (fun α₀ ↦ symGaussExpectedMissingRate δ σSq α₀ α₁) := by
  simp only [symGaussExpectedMissingRate_def]
  refine MeasureTheory.continuous_of_dominated
    (fun α₀ ↦ (measurable_symGaussMissingProb δ σSq α₀ α₁).aestronglyMeasurable)
    (fun α₀ ↦ ae_of_all _ fun y ↦ ?_) (integrable_const (1 : ℝ))
    (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (symGaussMissingProb_pos _ _ _ _ _).le]
    exact (symGaussMissingProb_lt_one _ _ _ _ _).le
  · simp only [symGaussMissingProb_def]
    exact continuous_sigmoid.comp (continuous_id.add continuous_const)

/-- **Intercept calibration (`E[r_δ(Y)] = γ`)**: for every target missingness proportion
`γ ∈ (0, 1)`, there exists an intercept `α₀ : ℝ` such that
`symGaussExpectedMissingRate δ σSq α₀ α₁ = γ`. -/
theorem exists_symGaussExpectedMissingRate_eq (δ : ℝ) (σSq : ℝ≥0) (α₁ : ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ α₀ : ℝ, symGaussExpectedMissingRate δ σSq α₀ α₁ = γ := by
  have hint : ∀ α₀ : ℝ, Integrable (symGaussMissingProb δ σSq α₀ α₁) (symGaussMixLaw δ σSq) :=
    fun α₀ ↦ Integrable.of_bound
      (measurable_symGaussMissingProb δ σSq α₀ α₁).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (symGaussMissingProb_pos _ _ _ _ _).le]
        exact (symGaussMissingProb_lt_one _ _ _ _ _).le)
  obtain ⟨L_lo, hL_lo⟩ :=
    Filter.eventually_atBot.1 (Real.tendsto_sigmoid_atBot.eventually (gt_mem_nhds hγ.1))
  let a : ℝ := L_lo - |α₁| * Real.log 2
  have ha_pt : ∀ y : ℝ, symGaussMissingProb δ σSq a α₁ y ≤ γ := fun y ↦ by
    rw [symGaussMissingProb_def]
    have hbe_nn : 0 ≤ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) :=
      Real.binEntropy_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    have hbe_le : Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤ Real.log 2 :=
      Real.binEntropy_le_log_two
    have harg : a + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤ L_lo := by
      dsimp only [a]
      nlinarith [le_abs_self α₁, mul_le_mul_of_nonneg_left hbe_le (abs_nonneg α₁)]
    exact (hL_lo _ harg).le
  have ha : symGaussExpectedMissingRate δ σSq a α₁ ≤ γ := by
    rw [symGaussExpectedMissingRate_def]
    have hc : ∫ _y, γ ∂(symGaussMixLaw δ σSq) = γ := by simp [measureReal_def, measure_univ]
    rw [← hc]
    exact integral_mono (hint a) (integrable_const _) ha_pt
  obtain ⟨L_hi, hL_hi⟩ :=
    Filter.eventually_atTop.1 (Real.tendsto_sigmoid_atTop.eventually (lt_mem_nhds hγ.2))
  let b : ℝ := L_hi + |α₁| * Real.log 2
  have hb_pt : ∀ y : ℝ, γ ≤ symGaussMissingProb δ σSq b α₁ y := fun y ↦ by
    rw [symGaussMissingProb_def]
    have hbe_nn : 0 ≤ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) :=
      Real.binEntropy_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    have hbe_le : Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) ≤ Real.log 2 :=
      Real.binEntropy_le_log_two
    have harg : L_hi ≤ b + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))) := by
      dsimp only [b]
      nlinarith [neg_abs_le α₁, mul_le_mul_of_nonneg_left hbe_le (abs_nonneg α₁)]
    exact (hL_hi _ harg).le
  have hb : γ ≤ symGaussExpectedMissingRate δ σSq b α₁ := by
    rw [symGaussExpectedMissingRate_def]
    have hc : ∫ _y, γ ∂(symGaussMixLaw δ σSq) = γ := by simp [measureReal_def, measure_univ]
    rw [← hc]
    exact integral_mono (integrable_const _) (hint b) hb_pt
  exact intermediate_value_univ₂ (continuous_symGaussExpectedMissingRate δ σSq α₁)
    continuous_const ha hb

end SymmetricFisherInfo

end Papers.arxiv_2608_23960
