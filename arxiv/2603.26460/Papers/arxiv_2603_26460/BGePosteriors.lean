module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26460.Model
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact BGe Marginal Likelihoods, Posteriors, and Score Equivalence (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the conjugate BGe-type
hierarchical priors, exact closed-form observational and mixed-data marginal likelihoods and
posteriors, and the Markov score-equivalence simplification from Valentinian Lungu, Anish Dhir,
Mark van der Wilk, and Ioannis Kontoyiannis, *The relative value of interventional and
observational samples in Bayesian Causal Linear Gaussian Models* (`arXiv:2603.26460`).

## Main declarations

- **Hierarchical BGe-type priors (Eq. (11), `uai2026-template.tex:363`)**:
  `bgePrior12`, `bgePrior3`, nonnegativity/positivity lemmas, and unit integral normalization
  (`bgePrior12_S1_integral_eq_one`, `bgePrior12_S2_integral_eq_one`, `bgePrior3_integral_eq_one`).
- **Shifted sufficient statistics & determinant positivity**:
  `suffS1Xlam`, `suffS2Xlam`, `suffS1Xbeta`, `suffS2Xbeta`, positivity lemmas, and strict
  positivity of the quadratic determinants (`suffS1Xbeta_mul_suffS2Xlam_sub_sq_pos`,
  `suffS1Xlam_mul_suffS2Xbeta_sub_sq_pos`, `suffS1Xbeta_add_mul_suffS2Xlam_add_sub_sq_pos`,
  `suffS1Xbeta_mul_suffS2Xbeta_sub_sq_pos`).
- **Exact mixed-data BGe marginal likelihoods and posterior (Theorem G.2)**:
  `bgeMixWeight`, `bge_mixMarginalLik_S1`, `bge_mixMarginalLik_S2`, `bge_mixMarginalLik_S3`,
  `bge_mixMarginalLik_eq`, `bge_mixPosterior`, `bge_mixPosterior_pos`,
  `bge_mixPosterior_sum_eq_one`.
- **Exact observational BGe marginal likelihoods and posterior (Theorem G.1)**:
  `bgeObsWeight`, `bge_obsMarginalLik_S1`, `bge_obsMarginalLik_S2`, `bge_obsMarginalLik_S3`,
  `bge_obsMarginalLik_eq`, `bge_obsPosterior`, `bge_obsPosterior_pos`,
  `bge_obsPosterior_sum_eq_one`.
- **BGe score equivalence (Section 5.2.1, Remark 7)**:
  `suffS1Xlam_eq_suffS1Xbeta`, `suffS2Xlam_eq_suffS2Xbeta`, `bge_obsMarginalLik_S1_eq_S2`,
  `bge_obsPosterior_S1_eq_S2`, `bge_obsPosterior_scoreEquiv`, `bge_obsPosterior_scoreEquiv_unit`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Section 5.2 (Eq. (11), `uai2026-template.tex:363`): `bgePrior12`, `bgePrior3`.
- Section 5.2.1 Remark 7 (Eq. (12), `uai2026-template.tex:375–382`): `suffS1Xlam_eq_suffS1Xbeta`,
  `suffS2Xlam_eq_suffS2Xbeta`, `bge_obsPosterior_S1_eq_S2`, `bge_obsPosterior_scoreEquiv`,
  `bge_obsPosterior_scoreEquiv_unit`.
- Appendix G, Theorem G.1 (`uai2026-template.tex:1119–1135`): `bge_obsMarginalLik_S1`,
  `bge_obsMarginalLik_S2`, `bge_obsMarginalLik_S3`, `bge_obsPosterior`.
- Appendix G, Theorem G.2 (`uai2026-template.tex:1162–1173`): `bge_mixMarginalLik_S1`,
  `bge_mixMarginalLik_S2`, `bge_mixMarginalLik_S3`, `bge_mixPosterior`.

## Formalization Notes

- In Theorem G.1 (`uai2026-template.tex:1124–1125`), the statement prints $\sqrt{\eta}$ in place
  of $\sqrt{\lambda}$ in the first two components (the Appendix G proof uses $\sqrt{\lambda}$) and
  omits the normalizing factor $1/c$ from the posterior vector.
- In Remark 7 (`uai2026-template.tex:375–382`), the hyperparameter condition is written as
  $2\beta = \lambda$ rather than $2\beta\lambda = 1$ (which coincide when
  $\lambda = 1, \beta = 1/2$), and Eq. (12) omits $\sqrt{\lambda}$ on the third component (which
  equals $1$ when $\lambda = 1$).
- In Theorem G.2 (`uai2026-template.tex:1167–1169`), the statement prints $\sqrt{\eta}$ in place
  of $\sqrt{\lambda}$ and $\pi^{n + (m+1)/2}$ in place of $\pi^{n + m/2}$ in all three denominators.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_26460

/-! ### 1. BGe-type Hierarchical Priors and Shifted Sufficient Statistics -/

/-- BGe-type conjugate prior density $\pi(\theta \mid S)$ for the connected structures `S1` and
`S2`, where $\tau_j^2 \sim \mathrm{IG}(\alpha_{i,j}, \beta)$ independently and
$w \mid (\tau_1^2, \tau_2^2) \sim N(0, \lambda \tau_i^2)$ on the child noise variance; returns
`0` on `S3`. -/
def bgePrior12 (α₁ α₂ α₃ α₄ β lam : ℝ) : CausalStructure → ℝ × ℝ × ℝ → ℝ
  | .S1, θ =>
      gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.1)) θ.1 *
        inverseGammaPDFReal α₁ β θ.2.1 * inverseGammaPDFReal α₂ β θ.2.2
  | .S2, θ =>
      gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.2)) θ.1 *
        inverseGammaPDFReal α₃ β θ.2.1 * inverseGammaPDFReal α₄ β θ.2.2
  | .S3, _ => 0

/-- Definitional unfolding of `bgePrior12`. -/
theorem bgePrior12_def (α₁ α₂ α₃ α₄ β lam : ℝ) (S : CausalStructure) (θ : ℝ × ℝ × ℝ) :
    bgePrior12 α₁ α₂ α₃ α₄ β lam S θ = match S with
      | .S1 => gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.1)) θ.1 *
          inverseGammaPDFReal α₁ β θ.2.1 * inverseGammaPDFReal α₂ β θ.2.2
      | .S2 => gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.2)) θ.1 *
          inverseGammaPDFReal α₃ β θ.2.1 * inverseGammaPDFReal α₄ β θ.2.2
      | .S3 => 0 := by cases S <;> rfl

@[simp]
theorem bgePrior12_S1 (α₁ α₂ α₃ α₄ β lam : ℝ) (θ : ℝ × ℝ × ℝ) :
    bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 θ =
      gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.1)) θ.1 *
        inverseGammaPDFReal α₁ β θ.2.1 * inverseGammaPDFReal α₂ β θ.2.2 := by rfl

@[simp]
theorem bgePrior12_S2 (α₁ α₂ α₃ α₄ β lam : ℝ) (θ : ℝ × ℝ × ℝ) :
    bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 θ =
      gaussianPDFReal 0 (Real.toNNReal (lam * θ.2.2)) θ.1 *
        inverseGammaPDFReal α₃ β θ.2.1 * inverseGammaPDFReal α₄ β θ.2.2 := by rfl

@[simp]
theorem bgePrior12_S3 (α₁ α₂ α₃ α₄ β lam : ℝ) (θ : ℝ × ℝ × ℝ) :
    bgePrior12 α₁ α₂ α₃ α₄ β lam .S3 θ = 0 := by rfl

theorem bgePrior12_nonneg (α₁ α₂ α₃ α₄ β lam : ℝ) (S : CausalStructure) (θ : ℝ × ℝ × ℝ) :
    0 ≤ bgePrior12 α₁ α₂ α₃ α₄ β lam S θ := by
  cases S
  · exact mul_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (inverseGammaPDFReal_nonneg _ _ _))
      (inverseGammaPDFReal_nonneg _ _ _)
  · exact mul_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (inverseGammaPDFReal_nonneg _ _ _))
      (inverseGammaPDFReal_nonneg _ _ _)
  · exact le_rfl

theorem bgePrior12_pos_S1 {α₁ α₂ β lam : ℝ} (α₃ α₄ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hlam : 0 < lam)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ paramDomain3Prod) :
    0 < bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 θ := by
  rw [mem_paramDomain3Prod] at hθ
  rcases hθ with ⟨h1, h2⟩
  simp only [bgePrior12_S1, inverseGammaPDFReal_of_pos hα₁ hβ h1,
    inverseGammaPDFReal_of_pos hα₂ hβ h2]
  have hG1 := Real.Gamma_pos_of_pos hα₁
  have hG2 := Real.Gamma_pos_of_pos hα₂
  have hgp := gaussianPDFReal_pos 0 (Real.toNNReal (lam * θ.2.1)) θ.1
    (Real.toNNReal_pos.mpr (mul_pos hlam h1)).ne'
  positivity

theorem bgePrior12_pos_S2 {α₃ α₄ β lam : ℝ} (α₁ α₂ : ℝ)
    (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hβ : 0 < β) (hlam : 0 < lam)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ paramDomain3Prod) :
    0 < bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 θ := by
  rw [mem_paramDomain3Prod] at hθ
  rcases hθ with ⟨h1, h2⟩
  simp only [bgePrior12_S2, inverseGammaPDFReal_of_pos hα₃ hβ h1,
    inverseGammaPDFReal_of_pos hα₄ hβ h2]
  have hG3 := Real.Gamma_pos_of_pos hα₃
  have hG4 := Real.Gamma_pos_of_pos hα₄
  have hgp := gaussianPDFReal_pos 0 (Real.toNNReal (lam * θ.2.2)) θ.1
    (Real.toNNReal_pos.mpr (mul_pos hlam h2)).ne'
  positivity

/-- BGe-type independent Inverse-Gamma prior density $\pi(\tau_1^2, \tau_2^2 \mid S^3)$ for the
empty structure `S3`. -/
def bgePrior3 (α₅ α₆ β : ℝ) (θ : ℝ × ℝ) : ℝ :=
  inverseGammaPDFReal α₅ β θ.1 * inverseGammaPDFReal α₆ β θ.2

theorem bgePrior3_def (α₅ α₆ β : ℝ) (θ : ℝ × ℝ) :
    bgePrior3 α₅ α₆ β θ = inverseGammaPDFReal α₅ β θ.1 * inverseGammaPDFReal α₆ β θ.2 := by rfl

theorem bgePrior3_nonneg (α₅ α₆ β : ℝ) (θ : ℝ × ℝ) : 0 ≤ bgePrior3 α₅ α₆ β θ :=
  mul_nonneg (inverseGammaPDFReal_nonneg _ _ _) (inverseGammaPDFReal_nonneg _ _ _)

theorem bgePrior3_pos {α₅ α₆ β : ℝ} (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β)
    {θ : ℝ × ℝ} (hθ : θ ∈ paramDomain2Prod) :
    0 < bgePrior3 α₅ α₆ β θ := by
  rw [mem_paramDomain2Prod] at hθ
  rcases hθ with ⟨h1, h2⟩
  simp only [bgePrior3_def, inverseGammaPDFReal_of_pos hα₅ hβ h1,
    inverseGammaPDFReal_of_pos hα₆ hβ h2]
  have hG5 := Real.Gamma_pos_of_pos hα₅
  have hG6 := Real.Gamma_pos_of_pos hα₆
  positivity

/-- Prior-shifted first observational sufficient statistic $S_1^{X\lambda} = S_1^X + 1/\lambda$. -/
def suffS1Xlam (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (lam : ℝ) : ℝ :=
  suffS1X x n + 1 / lam

/-- Prior-shifted second observational sufficient statistic $S_2^{X\lambda} = S_2^X + 1/\lambda$.
-/
def suffS2Xlam (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (lam : ℝ) : ℝ :=
  suffS2X x n + 1 / lam

/-- Prior-shifted first observational sufficient statistic $S_1^{X\beta} = S_1^X + 2\beta$. -/
def suffS1Xbeta (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (β : ℝ) : ℝ :=
  suffS1X x n + 2 * β

/-- Prior-shifted second observational sufficient statistic $S_2^{X\beta} = S_2^X + 2\beta$. -/
def suffS2Xbeta (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (β : ℝ) : ℝ :=
  suffS2X x n + 2 * β

theorem suffS1Xlam_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (lam : ℝ) :
    suffS1Xlam x n lam = suffS1X x n + 1 / lam := by rfl

theorem suffS2Xlam_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (lam : ℝ) :
    suffS2Xlam x n lam = suffS2X x n + 1 / lam := by rfl

theorem suffS1Xbeta_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (β : ℝ) :
    suffS1Xbeta x n β = suffS1X x n + 2 * β := by rfl

theorem suffS2Xbeta_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (β : ℝ) :
    suffS2Xbeta x n β = suffS2X x n + 2 * β := by rfl

theorem suffS1Xlam_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < suffS1Xlam x n lam := by
  rw [suffS1Xlam_def]; have h1 := suffS1X_nonneg x n; positivity

theorem suffS2Xlam_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < suffS2Xlam x n lam := by
  rw [suffS2Xlam_def]; have h2 := suffS2X_nonneg x n; positivity

theorem suffS1Xbeta_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < suffS1Xbeta x n β := by
  rw [suffS1Xbeta_def]; have h1 := suffS1X_nonneg x n; positivity

theorem suffS2Xbeta_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < suffS2Xbeta x n β := by
  rw [suffS2Xbeta_def]; have h2 := suffS2X_nonneg x n; positivity

/-- Strict positivity of the regularized observational Gram determinant
$S_1^{X\beta} S_2^{X\lambda} - (S_{12}^X)^2$ for $\beta, \lambda > 0$. -/
theorem suffS1Xbeta_mul_suffS2Xlam_sub_sq_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    0 < suffS1Xbeta x n β * suffS2Xlam x n lam - (suffS12X x n) ^ 2 := by
  rw [suffS1Xbeta_def, suffS2Xlam_def]
  have hcs := suffS12X_sq_le x n
  have h1 := suffS1X_nonneg x n
  have h2 := suffS2X_nonneg x n
  have hcross : 0 < 2 * β * suffS2X x n + suffS1X x n * (1 / lam) + 2 * β * (1 / lam) := by
    positivity
  linarith

/-- Strict positivity of the regularized observational Gram determinant
$S_1^{X\lambda} S_2^{X\beta} - (S_{12}^X)^2$ for $\beta, \lambda > 0$. -/
theorem suffS1Xlam_mul_suffS2Xbeta_sub_sq_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    0 < suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2 := by
  rw [suffS1Xlam_def, suffS2Xbeta_def]
  have hcs := suffS12X_sq_le x n
  have h1 := suffS1X_nonneg x n
  have h2 := suffS2X_nonneg x n
  have hcross : 0 < 2 * β * suffS1X x n + suffS2X x n * (1 / lam) + 2 * β * (1 / lam) := by
    positivity
  linarith

/-- Strict positivity of the regularized mixed-data Gram determinant
$(S_1^{X\beta} + S_1^Y)(S_2^{X\lambda} + S_2^Y) - (S_{12}^X + S_{12}^Y)^2$ for
$\beta, \lambda > 0$. -/
theorem suffS1Xbeta_add_mul_suffS2Xlam_add_sub_sq_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    0 < (suffS1Xbeta x n β + suffS1Y y₁ m) * (suffS2Xlam x n lam + suffS2Y y m) -
      (suffS12X x n + suffS12Y y₁ y m) ^ 2 := by
  rw [suffS1Xbeta_def, suffS2Xlam_def]
  have hcs := suffS12_add_sq_le x n y₁ y m
  have h1 : 0 ≤ suffS1X x n + suffS1Y y₁ m := add_nonneg (suffS1X_nonneg x n) (suffS1Y_nonneg y₁ m)
  have h2 : 0 ≤ suffS2X x n + suffS2Y y m := add_nonneg (suffS2X_nonneg x n) (suffS2Y_nonneg y m)
  have hcross : 0 < 2 * β * (suffS2X x n + suffS2Y y m) +
      (suffS1X x n + suffS1Y y₁ m) * (1 / lam) + 2 * β * (1 / lam) := by positivity
  linarith

/-- Strict positivity of the symmetric $\beta$-regularized Gram determinant
$S_1^{X\beta} S_2^{X\beta} - (S_{12}^X)^2$ for $\beta > 0$. -/
theorem suffS1Xbeta_mul_suffS2Xbeta_sub_sq_pos (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {β : ℝ} (hβ : 0 < β) :
    0 < suffS1Xbeta x n β * suffS2Xbeta x n β - (suffS12X x n) ^ 2 := by
  rw [suffS1Xbeta_def, suffS2Xbeta_def]
  have hcs := suffS12X_sq_le x n
  have h1 := suffS1X_nonneg x n
  have h2 := suffS2X_nonneg x n
  have hcross : 0 < 2 * β * suffS2X x n + 2 * β * suffS1X x n + 4 * β ^ 2 := by positivity
  linarith

/-! ### 2. Product-Integration Helpers for Gaussian–Inverse-Gamma Densities -/

private lemma paramDomain2Prod_eq_Ioi_prod_Ioi :
    paramDomain2Prod = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext θ; simp [mem_paramDomain2Prod]

private lemma paramDomain3Prod_eq_univ_prod_Ioi :
    paramDomain3Prod = (univ : Set ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  ext θ; simp [mem_paramDomain3Prod]

private lemma integral_Ioi_inverseGammaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ τ in Ioi (0 : ℝ), inverseGammaPDFReal a b τ = 1 := by
  have hcompl : ∀ τ ∉ Ioi (0 : ℝ), inverseGammaPDFReal a b τ = 0 := fun τ hτ ↦
    inverseGammaPDFReal_of_nonpos (not_lt.mp (by simpa using hτ)) a b
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_inverseGammaPDFReal_eq_one ha hb]

private lemma integrable_inverseGammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (inverseGammaPDFReal a b) :=
  Integrable.of_integral_ne_zero
    (by rw [integral_inverseGammaPDFReal_eq_one ha hb]; exact one_ne_zero)

private lemma integral_prod_inverseGammaPDFReal_eq_one {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∫ θ in paramDomain2Prod,
      inverseGammaPDFReal a₁ b₁ θ.1 * inverseGammaPDFReal a₂ b₂ θ.2 = 1 := by
  rw [paramDomain2Prod_eq_Ioi_prod_Ioi, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (inverseGammaPDFReal a₁ b₁) (inverseGammaPDFReal a₂ b₂),
    integral_Ioi_inverseGammaPDFReal_eq_one ha₁ hb₁,
    integral_Ioi_inverseGammaPDFReal_eq_one ha₂ hb₂, mul_one]

private lemma integral_prod3_gaussian_inverseGamma_eq_one
    {μ a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    {v : ℝ × ℝ → ℝ} (hv_meas : Measurable v) (hv_pos : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), 0 < v p) :
    ∫ θ in paramDomain3Prod,
      gaussianPDFReal μ (Real.toNNReal (v θ.2)) θ.1 *
        inverseGammaPDFReal a₁ b₁ θ.2.1 * inverseGammaPDFReal a₂ b₂ θ.2.2 = 1 := by
  let h : ℝ × (ℝ × ℝ) → ℝ := fun θ ↦
    gaussianPDFReal μ (Real.toNNReal (v θ.2)) θ.1 *
      inverseGammaPDFReal a₁ b₁ θ.2.1 * inverseGammaPDFReal a₂ b₂ θ.2.2
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
  have hmeas : Measurable h := by
    have hv' : Measurable fun θ : ℝ × (ℝ × ℝ) ↦ Real.toNNReal (v θ.2) :=
      continuous_real_toNNReal.measurable.comp (hv_meas.comp measurable_snd)
    have hg : Measurable fun θ : ℝ × (ℝ × ℝ) ↦
        gaussianPDFReal μ (Real.toNNReal (v θ.2)) θ.1 :=
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk (hv'.prodMk measurable_fst))
    exact (hg.mul ((measurable_inverseGammaPDFReal a₁ b₁).comp
      (measurable_fst.comp measurable_snd))).mul
      ((measurable_inverseGammaPDFReal a₂ b₂).comp (measurable_snd.comp measurable_snd))
  have hnn : ∀ θ, 0 ≤ h θ := fun θ ↦
    mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (inverseGammaPDFReal_nonneg _ _ _))
      (inverseGammaPDFReal_nonneg _ _ _)
  have hint_w : ∀ p : ℝ × ℝ, Integrable (fun w ↦ h (w, p)) volume := fun p ↦ by
    have hfun : (fun w ↦ h (w, p)) = fun w ↦
        (inverseGammaPDFReal a₁ b₁ p.1 * inverseGammaPDFReal a₂ b₂ p.2) *
          gaussianPDFReal μ (Real.toNNReal (v p)) w := by
      ext w; simp only [h]; ring
    rw [hfun]
    exact (integrable_gaussianPDFReal μ (Real.toNNReal (v p))).const_mul _
  have hinner : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫ w, h (w, p) = inverseGammaPDFReal a₁ b₁ p.1 * inverseGammaPDFReal a₂ b₂ p.2 := fun p hp ↦ by
    have hfun : (fun w ↦ h (w, p)) = fun w ↦
        gaussianPDFReal μ (Real.toNNReal (v p)) w *
          (inverseGammaPDFReal a₁ b₁ p.1 * inverseGammaPDFReal a₂ b₂ p.2) := by
      ext w; simp only [h]; ring
    rw [hfun, integral_mul_const,
      integral_gaussianPDFReal_eq_one μ (Real.toNNReal_pos.mpr (hv_pos p hp)).ne', one_mul]
  have hint_outer : Integrable
      (fun p ↦ ∫ w, ‖h (w, p)‖) ν := by
    have hig : Integrable
        (fun p : ℝ × ℝ ↦ inverseGammaPDFReal a₁ b₁ p.1 * inverseGammaPDFReal a₂ b₂ p.2) ν :=
      ((integrable_inverseGammaPDFReal ha₁ hb₁).mul_prod
        (integrable_inverseGammaPDFReal ha₂ hb₂)).restrict
    refine hig.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    simp_rw [Real.norm_of_nonneg (hnn _), hinner p hp]
  have hint_prod : Integrable h (volume.prod ν) :=
    (MeasureTheory.integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all ν hint_w, hint_outer⟩
  calc
    ∫ θ in paramDomain3Prod, h θ
        = ∫ θ, h θ ∂(volume.prod ν) := by
          rw [paramDomain3Prod_eq_univ_prod_Ioi, Measure.volume_eq_prod, ← Measure.prod_restrict,
            Measure.restrict_univ]
    _ = ∫ p, (∫ w, h (w, p)) ∂ν := MeasureTheory.integral_prod_symm h hint_prod
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          inverseGammaPDFReal a₁ b₁ p.1 * inverseGammaPDFReal a₂ b₂ p.2 :=
          setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hinner
    _ = 1 := by
          rw [← paramDomain2Prod_eq_Ioi_prod_Ioi]
          exact integral_prod_inverseGammaPDFReal_eq_one ha₁ hb₁ ha₂ hb₂

/-- The BGe prior under `S1` integrates to `1` over `paramDomain3Prod`. -/
theorem bgePrior12_S1_integral_eq_one {α₁ α₂ α₃ α₄ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ θ in paramDomain3Prod, bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 θ = 1 := by
  simp only [bgePrior12_S1]
  exact integral_prod3_gaussian_inverseGamma_eq_one hα₁ hβ hα₂ hβ
    (measurable_const.mul measurable_fst) fun p hp ↦ mul_pos hlam hp.1

/-- The BGe prior under `S2` integrates to `1` over `paramDomain3Prod`. -/
theorem bgePrior12_S2_integral_eq_one {α₁ α₂ α₃ α₄ β lam : ℝ}
    (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ θ in paramDomain3Prod, bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 θ = 1 := by
  simp only [bgePrior12_S2]
  exact integral_prod3_gaussian_inverseGamma_eq_one hα₃ hβ hα₄ hβ
    (measurable_const.mul measurable_snd) fun p hp ↦ mul_pos hlam hp.2

/-- The BGe prior under `S3` integrates to `1` over `paramDomain2Prod`. -/
theorem bgePrior3_integral_eq_one {α₅ α₆ β : ℝ} (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) :
    ∫ θ in paramDomain2Prod, bgePrior3 α₅ α₆ β θ = 1 := by
  simp only [bgePrior3_def]
  exact integral_prod_inverseGammaPDFReal_eq_one hα₅ hβ hα₆ hβ

/-! ### 3. Exact Mixed-Data and Observational BGe Marginal Likelihoods and Posteriors -/

/-- Closed-form unnormalized BGe mixed-data marginal likelihood weight for each causal structure.
-/
def bgeMixWeight (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    CausalStructure → ℝ
  | .S1 =>
      let A := suffS2Xlam x n lam + suffS2Y y m
      let C := suffS1Xbeta x n β + suffS1Y y₁ m
      let Δ := C * A - (suffS12X x n + suffS12Y y₁ y m) ^ 2
      ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) *
          Real.Gamma (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₁ * Real.Gamma α₂) *
        (A ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) / (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
        (1 / Δ ^ (α₁ + ((n : ℝ) + (m : ℝ)) / 2))
  | .S2 =>
      let A := suffS1Xlam x n lam
      let C := suffS2Xbeta x n β
      let Δ := A * C - (suffS12X x n) ^ 2
      ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₄ + (n : ℝ) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₃ * Real.Gamma α₄) *
        (A ^ (α₄ + ((n : ℝ) - 1) / 2) /
          (suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₃ + ((n : ℝ) + (m : ℝ)) / 2)) *
        (1 / Δ ^ (α₄ + (n : ℝ) / 2))
  | .S3 =>
      ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₆ + (n : ℝ) / 2)) /
        (π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₅ * Real.Gamma α₆) *
        (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2)))

theorem bgeMixWeight_def (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) :
    bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m S = match S with
      | .S1 =>
          ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) *
              Real.Gamma (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) /
            (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₁ * Real.Gamma α₂) *
            ((suffS2Xlam x n lam + suffS2Y y m) ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) /
              (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
            (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) * (suffS2Xlam x n lam + suffS2Y y m) -
              (suffS12X x n + suffS12Y y₁ y m) ^ 2) ^ (α₁ + ((n : ℝ) + (m : ℝ)) / 2))
      | .S2 =>
          ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + ((n : ℝ) + (m : ℝ)) / 2) *
              Real.Gamma (α₄ + (n : ℝ) / 2)) /
            (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₃ * Real.Gamma α₄) *
            ((suffS1Xlam x n lam) ^ (α₄ + ((n : ℝ) - 1) / 2) /
              (suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₃ + ((n : ℝ) + (m : ℝ)) / 2)) *
            (1 / (suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
              (α₄ + (n : ℝ) / 2))
      | .S3 =>
          ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
              Real.Gamma (α₆ + (n : ℝ) / 2)) /
            (π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₅ * Real.Gamma α₆) *
            (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
              (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2))) := by
  cases S <;> rfl

@[simp]
theorem bgeMixWeight_S1 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S1 =
      ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) *
          Real.Gamma (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₁ * Real.Gamma α₂) *
        ((suffS2Xlam x n lam + suffS2Y y m) ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) /
          (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
        (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) * (suffS2Xlam x n lam + suffS2Y y m) -
          (suffS12X x n + suffS12Y y₁ y m) ^ 2) ^ (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) := by rfl

@[simp]
theorem bgeMixWeight_S2 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S2 =
      ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₄ + (n : ℝ) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₃ * Real.Gamma α₄) *
        ((suffS1Xlam x n lam) ^ (α₄ + ((n : ℝ) - 1) / 2) /
          (suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₃ + ((n : ℝ) + (m : ℝ)) / 2)) *
        (1 / (suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
          (α₄ + (n : ℝ) / 2)) := by rfl

@[simp]
theorem bgeMixWeight_S3 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S3 =
      ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₆ + (n : ℝ) / 2)) /
        (π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₅ * Real.Gamma α₆) *
        (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2))) := by rfl

theorem bgeMixWeight_pos {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) :
    0 < bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m S := by
  have h1x := suffS1Xlam_pos x n hlam
  have h2x := suffS2Xlam_pos x n hlam
  have h1b := suffS1Xbeta_pos x n hβ
  have h2b := suffS2Xbeta_pos x n hβ
  have h1y := suffS1Y_nonneg y₁ m
  have h2y := suffS2Y_nonneg y m
  have hdet1 := suffS1Xbeta_add_mul_suffS2Xlam_add_sub_sq_pos x n y₁ y m hβ hlam
  have hdet2 := suffS1Xlam_mul_suffS2Xbeta_sub_sq_pos x n hβ hlam
  cases S
  · simp only [bgeMixWeight_S1]
    have hG1 := Real.Gamma_pos_of_pos hα₁
    have hG2 := Real.Gamma_pos_of_pos hα₂
    have hG1' := Real.Gamma_pos_of_pos (by positivity : 0 < α₁ + ((n : ℝ) + (m : ℝ)) / 2)
    have hG2' := Real.Gamma_pos_of_pos (by positivity : 0 < α₂ + (n : ℝ) / 2)
    positivity
  · simp only [bgeMixWeight_S2]
    have hG3 := Real.Gamma_pos_of_pos hα₃
    have hG4 := Real.Gamma_pos_of_pos hα₄
    have hG3' := Real.Gamma_pos_of_pos (by positivity : 0 < α₃ + ((n : ℝ) + (m : ℝ)) / 2)
    have hG4' := Real.Gamma_pos_of_pos (by positivity : 0 < α₄ + (n : ℝ) / 2)
    positivity
  · simp only [bgeMixWeight_S3]
    have hG5 := Real.Gamma_pos_of_pos hα₅
    have hG6 := Real.Gamma_pos_of_pos hα₆
    have hG5' := Real.Gamma_pos_of_pos (by positivity : 0 < α₅ + ((n : ℝ) + (m : ℝ)) / 2)
    have hG6' := Real.Gamma_pos_of_pos (by positivity : 0 < α₆ + (n : ℝ) / 2)
    positivity

/-- Closed-form unnormalized BGe observational marginal likelihood weight for each causal
structure. -/
def bgeObsWeight (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) : ℝ :=
  bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n (fun _ ↦ 0) 0 0 S

theorem bgeObsWeight_def (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n S =
      bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n (fun _ ↦ 0) 0 0 S := by rfl

@[simp]
theorem bgeObsWeight_S1 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S1 =
      ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) * Real.Gamma (α₁ + (n : ℝ) / 2)) /
        (√lam * π ^ n * Real.Gamma α₁ * Real.Gamma α₂) *
        ((suffS2Xlam x n lam) ^ (α₁ + ((n : ℝ) - 1) / 2) /
          (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
        (1 / (suffS1Xbeta x n β * suffS2Xlam x n lam - (suffS12X x n) ^ 2) ^
          (α₁ + (n : ℝ) / 2)) := by
  rw [bgeObsWeight_def, bgeMixWeight_S1]
  simp [suffS1Y_def, suffS2Y_def, suffS12Y_def, Real.rpow_natCast]

@[simp]
theorem bgeObsWeight_S2 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S2 =
      ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + (n : ℝ) / 2) * Real.Gamma (α₄ + (n : ℝ) / 2)) /
        (√lam * π ^ n * Real.Gamma α₃ * Real.Gamma α₄) *
        ((suffS1Xlam x n lam) ^ (α₄ + ((n : ℝ) - 1) / 2) /
          (suffS1Xbeta x n β) ^ (α₃ + (n : ℝ) / 2)) *
        (1 / (suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
          (α₄ + (n : ℝ) / 2)) := by
  rw [bgeObsWeight_def, bgeMixWeight_S2]
  simp [suffS1Y_def, Real.rpow_natCast]

@[simp]
theorem bgeObsWeight_S3 (α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S3 =
      ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + (n : ℝ) / 2) * Real.Gamma (α₆ + (n : ℝ) / 2)) /
        (π ^ n * Real.Gamma α₅ * Real.Gamma α₆) *
        (1 / ((suffS1Xbeta x n β) ^ (α₅ + (n : ℝ) / 2) *
          (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2))) := by
  rw [bgeObsWeight_def, bgeMixWeight_S3]
  simp [suffS1Y_def, Real.rpow_natCast]

theorem bgeObsWeight_pos {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    0 < bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n S :=
  bgeMixWeight_pos hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n (fun _ ↦ 0) 0 0 S

private lemma exp_neg_mul_log_eq_rpow {a b : ℝ} (hb : 0 < b) :
    Real.exp (-a * Real.log b) = b ^ (-a) := by
  rw [Real.rpow_def_of_pos hb, mul_comm]

private lemma exp_neg_half_mul_log_two_pi (nm : ℝ) :
    Real.exp (-nm * Real.log (2 * π)) = 2 ^ (-nm) * π ^ (-nm) := by
  rw [exp_neg_mul_log_eq_rpow (by positivity : (0 : ℝ) < 2 * π),
    Real.mul_rpow (by positivity) (by positivity)]

private lemma inv_sqrt_two_pi_mul (c : ℝ) :
    (√(2 * π * c))⁻¹ = (√(2 * π))⁻¹ * (√c)⁻¹ := by
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) c, mul_inv]

private lemma exp_mixLogLik_S1_eq (w : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    Real.exp (mixLogLik .S1 w τ₁ τ₂ y x n y₁ m) =
      2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
        τ₁ ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * τ₂ ^ (-((n : ℝ) / 2)) *
        Real.exp (-((suffS1X x n + suffS1Y y₁ m - 2 * w * (suffS12X x n + suffS12Y y₁ y m) +
            w ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * τ₁))) *
        Real.exp (-(suffS2X x n / (2 * τ₂))) := by
  have hdecomp : mixLogLik .S1 w τ₁ τ₂ y x n y₁ m =
      (-((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π)) +
        (-(((n : ℝ) + (m : ℝ)) / 2) * Real.log τ₁) +
        (-((n : ℝ) / 2) * Real.log τ₂) +
        (-((suffS1X x n + suffS1Y y₁ m - 2 * w * (suffS12X x n + suffS12Y y₁ y m) +
          w ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * τ₁))) +
        (-(suffS2X x n / (2 * τ₂))) := by
    rw [mixLogLik_S1_eq w hτ₁ hτ₂ y x n y₁ m]; ring
  rw [hdecomp, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    exp_neg_half_mul_log_two_pi ((n : ℝ) + (m : ℝ) / 2),
    exp_neg_mul_log_eq_rpow hτ₁, exp_neg_mul_log_eq_rpow hτ₂]

private lemma exp_mixLogLik_S2_eq (w : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    Real.exp (mixLogLik .S2 w τ₁ τ₂ y x n y₁ m) =
      2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
        τ₁ ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * τ₂ ^ (-((n : ℝ) / 2)) *
        Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * τ₁))) *
        Real.exp (-((suffS2X x n - 2 * w * suffS12X x n + w ^ 2 * suffS1X x n) / (2 * τ₂))) := by
  have hdecomp : mixLogLik .S2 w τ₁ τ₂ y x n y₁ m =
      (-((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π)) +
        (-(((n : ℝ) + (m : ℝ)) / 2) * Real.log τ₁) +
        (-((n : ℝ) / 2) * Real.log τ₂) +
        (-((suffS1X x n + suffS1Y y₁ m) / (2 * τ₁))) +
        (-((suffS2X x n - 2 * w * suffS12X x n + w ^ 2 * suffS1X x n) / (2 * τ₂))) := by
    rw [mixLogLik_S2_eq w hτ₁ hτ₂ y x n y₁ m]; ring
  rw [hdecomp, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    exp_neg_half_mul_log_two_pi ((n : ℝ) + (m : ℝ) / 2),
    exp_neg_mul_log_eq_rpow hτ₁, exp_neg_mul_log_eq_rpow hτ₂]

/-- Exact closed-form mixed-data BGe marginal likelihood under `S1` (with $\sqrt{\lambda}$ and
$\pi^{n + m/2}$, where the source statement prints $\sqrt{\eta}$ and $\pi^{n + (m+1)/2}$). -/
theorem bge_mixMarginalLik_S1 {α₁ α₂ β lam : ℝ} (α₃ α₄ α₅ α₆ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    mixMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m .S1 =
      ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) *
          Real.Gamma (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₁ * Real.Gamma α₂) *
        ((suffS2Xlam x n lam + suffS2Y y m) ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) /
          (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
        (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) * (suffS2Xlam x n lam + suffS2Y y m) -
          (suffS12X x n + suffS12Y y₁ y m) ^ 2) ^ (α₁ + ((n : ℝ) + (m : ℝ)) / 2)) := by
  set A := suffS2Xlam x n lam + suffS2Y y m
  set B := suffS12X x n + suffS12Y y₁ y m
  set C := suffS1Xbeta x n β + suffS1Y y₁ m
  set Δ := C * A - B ^ 2
  set a₁ := α₁ + ((n : ℝ) + (m : ℝ)) / 2
  set b₁ := Δ / (2 * A)
  set a₂ := α₂ + (n : ℝ) / 2
  set b₂ := suffS2Xbeta x n β / 2
  have hA : 0 < A := by
    have h2 := suffS2Xlam_pos x n hlam; have h2y := suffS2Y_nonneg y m; positivity
  have hΔ : 0 < Δ := suffS1Xbeta_add_mul_suffS2Xlam_add_sub_sq_pos x n y₁ y m hβ hlam
  have h2b : 0 < suffS2Xbeta x n β := suffS2Xbeta_pos x n hβ
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  set K := ((2 * β) ^ (α₁ + α₂) * Real.Gamma a₂ * Real.Gamma a₁) /
      (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₁ * Real.Gamma α₂) *
      (A ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) / (suffS2Xbeta x n β) ^ a₂) * (1 / Δ ^ a₁)
  have hcongr : ∀ θ ∈ paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S1 θ.1 θ.2.1 y (y₁ j)) *
        bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 θ =
      K * (gaussianPDFReal (B / A) (Real.toNNReal (θ.2.1 / A)) θ.1 *
        inverseGammaPDFReal a₁ b₁ θ.2.1 * inverseGammaPDFReal a₂ b₂ θ.2.2) := by
    intro θ hθ
    rw [mem_paramDomain3Prod] at hθ
    rcases hθ with ⟨hτ₁, hτ₂⟩
    rw [← exp_mixLogLik_eq_prod .S1 θ.1 hτ₁ hτ₂ y x n y₁ m,
      exp_mixLogLik_S1_eq θ.1 hτ₁ hτ₂ y x n y₁ m, bgePrior12_S1]
    simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (mul_pos hlam hτ₁).le,
      Real.coe_toNNReal _ (div_pos hτ₁ hA).le,
      inverseGammaPDFReal_of_pos hα₁ hβ hτ₁, inverseGammaPDFReal_of_pos hα₂ hβ hτ₂,
      inverseGammaPDFReal_of_pos ha₁ hb₁ hτ₁, inverseGammaPDFReal_of_pos ha₂ hb₂ hτ₂,
      sub_zero]
    have hlamτ₁ : (√(2 * π * (lam * θ.2.1)))⁻¹ =
        (√(2 * π))⁻¹ * (√lam)⁻¹ * θ.2.1 ^ (-(1 / 2 : ℝ)) := by
      rw [inv_sqrt_two_pi_mul (lam * θ.2.1), Real.sqrt_mul hlam.le, mul_inv,
        Real.sqrt_eq_rpow θ.2.1, ← Real.rpow_neg hτ₁.le]; ring
    have hsqA : √A = A ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow A
    have hsqτ : (√θ.2.1)⁻¹ = θ.2.1 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow θ.2.1, ← Real.rpow_neg hτ₁.le]
    have hAτ₁ : (√(2 * π * (θ.2.1 / A)))⁻¹ =
        (√(2 * π))⁻¹ * A ^ (1 / 2 : ℝ) * θ.2.1 ^ (-(1 / 2 : ℝ)) := by
      rw [inv_sqrt_two_pi_mul (θ.2.1 / A), Real.sqrt_div hτ₁.le, inv_div, div_eq_mul_inv,
        hsqA, hsqτ]; ring
    have hτ₁_pow : θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.1 ^ (-(1 / 2 : ℝ)) *
        θ.2.1 ^ (-α₁ - 1) = θ.2.1 ^ (-(1 / 2 : ℝ)) * θ.2.1 ^ (-a₁ - 1) := by
      rw [← Real.rpow_add hτ₁, ← Real.rpow_add hτ₁, ← Real.rpow_add hτ₁]
      congr 1; simp only [a₁]; ring
    have hτ₂_pow : θ.2.2 ^ (-((n : ℝ) / 2)) * θ.2.2 ^ (-α₂ - 1) = θ.2.2 ^ (-a₂ - 1) := by
      rw [← Real.rpow_add hτ₂]; congr 1; simp only [a₂]; ring
    have h1lam : 1 / lam = A - suffS2X x n - suffS2Y y m := by
      simp only [A, suffS2Xlam_def]; ring
    have h2β : 2 * β = C - suffS1X x n - suffS1Y y₁ m := by
      simp only [C, suffS1Xbeta_def]; ring
    have hS2b_diff : 2 * β = suffS2Xbeta x n β - suffS2X x n := by
      simp only [suffS2Xbeta_def]; ring
    have hexp_comb :
        Real.exp (-((suffS1X x n + suffS1Y y₁ m - 2 * θ.1 * B +
            θ.1 ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * θ.2.1))) *
          Real.exp (-(suffS2X x n / (2 * θ.2.2))) *
          Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.1))) *
          Real.exp (-β / θ.2.1) * Real.exp (-β / θ.2.2) =
        Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.1 / A))) *
          Real.exp (-b₁ / θ.2.1) * Real.exp (-b₂ / θ.2.2) := by
      simp only [← Real.exp_add]; congr 1
      have hlam_term : -θ.1 ^ 2 / (2 * (lam * θ.2.1)) =
          -(θ.1 ^ 2 * (A - suffS2X x n - suffS2Y y m)) / (2 * θ.2.1) := by
        rw [← h1lam]; field_simp [hlam.ne', hτ₁.ne']
      have hβ1_term : -β / θ.2.1 = -(C - suffS1X x n - suffS1Y y₁ m) / (2 * θ.2.1) := by
        rw [← h2β]; field_simp [hτ₁.ne']
      have hβ2_term : -β / θ.2.2 = -(suffS2Xbeta x n β - suffS2X x n) / (2 * θ.2.2) := by
        rw [← hS2b_diff]; field_simp [hτ₂.ne']
      rw [hlam_term, hβ1_term, hβ2_term]
      simp only [b₁, b₂, Δ]
      field_simp [hA.ne', hτ₁.ne', hτ₂.ne']; ring
    have hβ_pow : β ^ α₁ * β ^ α₂ = β ^ (α₁ + α₂) := (Real.rpow_add hβ α₁ α₂).symm
    have h2β_pow : (2 * β) ^ (α₁ + α₂) = 2 ^ (α₁ + α₂) * β ^ (α₁ + α₂) :=
      Real.mul_rpow zero_le_two hβ.le
    have hb₁_pow : b₁ ^ a₁ = Δ ^ a₁ * (2 ^ (-a₁) * A ^ (-a₁)) := by
      simp only [b₁]
      rw [Real.div_rpow hΔ.le (by positivity), Real.mul_rpow zero_le_two hA.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hA.le]
    have hb₂_pow : b₂ ^ a₂ = (suffS2Xbeta x n β) ^ a₂ * 2 ^ (-a₂) := by
      simp only [b₂]
      rw [Real.div_rpow h2b.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have h2_pow : (2 : ℝ) ^ (-((n : ℝ) + (m : ℝ) / 2)) =
        2 ^ (α₁ + α₂) * 2 ^ (-a₁) * 2 ^ (-a₂) := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; simp only [a₁, a₂]; ring
    have hA_pow : A ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) * A ^ (1 / 2 : ℝ) * A ^ (-a₁) = 1 := by
      rw [← Real.rpow_add hA, ← Real.rpow_add hA]
      have hexp : α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2 + 1 / 2 + -a₁ = 0 := by simp only [a₁]; ring
      rw [hexp, Real.rpow_zero]
    have hπ_inv : π ^ (-((n : ℝ) + (m : ℝ) / 2)) = (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ :=
      Real.rpow_neg pi_pos.le _
    have hΔne : Δ ^ a₁ ≠ 0 := (Real.rpow_pos_of_pos hΔ a₁).ne'
    have h2bne : (suffS2Xbeta x n β) ^ a₂ ≠ 0 := (Real.rpow_pos_of_pos h2b a₂).ne'
    have hGa₁ : Real.Gamma a₁ ≠ 0 := (Real.Gamma_pos_of_pos ha₁).ne'
    have hGa₂ : Real.Gamma a₂ ≠ 0 := (Real.Gamma_pos_of_pos ha₂).ne'
    have hK_eq : K = (2 ^ (α₁ + α₂) * β ^ (α₁ + α₂) * Real.Gamma a₂ * Real.Gamma a₁) *
        (√lam)⁻¹ * (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ * (Real.Gamma α₁)⁻¹ * (Real.Gamma α₂)⁻¹ *
        A ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) * ((suffS2Xbeta x n β) ^ a₂)⁻¹ * (Δ ^ a₁)⁻¹ := by
      simp only [K, h2β_pow, div_eq_mul_inv, mul_inv]; ring
    have hba1_div : β ^ α₁ / Real.Gamma α₁ = β ^ α₁ * (Real.Gamma α₁)⁻¹ := div_eq_mul_inv _ _
    have hba2_div : β ^ α₂ / Real.Gamma α₂ = β ^ α₂ * (Real.Gamma α₂)⁻¹ := div_eq_mul_inv _ _
    have hb1_div : b₁ ^ a₁ / Real.Gamma a₁ =
        Δ ^ a₁ * (2 ^ (-a₁) * A ^ (-a₁)) * (Real.Gamma a₁)⁻¹ := by
      rw [hb₁_pow, div_eq_mul_inv]
    have hb2_div : b₂ ^ a₂ / Real.Gamma a₂ =
        (suffS2Xbeta x n β) ^ a₂ * 2 ^ (-a₂) * (Real.Gamma a₂)⁻¹ := by
      rw [hb₂_pow, div_eq_mul_inv]
    rw [hlamτ₁, hAτ₁]
    set M := (2 ^ (α₁ + α₂) * 2 ^ (-a₁) * 2 ^ (-a₂) * (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ *
        (√(2 * π))⁻¹ * (√lam)⁻¹ * (β ^ (α₁ + α₂) * (Real.Gamma α₁)⁻¹ * (Real.Gamma α₂)⁻¹)) *
        (θ.2.1 ^ (-(1 / 2 : ℝ)) * θ.2.1 ^ (-a₁ - 1) * θ.2.2 ^ (-a₂ - 1)) *
        (Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.1 / A))) *
          Real.exp (-b₁ / θ.2.1) * Real.exp (-b₂ / θ.2.2))
    have hlhs : 2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
          θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.2 ^ (-((n : ℝ) / 2)) *
          Real.exp (-((suffS1X x n + suffS1Y y₁ m - 2 * θ.1 * B +
            θ.1 ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * θ.2.1))) *
          Real.exp (-(suffS2X x n / (2 * θ.2.2))) *
          ((√(2 * π))⁻¹ * (√lam)⁻¹ * θ.2.1 ^ (-(1 / 2 : ℝ)) *
            Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.1))) *
            (β ^ α₁ / Real.Gamma α₁ * θ.2.1 ^ (-α₁ - 1) * Real.exp (-β / θ.2.1)) *
            (β ^ α₂ / Real.Gamma α₂ * θ.2.2 ^ (-α₂ - 1) * Real.exp (-β / θ.2.2))) = M := by
      rw [hba1_div, hba2_div]
      calc
        _ = (2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
              (√(2 * π))⁻¹ * (√lam)⁻¹ * ((β ^ α₁ * β ^ α₂) *
                (Real.Gamma α₁)⁻¹ * (Real.Gamma α₂)⁻¹)) *
            ((θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.1 ^ (-(1 / 2 : ℝ)) *
              θ.2.1 ^ (-α₁ - 1)) * (θ.2.2 ^ (-((n : ℝ) / 2)) * θ.2.2 ^ (-α₂ - 1))) *
            (Real.exp (-((suffS1X x n + suffS1Y y₁ m - 2 * θ.1 * B +
                θ.1 ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * θ.2.1))) *
              Real.exp (-(suffS2X x n / (2 * θ.2.2))) *
              Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.1))) *
              Real.exp (-β / θ.2.1) * Real.exp (-β / θ.2.2)) := by ring
        _ = M := by
            rw [h2_pow, hπ_inv, hβ_pow, hτ₁_pow, hτ₂_pow, hexp_comb]
    have hrhs : K * ((√(2 * π))⁻¹ * A ^ (1 / 2 : ℝ) * θ.2.1 ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.1 / A))) *
          (b₁ ^ a₁ / Real.Gamma a₁ * θ.2.1 ^ (-a₁ - 1) * Real.exp (-b₁ / θ.2.1)) *
          (b₂ ^ a₂ / Real.Gamma a₂ * θ.2.2 ^ (-a₂ - 1) * Real.exp (-b₂ / θ.2.2))) = M := by
      rw [hK_eq, hb1_div, hb2_div]
      calc
        _ = M * (A ^ (α₁ + ((n : ℝ) + (m : ℝ) - 1) / 2) * A ^ (1 / 2 : ℝ) * A ^ (-a₁)) *
              ((Δ ^ a₁)⁻¹ * Δ ^ a₁) *
              (((suffS2Xbeta x n β) ^ a₂)⁻¹ * (suffS2Xbeta x n β) ^ a₂) *
              (Real.Gamma a₁ * (Real.Gamma a₁)⁻¹) * (Real.Gamma a₂ * (Real.Gamma a₂)⁻¹) := by
            simp only [M]; ring
        _ = M := by
            rw [hA_pow, inv_mul_cancel₀ hΔne, inv_mul_cancel₀ h2bne, mul_inv_cancel₀ hGa₁,
              mul_inv_cancel₀ hGa₂]
            ring
    exact hlhs.trans hrhs.symm
  rw [mixMarginalLik_S1_eq_prod,
    setIntegral_congr_fun measurableSet_paramDomain3Prod hcongr,
    integral_const_mul,
    integral_prod3_gaussian_inverseGamma_eq_one ha₁ hb₁ ha₂ hb₂
      (measurable_fst.div_const A) (fun p hp ↦ div_pos hp.1 hA),
    mul_one]

/-- Exact closed-form mixed-data BGe marginal likelihood under `S2` (with $\sqrt{\lambda}$ and
$\pi^{n + m/2}$, where the source statement prints $\sqrt{\eta}$ and $\pi^{n + (m+1)/2}$). -/
theorem bge_mixMarginalLik_S2 {α₃ α₄ β lam : ℝ} (α₁ α₂ α₅ α₆ : ℝ)
    (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    mixMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m .S2 =
      ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₄ + (n : ℝ) / 2)) /
        (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₃ * Real.Gamma α₄) *
        ((suffS1Xlam x n lam) ^ (α₄ + ((n : ℝ) - 1) / 2) /
          (suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₃ + ((n : ℝ) + (m : ℝ)) / 2)) *
        (1 / (suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
          (α₄ + (n : ℝ) / 2)) := by
  set A := suffS1Xlam x n lam
  set B := suffS12X x n
  set C := suffS2Xbeta x n β
  set Δ := A * C - B ^ 2
  set a₁ := α₃ + ((n : ℝ) + (m : ℝ)) / 2
  set b₁ := (suffS1Xbeta x n β + suffS1Y y₁ m) / 2
  set a₂ := α₄ + (n : ℝ) / 2
  set b₂ := Δ / (2 * A)
  have hA : 0 < A := suffS1Xlam_pos x n hlam
  have hΔ : 0 < Δ := suffS1Xlam_mul_suffS2Xbeta_sub_sq_pos x n hβ hlam
  have h1by : 0 < suffS1Xbeta x n β + suffS1Y y₁ m :=
    add_pos_of_pos_of_nonneg (suffS1Xbeta_pos x n hβ) (suffS1Y_nonneg y₁ m)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  set K := ((2 * β) ^ (α₃ + α₄) * Real.Gamma a₁ * Real.Gamma a₂) /
      (√lam * π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₃ * Real.Gamma α₄) *
      (A ^ (α₄ + ((n : ℝ) - 1) / 2) / (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁) * (1 / Δ ^ a₂)
  have hcongr : ∀ θ ∈ paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S2 θ.1 θ.2.1 θ.2.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S2 θ.1 θ.2.1 y (y₁ j)) *
        bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 θ =
      K * (gaussianPDFReal (B / A) (Real.toNNReal (θ.2.2 / A)) θ.1 *
        inverseGammaPDFReal a₁ b₁ θ.2.1 * inverseGammaPDFReal a₂ b₂ θ.2.2) := by
    intro θ hθ
    rw [mem_paramDomain3Prod] at hθ
    rcases hθ with ⟨hτ₁, hτ₂⟩
    rw [← exp_mixLogLik_eq_prod .S2 θ.1 hτ₁ hτ₂ y x n y₁ m,
      exp_mixLogLik_S2_eq θ.1 hτ₁ hτ₂ y x n y₁ m, bgePrior12_S2]
    simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (mul_pos hlam hτ₂).le,
      Real.coe_toNNReal _ (div_pos hτ₂ hA).le,
      inverseGammaPDFReal_of_pos hα₃ hβ hτ₁, inverseGammaPDFReal_of_pos hα₄ hβ hτ₂,
      inverseGammaPDFReal_of_pos ha₁ hb₁ hτ₁, inverseGammaPDFReal_of_pos ha₂ hb₂ hτ₂,
      sub_zero]
    have hlamτ₂ : (√(2 * π * (lam * θ.2.2)))⁻¹ =
        (√(2 * π))⁻¹ * (√lam)⁻¹ * θ.2.2 ^ (-(1 / 2 : ℝ)) := by
      rw [inv_sqrt_two_pi_mul (lam * θ.2.2), Real.sqrt_mul hlam.le, mul_inv,
        Real.sqrt_eq_rpow θ.2.2, ← Real.rpow_neg hτ₂.le]; ring
    have hsqA : √A = A ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow A
    have hsqτ : (√θ.2.2)⁻¹ = θ.2.2 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow θ.2.2, ← Real.rpow_neg hτ₂.le]
    have hAτ₂ : (√(2 * π * (θ.2.2 / A)))⁻¹ =
        (√(2 * π))⁻¹ * A ^ (1 / 2 : ℝ) * θ.2.2 ^ (-(1 / 2 : ℝ)) := by
      rw [inv_sqrt_two_pi_mul (θ.2.2 / A), Real.sqrt_div hτ₂.le, inv_div, div_eq_mul_inv,
        hsqA, hsqτ]; ring
    have hτ₁_pow : θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.1 ^ (-α₃ - 1) =
        θ.2.1 ^ (-a₁ - 1) := by
      rw [← Real.rpow_add hτ₁]; congr 1; simp only [a₁]; ring
    have hτ₂_pow : θ.2.2 ^ (-((n : ℝ) / 2)) * θ.2.2 ^ (-(1 / 2 : ℝ)) * θ.2.2 ^ (-α₄ - 1) =
        θ.2.2 ^ (-(1 / 2 : ℝ)) * θ.2.2 ^ (-a₂ - 1) := by
      rw [← Real.rpow_add hτ₂, ← Real.rpow_add hτ₂, ← Real.rpow_add hτ₂]
      congr 1; simp only [a₂]; ring
    have h1lam : 1 / lam = A - suffS1X x n := by simp only [A, suffS1Xlam_def]; ring
    have hS1b_diff : 2 * β = suffS1Xbeta x n β - suffS1X x n := by
      simp only [suffS1Xbeta_def]; ring
    have h2β : 2 * β = C - suffS2X x n := by simp only [C, suffS2Xbeta_def]; ring
    have hexp_comb :
        Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.2.1))) *
          Real.exp (-((suffS2X x n - 2 * θ.1 * B + θ.1 ^ 2 * suffS1X x n) / (2 * θ.2.2))) *
          Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.2))) *
          Real.exp (-β / θ.2.1) * Real.exp (-β / θ.2.2) =
        Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.2 / A))) *
          Real.exp (-b₁ / θ.2.1) * Real.exp (-b₂ / θ.2.2) := by
      simp only [← Real.exp_add]; congr 1
      have hlam_term : -θ.1 ^ 2 / (2 * (lam * θ.2.2)) =
          -(θ.1 ^ 2 * (A - suffS1X x n)) / (2 * θ.2.2) := by
        rw [← h1lam]; field_simp [hlam.ne', hτ₂.ne']
      have hβ1_term : -β / θ.2.1 = -(suffS1Xbeta x n β - suffS1X x n) / (2 * θ.2.1) := by
        rw [← hS1b_diff]; field_simp [hτ₁.ne']
      have hβ2_term : -β / θ.2.2 = -(C - suffS2X x n) / (2 * θ.2.2) := by
        rw [← h2β]; field_simp [hτ₂.ne']
      rw [hlam_term, hβ1_term, hβ2_term]
      simp only [b₁, b₂, Δ]
      field_simp [hA.ne', hτ₁.ne', hτ₂.ne']; ring
    have hβ_pow : β ^ α₃ * β ^ α₄ = β ^ (α₃ + α₄) := (Real.rpow_add hβ α₃ α₄).symm
    have h2β_pow : (2 * β) ^ (α₃ + α₄) = 2 ^ (α₃ + α₄) * β ^ (α₃ + α₄) :=
      Real.mul_rpow zero_le_two hβ.le
    have hb₁_pow : b₁ ^ a₁ = (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ * 2 ^ (-a₁) := by
      simp only [b₁]
      rw [Real.div_rpow h1by.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hb₂_pow : b₂ ^ a₂ = Δ ^ a₂ * (2 ^ (-a₂) * A ^ (-a₂)) := by
      simp only [b₂]
      rw [Real.div_rpow hΔ.le (by positivity), Real.mul_rpow zero_le_two hA.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hA.le]
    have h2_pow : (2 : ℝ) ^ (-((n : ℝ) + (m : ℝ) / 2)) =
        2 ^ (α₃ + α₄) * 2 ^ (-a₁) * 2 ^ (-a₂) := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; simp only [a₁, a₂]; ring
    have hA_pow : A ^ (α₄ + ((n : ℝ) - 1) / 2) * A ^ (1 / 2 : ℝ) * A ^ (-a₂) = 1 := by
      rw [← Real.rpow_add hA, ← Real.rpow_add hA]
      have hexp : α₄ + ((n : ℝ) - 1) / 2 + 1 / 2 + -a₂ = 0 := by simp only [a₂]; ring
      rw [hexp, Real.rpow_zero]
    have hπ_inv : π ^ (-((n : ℝ) + (m : ℝ) / 2)) = (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ :=
      Real.rpow_neg pi_pos.le _
    have hΔne : Δ ^ a₂ ≠ 0 := (Real.rpow_pos_of_pos hΔ a₂).ne'
    have h1bne : (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ ≠ 0 :=
      (Real.rpow_pos_of_pos h1by a₁).ne'
    have hGa₁ : Real.Gamma a₁ ≠ 0 := (Real.Gamma_pos_of_pos ha₁).ne'
    have hGa₂ : Real.Gamma a₂ ≠ 0 := (Real.Gamma_pos_of_pos ha₂).ne'
    have hK_eq : K = (2 ^ (α₃ + α₄) * β ^ (α₃ + α₄) * Real.Gamma a₁ * Real.Gamma a₂) *
        (√lam)⁻¹ * (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ * (Real.Gamma α₃)⁻¹ * (Real.Gamma α₄)⁻¹ *
        A ^ (α₄ + ((n : ℝ) - 1) / 2) * ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁)⁻¹ *
        (Δ ^ a₂)⁻¹ := by
      simp only [K, h2β_pow, div_eq_mul_inv, mul_inv]; ring
    have hba1_div : β ^ α₃ / Real.Gamma α₃ = β ^ α₃ * (Real.Gamma α₃)⁻¹ := div_eq_mul_inv _ _
    have hba2_div : β ^ α₄ / Real.Gamma α₄ = β ^ α₄ * (Real.Gamma α₄)⁻¹ := div_eq_mul_inv _ _
    have hb1_div : b₁ ^ a₁ / Real.Gamma a₁ =
        (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ * 2 ^ (-a₁) * (Real.Gamma a₁)⁻¹ := by
      rw [hb₁_pow, div_eq_mul_inv]
    have hb2_div : b₂ ^ a₂ / Real.Gamma a₂ =
        Δ ^ a₂ * (2 ^ (-a₂) * A ^ (-a₂)) * (Real.Gamma a₂)⁻¹ := by
      rw [hb₂_pow, div_eq_mul_inv]
    rw [hlamτ₂, hAτ₂]
    set M := (2 ^ (α₃ + α₄) * 2 ^ (-a₁) * 2 ^ (-a₂) * (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ *
        (√(2 * π))⁻¹ * (√lam)⁻¹ * (β ^ (α₃ + α₄) * (Real.Gamma α₃)⁻¹ * (Real.Gamma α₄)⁻¹)) *
        (θ.2.1 ^ (-a₁ - 1) * (θ.2.2 ^ (-(1 / 2 : ℝ)) * θ.2.2 ^ (-a₂ - 1))) *
        (Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.2 / A))) *
          Real.exp (-b₁ / θ.2.1) * Real.exp (-b₂ / θ.2.2))
    have hlhs : 2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
          θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.2 ^ (-((n : ℝ) / 2)) *
          Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.2.1))) *
          Real.exp (-((suffS2X x n - 2 * θ.1 * B + θ.1 ^ 2 * suffS1X x n) / (2 * θ.2.2))) *
          ((√(2 * π))⁻¹ * (√lam)⁻¹ * θ.2.2 ^ (-(1 / 2 : ℝ)) *
            Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.2))) *
            (β ^ α₃ / Real.Gamma α₃ * θ.2.1 ^ (-α₃ - 1) * Real.exp (-β / θ.2.1)) *
            (β ^ α₄ / Real.Gamma α₄ * θ.2.2 ^ (-α₄ - 1) * Real.exp (-β / θ.2.2))) = M := by
      rw [hba1_div, hba2_div]
      calc
        _ = (2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
              (√(2 * π))⁻¹ * (√lam)⁻¹ * ((β ^ α₃ * β ^ α₄) *
                (Real.Gamma α₃)⁻¹ * (Real.Gamma α₄)⁻¹)) *
            ((θ.2.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2.1 ^ (-α₃ - 1)) *
              (θ.2.2 ^ (-((n : ℝ) / 2)) * θ.2.2 ^ (-(1 / 2 : ℝ)) * θ.2.2 ^ (-α₄ - 1))) *
            (Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.2.1))) *
              Real.exp (-((suffS2X x n - 2 * θ.1 * B + θ.1 ^ 2 * suffS1X x n) / (2 * θ.2.2))) *
              Real.exp (-θ.1 ^ 2 / (2 * (lam * θ.2.2))) *
              Real.exp (-β / θ.2.1) * Real.exp (-β / θ.2.2)) := by ring
        _ = M := by
            rw [h2_pow, hπ_inv, hβ_pow, hτ₁_pow, hτ₂_pow, hexp_comb]
    have hrhs : K * ((√(2 * π))⁻¹ * A ^ (1 / 2 : ℝ) * θ.2.2 ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(θ.1 - B / A) ^ 2 / (2 * (θ.2.2 / A))) *
          (b₁ ^ a₁ / Real.Gamma a₁ * θ.2.1 ^ (-a₁ - 1) * Real.exp (-b₁ / θ.2.1)) *
          (b₂ ^ a₂ / Real.Gamma a₂ * θ.2.2 ^ (-a₂ - 1) * Real.exp (-b₂ / θ.2.2))) = M := by
      rw [hK_eq, hb1_div, hb2_div]
      calc
        _ = M * (A ^ (α₄ + ((n : ℝ) - 1) / 2) * A ^ (1 / 2 : ℝ) * A ^ (-a₂)) *
              ((Δ ^ a₂)⁻¹ * Δ ^ a₂) *
              (((suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁)⁻¹ *
                (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁) *
              (Real.Gamma a₁ * (Real.Gamma a₁)⁻¹) * (Real.Gamma a₂ * (Real.Gamma a₂)⁻¹) := by
            simp only [M]; ring
        _ = M := by
            rw [hA_pow, inv_mul_cancel₀ hΔne, inv_mul_cancel₀ h1bne, mul_inv_cancel₀ hGa₁,
              mul_inv_cancel₀ hGa₂]
            ring
    exact hlhs.trans hrhs.symm
  rw [mixMarginalLik_S2_eq_prod,
    setIntegral_congr_fun measurableSet_paramDomain3Prod hcongr,
    integral_const_mul,
    integral_prod3_gaussian_inverseGamma_eq_one ha₁ hb₁ ha₂ hb₂
      (measurable_snd.div_const A) (fun p hp ↦ div_pos hp.2 hA),
    mul_one]

/-- Exact closed-form mixed-data BGe marginal likelihood under `S3` (with $\pi^{n + m/2}$, where
the source statement prints $\pi^{n + (m+1)/2}$). -/
theorem bge_mixMarginalLik_S3 {α₅ α₆ β : ℝ} (α₁ α₂ α₃ α₄ lam : ℝ)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    mixMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m .S3 =
      ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          Real.Gamma (α₆ + (n : ℝ) / 2)) /
        (π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₅ * Real.Gamma α₆) *
        (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ (α₅ + ((n : ℝ) + (m : ℝ)) / 2) *
          (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2))) := by
  set a₁ := α₅ + ((n : ℝ) + (m : ℝ)) / 2
  set b₁ := (suffS1Xbeta x n β + suffS1Y y₁ m) / 2
  set a₂ := α₆ + (n : ℝ) / 2
  set b₂ := suffS2Xbeta x n β / 2
  have h1by : 0 < suffS1Xbeta x n β + suffS1Y y₁ m :=
    add_pos_of_pos_of_nonneg (suffS1Xbeta_pos x n hβ) (suffS1Y_nonneg y₁ m)
  have h2b : 0 < suffS2Xbeta x n β := suffS2Xbeta_pos x n hβ
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  set K := ((2 * β) ^ (α₅ + α₆) * Real.Gamma a₁ * Real.Gamma a₂) /
      (π ^ ((n : ℝ) + (m : ℝ) / 2) * Real.Gamma α₅ * Real.Gamma α₆) *
      (1 / ((suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ * (suffS2Xbeta x n β) ^ a₂))
  have hcongr : ∀ θ ∈ paramDomain2Prod,
      (∏ i ∈ Finset.range n, obsDensity .S3 0 θ.1 θ.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S3 0 θ.1 y (y₁ j)) * bgePrior3 α₅ α₆ β θ =
      K * (inverseGammaPDFReal a₁ b₁ θ.1 * inverseGammaPDFReal a₂ b₂ θ.2) := by
    intro θ hθ
    rw [mem_paramDomain2Prod] at hθ
    rcases hθ with ⟨hτ₁, hτ₂⟩
    rw [← exp_mixLogLik_eq_prod .S3 0 hτ₁ hτ₂ y x n y₁ m,
      mixLogLik_S3_eq 0 hτ₁ hτ₂ y x n y₁ m, bgePrior3_def]
    simp only [inverseGammaPDFReal_of_pos hα₅ hβ hτ₁, inverseGammaPDFReal_of_pos hα₆ hβ hτ₂,
      inverseGammaPDFReal_of_pos ha₁ hb₁ hτ₁, inverseGammaPDFReal_of_pos ha₂ hb₂ hτ₂,
      sub_eq_add_neg, Real.exp_add]
    have hpi_exp : Real.exp (-((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π)) =
        2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) := by
      simpa using exp_neg_half_mul_log_two_pi ((n : ℝ) + (m : ℝ) / 2)
    have hτ₁_exp : Real.exp (-(((n : ℝ) + (m : ℝ)) / 2 * Real.log θ.1)) =
        θ.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) := by
      rw [← neg_mul]; exact exp_neg_mul_log_eq_rpow hτ₁
    have hτ₂_exp : Real.exp (-((n : ℝ) / 2 * Real.log θ.2)) = θ.2 ^ (-((n : ℝ) / 2)) := by
      rw [← neg_mul]; exact exp_neg_mul_log_eq_rpow hτ₂
    have hτ₁_pow : θ.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.1 ^ (-α₅ - 1) = θ.1 ^ (-a₁ - 1) := by
      rw [← Real.rpow_add hτ₁]; congr 1; simp only [a₁]; ring
    have hτ₂_pow : θ.2 ^ (-((n : ℝ) / 2)) * θ.2 ^ (-α₆ - 1) = θ.2 ^ (-a₂ - 1) := by
      rw [← Real.rpow_add hτ₂]; congr 1; simp only [a₂]; ring
    have hexp_comb :
        Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.1))) *
          Real.exp (-(suffS2X x n / (2 * θ.2))) *
          (Real.exp (-β / θ.1) * Real.exp (-β / θ.2)) =
        Real.exp (-b₁ / θ.1) * Real.exp (-b₂ / θ.2) := by
      simp only [← Real.exp_add]; congr 1
      simp only [b₁, b₂, suffS1Xbeta_def, suffS2Xbeta_def]
      field_simp [hτ₁.ne', hτ₂.ne']; ring
    have hβ_pow : β ^ α₅ * β ^ α₆ = β ^ (α₅ + α₆) := (Real.rpow_add hβ α₅ α₆).symm
    have h2β_pow : (2 * β) ^ (α₅ + α₆) = 2 ^ (α₅ + α₆) * β ^ (α₅ + α₆) :=
      Real.mul_rpow zero_le_two hβ.le
    have hb₁_pow : b₁ ^ a₁ = (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ * 2 ^ (-a₁) := by
      simp only [b₁]
      rw [Real.div_rpow h1by.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hb₂_pow : b₂ ^ a₂ = (suffS2Xbeta x n β) ^ a₂ * 2 ^ (-a₂) := by
      simp only [b₂]
      rw [Real.div_rpow h2b.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have h2_pow : (2 : ℝ) ^ (-((n : ℝ) + (m : ℝ) / 2)) =
        2 ^ (α₅ + α₆) * 2 ^ (-a₁) * 2 ^ (-a₂) := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; simp only [a₁, a₂]; ring
    have hπ_inv : π ^ (-((n : ℝ) + (m : ℝ) / 2)) = (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ :=
      Real.rpow_neg pi_pos.le _
    have h1bne : (suffS1Xbeta x n β + suffS1Y y₁ m) ^ a₁ ≠ 0 :=
      (Real.rpow_pos_of_pos h1by a₁).ne'
    have h2bne : (suffS2Xbeta x n β) ^ a₂ ≠ 0 := (Real.rpow_pos_of_pos h2b a₂).ne'
    have hGa₁ : Real.Gamma a₁ ≠ 0 := (Real.Gamma_pos_of_pos ha₁).ne'
    have hGa₂ : Real.Gamma a₂ ≠ 0 := (Real.Gamma_pos_of_pos ha₂).ne'
    rw [hpi_exp, hτ₁_exp, hτ₂_exp]
    calc
      2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
          θ.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.2 ^ (-((n : ℝ) / 2)) *
          Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.1))) *
          Real.exp (-(suffS2X x n / (2 * θ.2))) *
          (β ^ α₅ / Real.Gamma α₅ * θ.1 ^ (-α₅ - 1) * Real.exp (-β / θ.1) *
            (β ^ α₆ / Real.Gamma α₆ * θ.2 ^ (-α₆ - 1) * Real.exp (-β / θ.2)))
          = (2 ^ (-((n : ℝ) + (m : ℝ) / 2)) * π ^ (-((n : ℝ) + (m : ℝ) / 2)) *
              ((β ^ α₅ * β ^ α₆) / (Real.Gamma α₅ * Real.Gamma α₆))) *
              ((θ.1 ^ (-(((n : ℝ) + (m : ℝ)) / 2)) * θ.1 ^ (-α₅ - 1)) *
                (θ.2 ^ (-((n : ℝ) / 2)) * θ.2 ^ (-α₆ - 1))) *
              (Real.exp (-((suffS1X x n + suffS1Y y₁ m) / (2 * θ.1))) *
                Real.exp (-(suffS2X x n / (2 * θ.2))) *
                (Real.exp (-β / θ.1) * Real.exp (-β / θ.2))) := by ring
      _ = (2 ^ (α₅ + α₆) * 2 ^ (-a₁) * 2 ^ (-a₂) * (π ^ ((n : ℝ) + (m : ℝ) / 2))⁻¹ *
              (β ^ (α₅ + α₆) / (Real.Gamma α₅ * Real.Gamma α₆))) *
              (θ.1 ^ (-a₁ - 1) * θ.2 ^ (-a₂ - 1)) *
              (Real.exp (-b₁ / θ.1) * Real.exp (-b₂ / θ.2)) := by
            rw [h2_pow, hπ_inv, hβ_pow, hτ₁_pow, hτ₂_pow, hexp_comb]
      _ = K * ((b₁ ^ a₁ / Real.Gamma a₁ * θ.1 ^ (-a₁ - 1) * Real.exp (-b₁ / θ.1)) *
              (b₂ ^ a₂ / Real.Gamma a₂ * θ.2 ^ (-a₂ - 1) * Real.exp (-b₂ / θ.2))) := by
            simp only [K, h2β_pow, hb₁_pow, hb₂_pow]
            field_simp [h1bne, h2bne, hGa₁, hGa₂]
  rw [mixMarginalLik_S3_eq_prod,
    setIntegral_congr_fun measurableSet_paramDomain2Prod hcongr,
    integral_const_mul,
    integral_prod_inverseGammaPDFReal_eq_one ha₁ hb₁ ha₂ hb₂,
    mul_one]

/-- Exact mixed-data BGe marginal likelihood for any structure `S`. -/
theorem bge_mixMarginalLik_eq {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) :
    mixMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m S =
      bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m S := by
  cases S
  · exact bge_mixMarginalLik_S1 α₃ α₄ α₅ α₆ hα₁ hα₂ hβ hlam x n y₁ y m
  · exact bge_mixMarginalLik_S2 α₁ α₂ α₅ α₆ hα₃ hα₄ hβ hlam x n y₁ y m
  · exact bge_mixMarginalLik_S3 α₁ α₂ α₃ α₄ lam hα₅ hα₆ hβ x n y₁ y m

/-- Exact normalized mixed-data BGe posterior over causal structures (using the exact prior scale
$\sqrt{\lambda}$ and denominator $\pi^{n + m/2}$; the source statement writes $\sqrt{\eta}$ and
$\pi^{n + (m+1)/2}$). -/
theorem bge_mixPosterior {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) :
    mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m S =
      bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m S /
        (bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S1 +
          bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S2 +
          bgeMixWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n y₁ y m .S3) := by
  rw [mixPosterior_def,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m S,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S1,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S2,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S3]

theorem bge_mixPosterior_pos {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) :
    0 < mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m S := by
  rw [bge_mixPosterior hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m S]
  have hp := bgeMixWeight_pos hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m
  exact div_pos (hp S) (add_pos (add_pos (hp .S1) (hp .S2)) (hp .S3))

theorem bge_mixPosterior_sum_eq_one {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    ∑ S : CausalStructure,
      mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n y₁ y m S = 1 := by
  refine mixPosterior_sum_eq_one _ _ x n y₁ y m ?_
  rw [bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S1,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S2,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m .S3]
  have hp := bgeMixWeight_pos hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n y₁ y m
  exact (add_pos (add_pos (hp .S1) (hp .S2)) (hp .S3)).ne'

private lemma obsMarginalLik_eq_mixMarginalLik_zero (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    obsMarginalLik prior12 prior3 x n S =
      mixMarginalLik prior12 prior3 x n (fun _ ↦ 0) 0 0 S := by
  cases S
  · simp [obsMarginalLik_S1_eq_prod, mixMarginalLik_S1_eq_prod]
  · simp [obsMarginalLik_S2_eq_prod, mixMarginalLik_S2_eq_prod]
  · simp [obsMarginalLik_S3_eq_prod, mixMarginalLik_S3_eq_prod]

/-- Exact closed-form observational BGe marginal likelihood under `S1` (using the exact prior
scale $\sqrt{\lambda}$; the source statement writes $\sqrt{\eta}$ in place of $\sqrt{\lambda}$). -/
theorem bge_obsMarginalLik_S1 {α₁ α₂ β lam : ℝ} (α₃ α₄ α₅ α₆ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S1 =
      ((2 * β) ^ (α₁ + α₂) * Real.Gamma (α₂ + (n : ℝ) / 2) * Real.Gamma (α₁ + (n : ℝ) / 2)) /
        (√lam * π ^ n * Real.Gamma α₁ * Real.Gamma α₂) *
        ((suffS2Xlam x n lam) ^ (α₁ + ((n : ℝ) - 1) / 2) /
          (suffS2Xbeta x n β) ^ (α₂ + (n : ℝ) / 2)) *
        (1 / (suffS1Xbeta x n β * suffS2Xlam x n lam - (suffS12X x n) ^ 2) ^
          (α₁ + (n : ℝ) / 2)) := by
  rw [obsMarginalLik_eq_mixMarginalLik_zero,
    bge_mixMarginalLik_S1 α₃ α₄ α₅ α₆ hα₁ hα₂ hβ hlam x n (fun _ ↦ 0) 0 0]
  simp [suffS1Y_def, suffS2Y_def, suffS12Y_def, Real.rpow_natCast]

/-- Exact closed-form observational BGe marginal likelihood under `S2` (using the exact prior
scale $\sqrt{\lambda}$; the source statement writes $\sqrt{\eta}$ in place of $\sqrt{\lambda}$). -/
theorem bge_obsMarginalLik_S2 {α₃ α₄ β lam : ℝ} (α₁ α₂ α₅ α₆ : ℝ)
    (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S2 =
      ((2 * β) ^ (α₃ + α₄) * Real.Gamma (α₃ + (n : ℝ) / 2) * Real.Gamma (α₄ + (n : ℝ) / 2)) /
        (√lam * π ^ n * Real.Gamma α₃ * Real.Gamma α₄) *
        ((suffS1Xlam x n lam) ^ (α₄ + ((n : ℝ) - 1) / 2) /
          (suffS1Xbeta x n β) ^ (α₃ + (n : ℝ) / 2)) *
        (1 / (suffS1Xlam x n lam * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
          (α₄ + (n : ℝ) / 2)) := by
  rw [obsMarginalLik_eq_mixMarginalLik_zero,
    bge_mixMarginalLik_S2 α₁ α₂ α₅ α₆ hα₃ hα₄ hβ hlam x n (fun _ ↦ 0) 0 0]
  simp [suffS1Y_def, Real.rpow_natCast]

/-- Exact closed-form observational BGe marginal likelihood under `S3`. -/
theorem bge_obsMarginalLik_S3 {α₅ α₆ β : ℝ} (α₁ α₂ α₃ α₄ lam : ℝ)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S3 =
      ((2 * β) ^ (α₅ + α₆) * Real.Gamma (α₅ + (n : ℝ) / 2) * Real.Gamma (α₆ + (n : ℝ) / 2)) /
        (π ^ n * Real.Gamma α₅ * Real.Gamma α₆) *
        (1 / ((suffS1Xbeta x n β) ^ (α₅ + (n : ℝ) / 2) *
          (suffS2Xbeta x n β) ^ (α₆ + (n : ℝ) / 2))) := by
  rw [obsMarginalLik_eq_mixMarginalLik_zero,
    bge_mixMarginalLik_S3 α₁ α₂ α₃ α₄ lam hα₅ hα₆ hβ x n (fun _ ↦ 0) 0 0]
  simp [suffS1Y_def, Real.rpow_natCast]

/-- Exact observational BGe marginal likelihood for any structure `S`. -/
theorem bge_obsMarginalLik_eq {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    obsMarginalLik (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n S =
      bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n S := by
  rw [obsMarginalLik_eq_mixMarginalLik_zero,
    bge_mixMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n (fun _ ↦ 0) 0 0 S,
    bgeObsWeight_def]

/-- Exact normalized observational BGe posterior over causal structures (including the explicit
$1/c$ normalization factor and $\sqrt{\lambda}$ scale factor; the source statement writes
$\sqrt{\eta}$ for $\sqrt{\lambda}$ and omits $1/c$ from the displayed vector). -/
theorem bge_obsPosterior {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n S =
      bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n S /
        (bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S1 +
          bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S2 +
          bgeObsWeight α₁ α₂ α₃ α₄ α₅ α₆ β lam x n .S3) := by
  rw [obsPosterior_def,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n S,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S1,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S2,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S3]

theorem bge_obsPosterior_pos {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    0 < obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n S := by
  rw [bge_obsPosterior hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n S]
  have hp := bgeObsWeight_pos hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n
  exact div_pos (hp S) (add_pos (add_pos (hp .S1) (hp .S2)) (hp .S3))

theorem bge_obsPosterior_sum_eq_one {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ∑ S : CausalStructure,
      obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n S = 1 := by
  refine obsPosterior_sum_eq_one _ _ x n ?_
  rw [bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S1,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S2,
    bge_obsMarginalLik_eq hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n .S3]
  have hp := bgeObsWeight_pos hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam x n
  exact (add_pos (add_pos (hp .S1) (hp .S2)) (hp .S3)).ne'

/-! ### 4. BGe Score Equivalence -/

/-- For $\lambda \neq 0$, $S_1^{X\lambda} = S_1^{X\beta}$ holds if and only if
$2\beta\lambda = 1$. -/
theorem suffS1Xlam_eq_suffS1Xbeta (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {β lam : ℝ} (hlam : lam ≠ 0) :
    suffS1Xlam x n lam = suffS1Xbeta x n β ↔ 2 * β * lam = 1 := by
  simp only [suffS1Xlam_def, suffS1Xbeta_def, add_right_inj]
  constructor
  · intro h
    calc 2 * β * lam = (1 / lam) * lam := by rw [← h]
      _ = 1 := one_div_mul_cancel hlam
  · intro h
    exact (eq_one_div_of_mul_eq_one_left h).symm

/-- For $\lambda \neq 0$, $S_2^{X\lambda} = S_2^{X\beta}$ holds if and only if
$2\beta\lambda = 1$. -/
theorem suffS2Xlam_eq_suffS2Xbeta (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {β lam : ℝ} (hlam : lam ≠ 0) :
    suffS2Xlam x n lam = suffS2Xbeta x n β ↔ 2 * β * lam = 1 := by
  simp only [suffS2Xlam_def, suffS2Xbeta_def, add_right_inj]
  constructor
  · intro h
    calc 2 * β * lam = (1 / lam) * lam := by rw [← h]
      _ = 1 := one_div_mul_cancel hlam
  · intro h
    exact (eq_one_div_of_mul_eq_one_left h).symm

/-- **BGe marginal-likelihood equivalence within the MEC**: when $\alpha_1 = \alpha_4 = \alpha$,
$\alpha_2 = \alpha_3 = \alpha - 1/2$ ($\alpha > 1/2$), and $2\beta\lambda = 1$, the observational
marginal likelihoods of `S1` and `S2` are equal and simplify to a common constant times
$\Delta^{-\nu/2}$, where $\Delta = S_1^{X\beta} S_2^{X\beta} - (S_{12}^X)^2$ and
$\nu = 2\alpha + n$. -/
theorem bge_obsMarginalLik_S1_eq_S2 {α α₅ α₆ β lam : ℝ}
    (hα : 1 / 2 < α) (hβ : 0 < β) (hlam : 0 < lam) (hbl : 2 * β * lam = 1)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam) (bgePrior3 α₅ α₆ β) x n .S1 =
      obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam) (bgePrior3 α₅ α₆ β) x n .S2
    := by
  have hα₁ : 0 < α := by linarith
  have hα₂ : 0 < α - 1 / 2 := sub_pos.mpr hα
  have hS1 : suffS1Xlam x n lam = suffS1Xbeta x n β :=
    (suffS1Xlam_eq_suffS1Xbeta x n hlam.ne').mpr hbl
  have hS2 : suffS2Xlam x n lam = suffS2Xbeta x n β :=
    (suffS2Xlam_eq_suffS2Xbeta x n hlam.ne').mpr hbl
  have hS1b_ne : (suffS1Xbeta x n β) ^ (α - 1 / 2 + (n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (suffS1Xbeta_pos x n hβ) _).ne'
  have hS2b_ne : (suffS2Xbeta x n β) ^ (α - 1 / 2 + (n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (suffS2Xbeta_pos x n hβ) _).ne'
  have hexp : α + ((n : ℝ) - 1) / 2 = α - 1 / 2 + (n : ℝ) / 2 := by ring
  rw [bge_obsMarginalLik_S1 (α - 1 / 2) α α₅ α₆ hα₁ hα₂ hβ hlam x n,
    bge_obsMarginalLik_S2 α (α - 1 / 2) α₅ α₆ hα₂ hα₁ hβ hlam x n,
    hS1, hS2, hexp, div_self hS2b_ne, div_self hS1b_ne,
    show α + (α - 1 / 2) = (α - 1 / 2) + α by ring]
  ring

/-- **BGe score equivalence**: under $\alpha_1 = \alpha_4 = \alpha$,
$\alpha_2 = \alpha_3 = \alpha - 1/2$ ($\alpha > 1/2$), and $2\beta\lambda = 1$, the observational
posterior assigns equal probability to `S1` and `S2`. -/
theorem bge_obsPosterior_S1_eq_S2 {α α₅ α₆ β lam : ℝ}
    (hα : 1 / 2 < α) (hβ : 0 < β) (hlam : 0 < lam) (hbl : 2 * β * lam = 1)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsPosterior (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam) (bgePrior3 α₅ α₆ β) x n .S1 =
      obsPosterior (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam) (bgePrior3 α₅ α₆ β) x n .S2 := by
  simp only [obsPosterior_def]
  rw [bge_obsMarginalLik_S1_eq_S2 hα hβ hlam hbl x n]

/-- **Simplified normalized BGe score-equivalent observational posterior**: when
$\alpha_1 = \alpha_4 = \alpha_6 = \alpha$, $\alpha_2 = \alpha_3 = \alpha_5 = \alpha - 1/2$
($\alpha > 1/2$), and $2\beta\lambda = 1$, letting $\nu = 2\alpha + n$ and
$\Delta = S_1^{X\beta} S_2^{X\beta} - (S_{12}^X)^2$, the posterior over `(S1, S2, S3)` equals the
normalized vector
$[\Delta^{-\nu/2}, \Delta^{-\nu/2}, \sqrt{\lambda}(S_1^{X\beta})^{(1-\nu)/2}
(S_2^{X\beta})^{-\nu/2}] / c'$. Here $2\beta\lambda = 1$ corrects the preprint's $2\beta = \lambda$,
and $\sqrt{\lambda}$ reduces to $1$ when $\lambda = 1, \beta = 1/2$. -/
theorem bge_obsPosterior_scoreEquiv {α β lam : ℝ}
    (hα : 1 / 2 < α) (hβ : 0 < β) (hlam : 0 < lam) (hbl : 2 * β * lam = 1)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    let ν := 2 * α + (n : ℝ)
    let Δ := suffS1Xbeta x n β * suffS2Xbeta x n β - (suffS12X x n) ^ 2
    let u : CausalStructure → ℝ := fun s ↦ match s with
      | .S1 => Δ ^ (-ν / 2)
      | .S2 => Δ ^ (-ν / 2)
      | .S3 => √lam * (suffS1Xbeta x n β) ^ ((1 - ν) / 2) * (suffS2Xbeta x n β) ^ (-ν / 2)
    obsPosterior (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam)
        (bgePrior3 (α - 1 / 2) α β) x n S =
      u S / (u .S1 + u .S2 + u .S3) := by
  intro ν Δ u
  have hα₁ : 0 < α := by linarith
  have hα₂ : 0 < α - 1 / 2 := sub_pos.mpr hα
  have hS1 : suffS1Xlam x n lam = suffS1Xbeta x n β :=
    (suffS1Xlam_eq_suffS1Xbeta x n hlam.ne').mpr hbl
  have hS2 : suffS2Xlam x n lam = suffS2Xbeta x n β :=
    (suffS2Xlam_eq_suffS2Xbeta x n hlam.ne').mpr hbl
  have hΔ : 0 < Δ := suffS1Xbeta_mul_suffS2Xbeta_sub_sq_pos x n hβ
  have hS1b := suffS1Xbeta_pos x n hβ
  have hS2b := suffS2Xbeta_pos x n hβ
  set C := ((2 * β) ^ (α + (α - 1 / 2)) * Real.Gamma (α - 1 / 2 + (n : ℝ) / 2) *
      Real.Gamma (α + (n : ℝ) / 2)) /
      (√lam * π ^ n * Real.Gamma α * Real.Gamma (α - 1 / 2))
  have hC : 0 < C := by
    have hG1 := Real.Gamma_pos_of_pos hα₁
    have hG2 := Real.Gamma_pos_of_pos hα₂
    have hG1' := Real.Gamma_pos_of_pos (by positivity : 0 < α - 1 / 2 + (n : ℝ) / 2)
    have hG2' := Real.Gamma_pos_of_pos (by positivity : 0 < α + (n : ℝ) / 2)
    positivity
  have hν : α + (n : ℝ) / 2 = ν / 2 := by simp only [ν]; ring
  have h1ν : -(α - 1 / 2 + (n : ℝ) / 2) = (1 - ν) / 2 := by simp only [ν]; ring
  have hS2b_ne : (suffS2Xbeta x n β) ^ (α - 1 / 2 + (n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hS2b _).ne'
  have hexp : α + ((n : ℝ) - 1) / 2 = α - 1 / 2 + (n : ℝ) / 2 := by ring
  have hm1 : obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam)
      (bgePrior3 (α - 1 / 2) α β) x n .S1 = C * u .S1 := by
    rw [bge_obsMarginalLik_S1 (α - 1 / 2) α (α - 1 / 2) α hα₁ hα₂ hβ hlam x n,
      hS2, hexp, div_self hS2b_ne, mul_one]
    have hΔr : 1 / (suffS1Xbeta x n β * suffS2Xbeta x n β - (suffS12X x n) ^ 2) ^
        (α + (n : ℝ) / 2) = Δ ^ (-ν / 2) := by
      change 1 / Δ ^ (α + (n : ℝ) / 2) = Δ ^ (-ν / 2)
      rw [one_div, ← Real.rpow_neg hΔ.le, hν, show -(ν / 2) = -ν / 2 by ring]
    rw [hΔr]
  have hm2 : obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam)
      (bgePrior3 (α - 1 / 2) α β) x n .S2 = C * u .S2 := by
    rw [← bge_obsMarginalLik_S1_eq_S2 hα hβ hlam hbl x n, hm1]
  have hm3 : obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam)
      (bgePrior3 (α - 1 / 2) α β) x n .S3 = C * u .S3 := by
    rw [bge_obsMarginalLik_S3 α (α - 1 / 2) (α - 1 / 2) α lam hα₂ hα₁ hβ x n]
    have hr : 1 / ((suffS1Xbeta x n β) ^ (α - 1 / 2 + (n : ℝ) / 2) *
          (suffS2Xbeta x n β) ^ (α + (n : ℝ) / 2)) =
        (suffS1Xbeta x n β) ^ ((1 - ν) / 2) * (suffS2Xbeta x n β) ^ (-ν / 2) := by
      rw [one_div, mul_inv, ← Real.rpow_neg hS1b.le, ← Real.rpow_neg hS2b.le, h1ν, hν,
        show -(ν / 2) = -ν / 2 by ring]
    rw [hr]
    have hlam_ne : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hpi_ne : (π ^ n : ℝ) ≠ 0 := (pow_pos pi_pos n).ne'
    have hG1_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα₁).ne'
    have hG2_ne : Real.Gamma (α - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα₂).ne'
    dsimp only [u, C]
    rw [show α - 1 / 2 + α = α + (α - 1 / 2) by ring]
    field_simp [hlam_ne, hpi_ne, hG1_ne, hG2_ne]
  have hmS : ∀ s, obsMarginalLik (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam)
      (bgePrior3 (α - 1 / 2) α β) x n s = C * u s := fun s ↦ by
    cases s <;> [exact hm1; exact hm2; exact hm3]
  rw [obsPosterior_def, hmS S, hm1, hm2, hm3, ← mul_add, ← mul_add]
  exact mul_div_mul_left _ _ hC.ne'

/-- Specialization of `bge_obsPosterior_scoreEquiv` to $\lambda = 1$ and $\beta = 1/2$, where
$\sqrt{\lambda} = 1$ vanishes and the normalized posterior vector matches
$[\Delta^{-\nu/2}, \Delta^{-\nu/2}, (S_1^{X\beta})^{(1-\nu)/2}(S_2^{X\beta})^{-\nu/2}] / c'$
directly. -/
theorem bge_obsPosterior_scoreEquiv_unit {α : ℝ} (hα : 1 / 2 < α)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) :
    let ν := 2 * α + (n : ℝ)
    let Δ := suffS1Xbeta x n (1 / 2) * suffS2Xbeta x n (1 / 2) - (suffS12X x n) ^ 2
    let u : CausalStructure → ℝ := fun s ↦ match s with
      | .S1 => Δ ^ (-ν / 2)
      | .S2 => Δ ^ (-ν / 2)
      | .S3 => (suffS1Xbeta x n (1 / 2)) ^ ((1 - ν) / 2) * (suffS2Xbeta x n (1 / 2)) ^ (-ν / 2)
    obsPosterior (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α (1 / 2) 1)
        (bgePrior3 (α - 1 / 2) α (1 / 2)) x n S =
      u S / (u .S1 + u .S2 + u .S3) := by
  simpa using bge_obsPosterior_scoreEquiv hα (by norm_num) one_pos (by norm_num) x n S

end Papers.arxiv_2603_26460
