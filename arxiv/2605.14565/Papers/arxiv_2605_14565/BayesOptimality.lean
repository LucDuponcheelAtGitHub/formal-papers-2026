module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. T. Korley, "A Bayesian Longitudinal
   Spatial Normative Model for Individualized Brain Deviation Mapping", arXiv:2605.14565 (v2),
   https://arxiv.org/abs/2605.14565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Decision.BayesEstimator
public import Papers.arxiv_2605_14565.PosteriorDeviation

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Kernel.Condexp
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Bayes Optimality of the Spatial Deviation Posterior Mean

This module formalizes Corollary 1 (`\label{cor:bayes_estimator}`) and Supplementary Proposition S4
(`\label{prop:s_bayes_optimal}`) from J. T. Korley, *A Bayesian Longitudinal Spatial Normative
Model for Individualized Brain Deviation Mapping* (`arXiv:2605.14565v2`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2605.14565».sqErrorLoss`, `Papers.«arxiv-2605.14565».sqErrorLossENN`,
  `Papers.«arxiv-2605.14565».sqErrorLoss_expand`: squared Euclidean error loss $L(\widehat{\bm{u}},
  \bm{u}) = \|\widehat{\bm{u}} - \bm{u}\|_2^2$ in $\mathbb{R}$ and $\mathbb{R}_{\ge 0}^\infty$ and
  its algebraic expansion around $\bm{m}$.
- `Papers.«arxiv-2605.14565».integral_sqErrorLoss_multivariateGaussian`,
  `Papers.«arxiv-2605.14565».integral_norm_sub_sq_multivariateGaussian`,
  `Papers.«arxiv-2605.14565».integral_sqErrorLoss_multivariateGaussian_eq_iff`,
  `Papers.«arxiv-2605.14565».lintegral_sqErrorLossENN_multivariateGaussian_eq_iInf`: Pythagorean
  decomposition, trace formula, pointwise minimization, unique minimizer, and `ℝ≥0∞` optimality for
  any multivariate Gaussian distribution.
- `Papers.«arxiv-2605.14565».integral_posterior_visitLikelihoodKernel_ae`,
  `Papers.«arxiv-2605.14565».condExp_deviation_fixed_intercept`,
  `Papers.«arxiv-2605.14565».condExp_deviation_normativeHierarchy`: posterior expectation and
  conditional expectation $\mathbb{E}(\bm{u}_i \mid \{\bm{Y}_{it}\}, \bm{B}, b_i, \sigma^2,
  \tau_u^2, \rho) = \bm{m}_i$.
- `Papers.«arxiv-2605.14565».isArgminEstimator_posteriorMean`,
  `Papers.«arxiv-2605.14565».isBayesEstimator_posteriorMean`: Corollary 1 kernel Bayes-estimator
  optimality in `Mathlib.Probability.Decision.BayesEstimator`.
- `Papers.«arxiv-2605.14565».condDistrib_sqErrorLoss_pythagorean_fixed_intercept_ae`,
  `Papers.«arxiv-2605.14565».condDistrib_sqErrorLoss_pythagorean_normativeHierarchy_ae`,
  `Papers.«arxiv-2605.14565».lintegral_sqErrorLossENN_posteriorMean_le_fixed_intercept`,
  `Papers.«arxiv-2605.14565».lintegral_sqErrorLossENN_posteriorMean_le_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».integral_sqErrorLoss_pythagorean_fixed_intercept`,
  `Papers.«arxiv-2605.14565».integral_sqErrorLoss_pythagorean_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».integral_sqErrorLoss_eq_posteriorMean_iff_normativeHierarchy`:
  Supplementary Proposition S4 posterior expected loss decomposition, unconditional `lintegral`
  global Bayes optimality, and $L^2$ global Pythagorean risk decomposition with a.e. uniqueness.
-/

public section

namespace Papers.arxiv_2605_14565

open MeasureTheory ProbabilityTheory Matrix BigOperators Real
open scoped ENNReal NNReal InnerProductSpace

/-! ### Squared-error loss and multivariate Gaussian Pythagorean decomposition -/

section SquaredErrorLoss

variable {R : Type*} [Fintype R]

/-- Real-valued squared Euclidean error loss $L(\widehat{\bm{u}}, \bm{u}) = \|\widehat{\bm{u}} -
\bm{u}\|_2^2$ on $\mathbb{R}^R$, parameterized with true deviation $\bm{u}$ first and estimator
$\widehat{\bm{u}}$ second to match `ProbabilityTheory.IsBayesEstimator`. -/
noncomputable def sqErrorLoss (u u_hat : EuclideanSpace ℝ R) : ℝ :=
  ‖u_hat - u‖ ^ 2

@[simp]
theorem sqErrorLoss_def (u u_hat : EuclideanSpace ℝ R) :
    sqErrorLoss u u_hat = ‖u_hat - u‖ ^ 2 := by
  rw [sqErrorLoss]

/-- Extended nonnegative squared Euclidean error loss
$L(\widehat{\bm{u}}, \bm{u}) = \mathrm{ofReal}(\|\widehat{\bm{u}} - \bm{u}\|_2^2) \in
\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def sqErrorLossENN (u u_hat : EuclideanSpace ℝ R) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u_hat - u‖ ^ 2)

@[simp]
theorem sqErrorLossENN_def (u u_hat : EuclideanSpace ℝ R) :
    sqErrorLossENN u u_hat = ENNReal.ofReal (‖u_hat - u‖ ^ 2) := by
  rw [sqErrorLossENN]

theorem sqErrorLoss_nonneg (u u_hat : EuclideanSpace ℝ R) : 0 ≤ sqErrorLoss u u_hat :=
  sq_nonneg _

theorem sqErrorLoss_eq_zero_iff (u u_hat : EuclideanSpace ℝ R) :
    sqErrorLoss u u_hat = 0 ↔ u_hat = u := by
  simp [sqErrorLoss_def, sub_eq_zero]

theorem sqErrorLoss_comm (u u_hat : EuclideanSpace ℝ R) :
    sqErrorLoss u u_hat = sqErrorLoss u_hat u := by
  simp only [sqErrorLoss_def, norm_sub_rev]

theorem sqErrorLossENN_eq_ofReal (u u_hat : EuclideanSpace ℝ R) :
    sqErrorLossENN u u_hat = ENNReal.ofReal (sqErrorLoss u u_hat) := by
  rw [sqErrorLossENN_def, sqErrorLoss_def]

theorem continuous_sqErrorLoss_uncurry :
    Continuous (Function.uncurry (sqErrorLoss (R := R))) := by
  change Continuous (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ ‖p.2 - p.1‖ ^ 2)
  fun_prop

@[fun_prop]
theorem measurable_sqErrorLoss_uncurry :
    Measurable (Function.uncurry (sqErrorLoss (R := R))) :=
  continuous_sqErrorLoss_uncurry.measurable

@[fun_prop]
theorem measurable_sqErrorLossENN_uncurry :
    Measurable (Function.uncurry (sqErrorLossENN (R := R))) := by
  change Measurable (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦
    ENNReal.ofReal (sqErrorLoss p.1 p.2))
  exact measurable_sqErrorLoss_uncurry.ennreal_ofReal

/-- Algebraic expansion of squared Euclidean error around a reference vector $\bm{m}$:
$\|\widehat{\bm{u}} - \bm{u}\|_2^2 = \|\widehat{\bm{u}} - \bm{m}\|_2^2 + \|\bm{m} - \bm{u}\|_2^2
  + 2 \langle \widehat{\bm{u}} - \bm{m}, \bm{m} - \bm{u} \rangle$. -/
theorem sqErrorLoss_expand (u u_hat m : EuclideanSpace ℝ R) :
    ‖u_hat - u‖ ^ 2 =
      ‖u_hat - m‖ ^ 2 + ‖m - u‖ ^ 2 + 2 * ⟪u_hat - m, m - u⟫_ℝ := by
  have h : u_hat - u = (u_hat - m) + (m - u) := by abel
  rw [h, norm_add_sq_real]
  ring

variable [DecidableEq R]

/-- The mean of a multivariate Gaussian distribution $\mathcal{N}(\bm{m}, \bm{S})$ is $\bm{m}$. -/
theorem integral_multivariateGaussian_eq_mean (m : EuclideanSpace ℝ R) (S : Matrix R R ℝ) :
    ∫ u, u ∂(multivariateGaussian m S) = m :=
  integral_id_multivariateGaussian

/-- The centered deviation $\bm{m} - \bm{u}$ has zero expectation under
$\mathcal{N}(\bm{m}, \bm{S})$. -/
theorem integral_sub_multivariateGaussian (m : EuclideanSpace ℝ R) (S : Matrix R R ℝ) :
    ∫ u, (m - u) ∂(multivariateGaussian m S) = 0 := by
  have hint : Integrable (fun u : EuclideanSpace ℝ R ↦ u) (multivariateGaussian m S) :=
    (isGaussian_multivariateGaussian (μ := m) (S := S)).hasGaussianLaw_id.integrable
  rw [integral_sub (integrable_const m) hint, integral_const, probReal_univ, one_smul,
    integral_id_multivariateGaussian, sub_self]

/-- Squared error loss $u \mapsto \|\widehat{\bm{u}} - \bm{u}\|_2^2$ is integrable under any
multivariate Gaussian distribution $\mathcal{N}(\bm{m}, \bm{S})$. -/
theorem integrable_sqErrorLoss_multivariateGaussian (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    Integrable (fun u ↦ sqErrorLoss u u_hat) (multivariateGaussian m S) := by
  have hid : MemLp (fun u : EuclideanSpace ℝ R ↦ u) 2 (multivariateGaussian m S) :=
    (isGaussian_multivariateGaussian (μ := m) (S := S)).hasGaussianLaw_id.memLp_two
  have hdiff : MemLp (fun u : EuclideanSpace ℝ R ↦ u_hat - u) 2 (multivariateGaussian m S) :=
    (memLp_const u_hat).sub hid
  simpa only [sqErrorLoss_def] using hdiff.norm.integrable_sq

/-- Pythagorean decomposition of expected squared-error loss under a multivariate Gaussian
distribution $\mathcal{N}(\bm{m}, \bm{S})$:
$\mathbb{E}[\|\widehat{\bm{u}} - \bm{u}\|_2^2] = \|\widehat{\bm{u}} - \bm{m}\|_2^2 +
  \mathbb{E}[\|\bm{m} - \bm{u}\|_2^2]$. -/
theorem integral_sqErrorLoss_multivariateGaussian (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫ u, sqErrorLoss u u_hat ∂(multivariateGaussian m S) =
      ‖u_hat - m‖ ^ 2 + ∫ u, ‖m - u‖ ^ 2 ∂(multivariateGaussian m S) := by
  have hid_int : Integrable (fun u : EuclideanSpace ℝ R ↦ u) (multivariateGaussian m S) :=
    (isGaussian_multivariateGaussian (μ := m) (S := S)).hasGaussianLaw_id.integrable
  have hdiff_int : Integrable (fun u : EuclideanSpace ℝ R ↦ m - u) (multivariateGaussian m S) :=
    (integrable_const m).sub hid_int
  have hsq_int : Integrable (fun u ↦ ‖m - u‖ ^ 2) (multivariateGaussian m S) := by
    simpa only [sqErrorLoss_def] using integrable_sqErrorLoss_multivariateGaussian m m S
  have hcross_int : Integrable (fun u ↦ 2 * ⟪u_hat - m, m - u⟫_ℝ) (multivariateGaussian m S) :=
    (((innerSL ℝ (u_hat - m)).integrable_comp hdiff_int)).const_mul 2
  have hcross_zero :
      ∫ u, 2 * ⟪u_hat - m, m - u⟫_ℝ ∂(multivariateGaussian m S) = 0 := by
    rw [integral_const_mul]
    have hlin : ∫ u, ⟪u_hat - m, m - u⟫_ℝ ∂(multivariateGaussian m S) =
        ⟪u_hat - m, ∫ u, (m - u) ∂(multivariateGaussian m S)⟫_ℝ :=
      (innerSL ℝ (u_hat - m)).integral_comp_comm hdiff_int
    rw [hlin, integral_sub_multivariateGaussian, inner_zero_right, mul_zero]
  have hadd_int : Integrable (fun u ↦ ‖u_hat - m‖ ^ 2 +
    ‖m - u‖ ^ 2) (multivariateGaussian m S) := by
    simpa only [Pi.add_def] using (integrable_const (‖u_hat - m‖ ^ 2)).add hsq_int
  have hexp : (fun u ↦ sqErrorLoss u u_hat) =
      fun u ↦ ‖u_hat - m‖ ^ 2 + ‖m - u‖ ^ 2 + 2 * ⟪u_hat - m, m - u⟫_ℝ :=
    funext fun u ↦ by rw [sqErrorLoss_def, sqErrorLoss_expand u u_hat m]
  rw [hexp, integral_add hadd_int hcross_int,
    integral_add (integrable_const _) hsq_int, integral_const, probReal_univ, one_smul,
    hcross_zero, add_zero]

/-- Exact trace identity for the expected squared deviation around the mean under a multivariate
Gaussian law $\mathcal{N}(\bm{m}, \bm{S})$ with $\bm{S} \succeq 0$:
$\mathbb{E}[\|\bm{m} - \bm{u}\|_2^2] = \mathrm{tr}(\bm{S})$. -/
theorem integral_norm_sub_sq_multivariateGaussian (m : EuclideanSpace ℝ R)
    {S : Matrix R R ℝ} (hS : S.PosSemidef) :
    ∫ u, ‖m - u‖ ^ 2 ∂(multivariateGaussian m S) = S.trace := by
  have hmem : MemLp id 2 (multivariateGaussian m S) :=
    (isGaussian_multivariateGaussian (μ := m) (S := S)).hasGaussianLaw_id.memLp_two
  have htau := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian m S) hmem m
  simp_rw [norm_sub_rev m]
  rw [htau, integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS]

/-- Closed-form expected squared-error loss under $\mathcal{N}(\bm{m}, \bm{S})$ with
$\bm{S} \succeq 0$: $\mathbb{E}[\|\widehat{\bm{u}} - \bm{u}\|_2^2] =
  \|\widehat{\bm{u}} - \bm{m}\|_2^2 + \mathrm{tr}(\bm{S})$. -/
theorem integral_sqErrorLoss_multivariateGaussian_eq_add_trace (m u_hat : EuclideanSpace ℝ R)
    {S : Matrix R R ℝ} (hS : S.PosSemidef) :
    ∫ u, sqErrorLoss u u_hat ∂(multivariateGaussian m S) = ‖u_hat - m‖ ^ 2 + S.trace := by
  rw [integral_sqErrorLoss_multivariateGaussian, integral_norm_sub_sq_multivariateGaussian m hS]

/-- Pointwise optimality: the mean $\bm{m}$ minimizes expected squared-error loss under
$\mathcal{N}(\bm{m}, \bm{S})$. -/
theorem integral_sqErrorLoss_multivariateGaussian_le (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫ u, sqErrorLoss u m ∂(multivariateGaussian m S) ≤
      ∫ u, sqErrorLoss u u_hat ∂(multivariateGaussian m S) := by
  rw [integral_sqErrorLoss_multivariateGaussian m u_hat S]
  simp only [sqErrorLoss_def]
  linarith [sq_nonneg ‖u_hat - m‖]

/-- Uniqueness of the minimizer: expected squared-error loss under $\mathcal{N}(\bm{m}, \bm{S})$
attains its minimum at $\widehat{\bm{u}}$ if and only if $\widehat{\bm{u}} = \bm{m}$. -/
theorem integral_sqErrorLoss_multivariateGaussian_eq_iff (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫ u, sqErrorLoss u u_hat ∂(multivariateGaussian m S) =
        ∫ u, sqErrorLoss u m ∂(multivariateGaussian m S) ↔
      u_hat = m := by
  rw [integral_sqErrorLoss_multivariateGaussian m u_hat S]
  simp only [sqErrorLoss_def, add_eq_right, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Bridge between the `ℝ≥0∞` Lebesgue integral of `sqErrorLossENN` and the Bochner integral of
`sqErrorLoss` under any multivariate Gaussian measure. -/
theorem lintegral_sqErrorLossENN_multivariateGaussian (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫⁻ u, sqErrorLossENN u u_hat ∂(multivariateGaussian m S) =
      ENNReal.ofReal (∫ u, sqErrorLoss u u_hat ∂(multivariateGaussian m S)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sqErrorLoss_multivariateGaussian m u_hat S)
    (Filter.Eventually.of_forall fun u ↦ sqErrorLoss_nonneg u u_hat)]
  rfl

/-- `ℝ≥0∞` optimality of the mean $\bm{m}$ under $\mathcal{N}(\bm{m}, \bm{S})$. -/
theorem lintegral_sqErrorLossENN_multivariateGaussian_le (m u_hat : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫⁻ u, sqErrorLossENN u m ∂(multivariateGaussian m S) ≤
      ∫⁻ u, sqErrorLossENN u u_hat ∂(multivariateGaussian m S) := by
  rw [lintegral_sqErrorLossENN_multivariateGaussian, lintegral_sqErrorLossENN_multivariateGaussian]
  exact ENNReal.ofReal_le_ofReal (integral_sqErrorLoss_multivariateGaussian_le m u_hat S)

/-- `ℝ≥0∞` infimum characterization: the mean $\bm{m}$ attains the infimum of posterior expected
`sqErrorLossENN` over all $\widehat{\bm{u}} \in \mathbb{R}^R$. -/
theorem lintegral_sqErrorLossENN_multivariateGaussian_eq_iInf (m : EuclideanSpace ℝ R)
    (S : Matrix R R ℝ) :
    ∫⁻ u, sqErrorLossENN u m ∂(multivariateGaussian m S) =
      ⨅ u_hat, ∫⁻ u, sqErrorLossENN u u_hat ∂(multivariateGaussian m S) :=
  le_antisymm
    (le_iInf fun u_hat ↦ lintegral_sqErrorLossENN_multivariateGaussian_le m u_hat S)
    (iInf_le _ m)

end SquaredErrorLoss

/-! ### Posterior mean and conditional expectation identities -/

section PosteriorMeanAndCondExp

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R] [Fintype V]

/-- Almost everywhere under the marginal observation law, the mean of the Bayes posterior kernel
for `visitLikelihoodKernel` equals `posteriorMean`. -/
theorem integral_posterior_visitLikelihoodKernel_ae {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    ∀ᵐ y ∂(visitLikelihoodKernel σ B X_i b_i ∘ₘ
        multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)),
      ∫ u, u ∂(posterior (visitLikelihoodKernel σ B X_i b_i)
          (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) y) =
        posteriorMean W ρ τ_u σ B X_i b_i y := by
  filter_upwards [posterior_visitLikelihoodKernel hQ hτ hσ B X_i b_i] with y hy
  rw [hy, posteriorDeviationKernel_apply, integral_id_multivariateGaussian]

/-- Almost everywhere under the marginal visit law (fixed-`b_i` model), the expectation under
`condDistrib` of $\bm{u}_i$ given $\{\bm{Y}_{it}\}$ equals `posteriorMean`. -/
theorem integral_condDistrib_deviation_fixed_intercept_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      ∫ v, v ∂(condDistrib u (fun ω t ↦ Y t ω) P y) =
        posteriorMean W ρ τ_u σ B X_i b_i y := by
  filter_upwards [condDistrib_deviation_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep hY]
    with y hy
  rw [hy, posteriorDeviationKernel_apply, integral_id_multivariateGaussian]

/-- Almost everywhere under the marginal law of $(\{\bm{Y}_{it}\}, b_i)$ in `NormativeHierarchy`,
the expectation under `condDistrib` of $\bm{u}_i$ given $(\{\bm{Y}_{it}\}, b_i)$ equals
`posteriorMean`. -/
theorem integral_condDistrib_deviation_normativeHierarchy_ae {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω))),
      ∫ v, v ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) =
        posteriorMean W ρ τ_u σ B (X i) p.2 p.1 := by
  filter_upwards [condDistrib_deviation_normativeHierarchy hModel hτ hσ i] with p hp
  rw [hp, posteriorDeviationKernelJoint_apply, integral_id_multivariateGaussian]

/-- Conditional expectation identity (fixed-`b_i` model):
$\mathbb{E}(\bm{u}_i \mid \{\bm{Y}_{it}\}_{t \in V}) = \bm{m}_i(\bm{Y}_i)$ almost surely. -/
theorem condExp_deviation_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_meas : Measurable (fun ω t ↦ Y t ω)) :
    P[u | MeasurableSpace.comap (fun ω t ↦ Y t ω) inferInstance] =ᵐ[P]
      fun ω ↦ posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω) := by
  have hu_int : Integrable u P := hu.hasGaussianLaw.integrable
  have hce := condExp_ae_eq_integral_condDistrib' hY_meas hu_int
  have hae : ∀ᵐ ω ∂P,
      ∫ v, v ∂(condDistrib u (fun ω' t ↦ Y t ω') P (fun t ↦ Y t ω)) =
        posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω) :=
    ae_of_ae_map hY_meas.aemeasurable
      (integral_condDistrib_deviation_fixed_intercept_ae hQ hτ hσ B X_i b_i hu hε hIndep hY)
  exact hce.trans hae

/-- Conditional expectation identity (full `NormativeHierarchy`):
$\mathbb{E}(\bm{u}_i \mid \{\bm{Y}_{it}\}_{t \in T_i}, b_i) = \bm{m}_i(\bm{Y}_i, b_i)$ almost
surely. -/
theorem condExp_deviation_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)]
    (hYb_meas : Measurable (fun ω ↦ (fun t ↦ Y i t ω, b i ω))) :
    P[u i | MeasurableSpace.comap (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) inferInstance] =ᵐ[P]
      fun ω ↦ posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω) := by
  have hu_int : Integrable (u i) P := (hModel.hasLaw_deviation i).hasGaussianLaw.integrable
  have hce := condExp_ae_eq_integral_condDistrib' hYb_meas hu_int
  have hae : ∀ᵐ ω ∂P,
      ∫ v, v ∂(condDistrib (u i) (fun ω' ↦ (fun t ↦ Y i t ω', b i ω')) P
          (fun t ↦ Y i t ω, b i ω)) =
        posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω) :=
    ae_of_ae_map hYb_meas.aemeasurable
      (integral_condDistrib_deviation_normativeHierarchy_ae hModel hτ hσ i)
  exact hce.trans hae

end PosteriorMeanAndCondExp

/-! ### Corollary 1 and Supplementary Proposition S4: Bayes optimality -/

section BayesOptimality

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R] [Fintype V]

/-- **Corollary 1 (`\label{cor:bayes_estimator}`, argmin posterior risk)**:
The posterior mean `posteriorMean` is a measurable argmin estimator for `sqErrorLossENN` under
`visitLikelihoodKernel` and the CAR Gaussian prior $\mathcal{N}(\bm{0}, \tau_u^2
\bm{Q}(\rho)^{-1})$. -/
theorem isArgminEstimator_posteriorMean {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    IsArgminEstimator sqErrorLossENN (visitLikelihoodKernel σ B X_i b_i)
      (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹))
      (posteriorMean W ρ τ_u σ B X_i b_i) where
  measurable := measurable_posteriorMean W ρ τ_u σ B X_i b_i
  property := by
    filter_upwards [posterior_visitLikelihoodKernel hQ hτ hσ B X_i b_i] with y hy
    rw [hy, posteriorDeviationKernel_apply]
    exact lintegral_sqErrorLossENN_multivariateGaussian_eq_iInf _ _

/-- **Corollary 1 (`\label{cor:bayes_estimator}`, Bayes estimator)**:
The deterministic decision rule given by `posteriorMean` is a Bayes estimator for `sqErrorLossENN`
with respect to `visitLikelihoodKernel` and prior $\mathcal{N}(\bm{0}, \tau_u^2
\bm{Q}(\rho)^{-1})$. -/
theorem isBayesEstimator_posteriorMean {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    IsBayesEstimator sqErrorLossENN (visitLikelihoodKernel σ B X_i b_i)
      (Kernel.deterministic (posteriorMean W ρ τ_u σ B X_i b_i)
        (measurable_posteriorMean W ρ τ_u σ B X_i b_i))
      (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) :=
  (isArgminEstimator_posteriorMean hQ hτ hσ B X_i b_i).isBayesEstimator
    measurable_sqErrorLossENN_uncurry

/-! #### Shared private reduction for `condDistrib`-based Bayes optimality -/

omit [DecidableEq R] in
private lemma lintegral_sqErrorLossENN_eq_lintegral_condDistrib {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {u : Ω → EuclideanSpace ℝ R} (hX : AEMeasurable X P) (hu : AEMeasurable u P)
    {f : β → EuclideanSpace ℝ R} (hf : Measurable f) :
    ∫⁻ ω, sqErrorLossENN (u ω) (f (X ω)) ∂P =
      ∫⁻ x, ∫⁻ v, sqErrorLossENN v (f x) ∂(condDistrib u X P x) ∂(P.map X) := by
  have hloss : Measurable (fun p : β × EuclideanSpace ℝ R ↦ sqErrorLossENN p.2 (f p.1)) := by
    simp_rw [sqErrorLossENN_def]
    fun_prop
  have hmap := lintegral_map' hloss.aemeasurable (hX.prodMk hu)
  rw [← compProd_map_condDistrib hX hu, Measure.lintegral_compProd hloss] at hmap
  exact hmap.symm

private lemma lintegral_sqErrorLossENN_le_of_condDistrib_gaussian {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {u : Ω → EuclideanSpace ℝ R} {m : β → EuclideanSpace ℝ R} {S : Matrix R R ℝ}
    (hX : AEMeasurable X P) (hu : AEMeasurable u P) (hm : Measurable m)
    (hcd : ∀ᵐ x ∂(P.map X), condDistrib u X P x = multivariateGaussian (m x) S)
    {u_hat : β → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat) :
    ∫⁻ ω, sqErrorLossENN (u ω) (m (X ω)) ∂P ≤
      ∫⁻ ω, sqErrorLossENN (u ω) (u_hat (X ω)) ∂P := by
  rw [lintegral_sqErrorLossENN_eq_lintegral_condDistrib hX hu hm,
    lintegral_sqErrorLossENN_eq_lintegral_condDistrib hX hu hu_hat]
  refine lintegral_mono_ae ?_
  filter_upwards [hcd] with x hx
  rw [hx]
  exact lintegral_sqErrorLossENN_multivariateGaussian_le (m x) (u_hat x) S

private lemma integrable_and_integral_sqErrorLoss_posterior_of_condDistrib {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {u : Ω → EuclideanSpace ℝ R} {m : β → EuclideanSpace ℝ R} {S : Matrix R R ℝ}
    (hX : AEMeasurable X P) (hu : AEMeasurable u P) (hm : Measurable m) (hS : S.PosSemidef)
    (hcd : ∀ᵐ x ∂(P.map X), condDistrib u X P x = multivariateGaussian (m x) S) :
    Integrable (fun ω ↦ sqErrorLoss (u ω) (m (X ω))) P ∧
      ∫ ω, sqErrorLoss (u ω) (m (X ω)) ∂P = S.trace := by
  have hmeas : AEMeasurable (fun ω ↦ sqErrorLoss (u ω) (m (X ω))) P := by
    simp_rw [sqErrorLoss_def]
    exact (((hm.comp_aemeasurable hX : AEMeasurable (fun ω ↦ m (X ω)) P).aestronglyMeasurable.sub
      hu.aestronglyMeasurable).norm.pow 2).aemeasurable
  have hlint : ∫⁻ ω, sqErrorLossENN (u ω) (m (X ω)) ∂P = ENNReal.ofReal S.trace := by
    rw [lintegral_sqErrorLossENN_eq_lintegral_condDistrib hX hu hm]
    have hcongr : (fun x ↦ ∫⁻ v, sqErrorLossENN v (m x) ∂(condDistrib u X P x)) =ᵐ[P.map X]
        fun _ ↦ ENNReal.ofReal S.trace := by
      filter_upwards [hcd] with x hx
      rw [hx, lintegral_sqErrorLossENN_multivariateGaussian,
        integral_sqErrorLoss_multivariateGaussian_eq_add_trace (m x) (m x) hS,
        sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [lintegral_congr_ae hcongr, lintegral_const,
      Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
  have hfin : HasFiniteIntegral (fun ω ↦ sqErrorLoss (u ω) (m (X ω))) P := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ sqErrorLoss_nonneg _ _)]
    change ∫⁻ ω, sqErrorLossENN (u ω) (m (X ω)) ∂P < ⊤
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ sqErrorLoss (u ω) (m (X ω))) P :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  have htrace_nonneg : 0 ≤ S.trace := hS.trace_nonneg
  have hint_eq : ∫ ω, sqErrorLoss (u ω) (m (X ω)) ∂P = S.trace := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ sqErrorLoss_nonneg _ _)
    have h2 : ENNReal.ofReal (∫ ω, sqErrorLoss (u ω) (m (X ω)) ∂P) = ENNReal.ofReal S.trace := by
      simpa only [sqErrorLossENN_eq_ofReal] using h1.trans hlint
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ sqErrorLoss_nonneg _ _)
      htrace_nonneg).mp h2
  exact ⟨hint, hint_eq⟩

private lemma integral_sqErrorLoss_pythagorean_of_condDistrib {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {u : Ω → EuclideanSpace ℝ R} {m : β → EuclideanSpace ℝ R} {S : Matrix R R ℝ}
    (hX : AEMeasurable X P) (hu_mem : MemLp u 2 P) (hm : Measurable m) (hS : S.PosSemidef)
    (hcd : ∀ᵐ x ∂(P.map X), condDistrib u X P x = multivariateGaussian (m x) S)
    {u_hat : β → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (X ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u ω) (u_hat (X ω)) ∂P =
      ∫ ω, ‖u_hat (X ω) - m (X ω)‖ ^ 2 ∂P + ∫ ω, sqErrorLoss (u ω) (m (X ω)) ∂P := by
  have hu : AEMeasurable u P := hu_mem.aestronglyMeasurable.aemeasurable
  have ⟨hpost_int, hpost_eq⟩ :=
    integrable_and_integral_sqErrorLoss_posterior_of_condDistrib hX hu hm hS hcd
  have hdiff_aem : AEMeasurable (fun ω ↦ m (X ω) - u ω) P :=
    (hm.comp_aemeasurable hX : AEMeasurable (fun ω ↦ m (X ω)) P).sub hu
  have hdiff_mem : MemLp (fun ω ↦ m (X ω) - u ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm hdiff_aem.aestronglyMeasurable).mpr
      (by simpa only [sqErrorLoss_def] using hpost_int)
  have hm_mem : MemLp (fun ω ↦ m (X ω)) 2 P :=
    (hdiff_mem.add hu_mem).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by rw [Pi.add_apply, sub_add_cancel])
  have hu_hat_mem : MemLp (fun ω ↦ u_hat (X ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (hu_hat.comp_aemeasurable hX).aestronglyMeasurable).mpr hu_hat_int
  have hloss_int : Integrable (fun ω ↦ sqErrorLoss (u ω) (u_hat (X ω))) P := by
    simpa only [sqErrorLoss_def, Pi.sub_apply] using (hu_hat_mem.sub hu_mem).norm.integrable_sq
  have hloss_meas : Measurable (fun p : β × EuclideanSpace ℝ R ↦ sqErrorLoss p.2 (u_hat p.1)) := by
    simp_rw [sqErrorLoss_def]
    fun_prop
  have hloss_map_int : Integrable (fun p : β × EuclideanSpace ℝ R ↦ sqErrorLoss p.2 (u_hat p.1))
      ((P.map X) ⊗ₘ condDistrib u X P) := by
    rw [compProd_map_condDistrib hX hu]
    exact (integrable_map_measure hloss_meas.aestronglyMeasurable (hX.prodMk hu)).mpr hloss_int
  have hdiff_map_int : Integrable (fun x : β ↦ ‖u_hat x - m x‖ ^ 2) (P.map X) := by
    refine (integrable_map_measure ?_ hX).mpr ?_
    · exact (((continuous_pow 2).comp continuous_norm).measurable.comp
        (hu_hat.sub hm)).aestronglyMeasurable
    · simpa only [Pi.sub_apply, Function.comp_def] using
        (hu_hat_mem.sub hm_mem).norm.integrable_sq
  have h1 : ∫ ω, sqErrorLoss (u ω) (u_hat (X ω)) ∂P =
      ∫ x, (∫ v, sqErrorLoss v (u_hat x) ∂(condDistrib u X P x)) ∂(P.map X) := by
    have hmap := integral_map (hX.prodMk hu) hloss_meas.aestronglyMeasurable
    rw [← compProd_map_condDistrib hX hu, Measure.integral_compProd hloss_map_int] at hmap
    exact hmap.symm
  have hcongr : (fun x ↦ ∫ v, sqErrorLoss v (u_hat x) ∂(condDistrib u X P x)) =ᵐ[P.map X]
      fun x ↦ ‖u_hat x - m x‖ ^ 2 + S.trace := by
    filter_upwards [hcd] with x hx
    rw [hx, integral_sqErrorLoss_multivariateGaussian_eq_add_trace (m x) (u_hat x) hS]
  have h2 : ∫ x, ‖u_hat x - m x‖ ^ 2 ∂(P.map X) = ∫ ω, ‖u_hat (X ω) - m (X ω)‖ ^ 2 ∂P :=
    integral_map hX
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        (hu_hat.sub hm)).aestronglyMeasurable
  have hprobX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [h1, integral_congr_ae hcongr, integral_add hdiff_map_int (integrable_const S.trace),
    integral_const, probReal_univ, one_smul, h2, hpost_eq]

private lemma integral_sqErrorLoss_eq_iff_of_condDistrib {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {u : Ω → EuclideanSpace ℝ R} {m : β → EuclideanSpace ℝ R} {S : Matrix R R ℝ}
    (hX : AEMeasurable X P) (hu_mem : MemLp u 2 P) (hm : Measurable m) (hS : S.PosSemidef)
    (hcd : ∀ᵐ x ∂(P.map X), condDistrib u X P x = multivariateGaussian (m x) S)
    {u_hat : β → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (X ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u ω) (u_hat (X ω)) ∂P = ∫ ω, sqErrorLoss (u ω) (m (X ω)) ∂P ↔
      (fun ω ↦ u_hat (X ω)) =ᵐ[P] (fun ω ↦ m (X ω)) := by
  have hu : AEMeasurable u P := hu_mem.aestronglyMeasurable.aemeasurable
  have ⟨hpost_int, _⟩ :=
    integrable_and_integral_sqErrorLoss_posterior_of_condDistrib hX hu hm hS hcd
  have hdiff_aem : AEMeasurable (fun ω ↦ m (X ω) - u ω) P :=
    (hm.comp_aemeasurable hX : AEMeasurable (fun ω ↦ m (X ω)) P).sub hu
  have hdiff_mem : MemLp (fun ω ↦ m (X ω) - u ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm hdiff_aem.aestronglyMeasurable).mpr
      (by simpa only [sqErrorLoss_def] using hpost_int)
  have hm_mem : MemLp (fun ω ↦ m (X ω)) 2 P :=
    (hdiff_mem.add hu_mem).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by rw [Pi.add_apply, sub_add_cancel])
  have hu_hat_mem : MemLp (fun ω ↦ u_hat (X ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (hu_hat.comp_aemeasurable hX).aestronglyMeasurable).mpr hu_hat_int
  have hsq_int : Integrable (fun ω ↦ ‖u_hat (X ω) - m (X ω)‖ ^ 2) P := by
    simpa only [Pi.sub_apply] using (hu_hat_mem.sub hm_mem).norm.integrable_sq
  rw [integral_sqErrorLoss_pythagorean_of_condDistrib hX hu_mem hm hS hcd hu_hat hu_hat_int,
    add_eq_right,
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hsq_int]
  constructor
  · intro h0
    filter_upwards [h0] with ω hω
    simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using hω
  · intro heq
    filter_upwards [heq] with ω hω
    simp [hω]

/-! #### Pointwise posterior expected loss decomposition and optimality (`condDistrib`) -/

/-- **Supplementary Proposition S4 (`\label{prop:s_bayes_optimal}`, fixed-`b_i` pointwise
Pythagorean decomposition)**:
Almost everywhere under the marginal visit law, the posterior expected squared-error loss decomposes
as $R(\widehat{\bm{u}}_i) = \|\widehat{\bm{u}}_i - \bm{m}_i\|_2^2 + R(\bm{m}_i)$. -/
theorem condDistrib_sqErrorLoss_pythagorean_fixed_intercept_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)), ∀ u_hat : EuclideanSpace ℝ R,
      ∫ v, sqErrorLoss v u_hat ∂(condDistrib u (fun ω t ↦ Y t ω) P y) =
        ‖u_hat - posteriorMean W ρ τ_u σ B X_i b_i y‖ ^ 2 +
          ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B X_i b_i y)
            ∂(condDistrib u (fun ω t ↦ Y t ω) P y) := by
  filter_upwards [condDistrib_deviation_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep hY]
    with y hy u_hat
  rw [hy, posteriorDeviationKernel_apply, integral_sqErrorLoss_multivariateGaussian]
  rfl

/-- **Supplementary Proposition S4 (fixed-`b_i` pointwise optimality and uniqueness)**:
Almost everywhere under the marginal visit law, `posteriorMean` uniquely minimizes posterior
expected squared-error loss. -/
theorem condDistrib_sqErrorLoss_optimal_fixed_intercept_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (u_hat : (V → EuclideanSpace ℝ R) → EuclideanSpace ℝ R) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B X_i b_i y)
          ∂(condDistrib u (fun ω t ↦ Y t ω) P y) ≤
        ∫ v, sqErrorLoss v (u_hat y) ∂(condDistrib u (fun ω t ↦ Y t ω) P y) ∧
      (∫ v, sqErrorLoss v (u_hat y) ∂(condDistrib u (fun ω t ↦ Y t ω) P y) =
          ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B X_i b_i y)
            ∂(condDistrib u (fun ω t ↦ Y t ω) P y) ↔
        u_hat y = posteriorMean W ρ τ_u σ B X_i b_i y) := by
  filter_upwards [condDistrib_deviation_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep hY]
    with y hy
  rw [hy, posteriorDeviationKernel_apply]
  exact ⟨integral_sqErrorLoss_multivariateGaussian_le _ _ _,
    integral_sqErrorLoss_multivariateGaussian_eq_iff _ _ _⟩

/-- **Supplementary Proposition S4 (`\label{prop:s_bayes_optimal}`, full `NormativeHierarchy`
pointwise Pythagorean decomposition)**:
Almost everywhere under the marginal law of $(\{\bm{Y}_{it}\}, b_i)$, the posterior expected
squared-error loss decomposes as
$R(\widehat{\bm{u}}_i) = \|\widehat{\bm{u}}_i - \bm{m}_i\|_2^2 + R(\bm{m}_i)$. -/
theorem condDistrib_sqErrorLoss_pythagorean_normativeHierarchy_ae {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω))), ∀ u_hat : EuclideanSpace ℝ R,
      ∫ v, sqErrorLoss v u_hat ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) =
        ‖u_hat - posteriorMean W ρ τ_u σ B (X i) p.2 p.1‖ ^ 2 +
          ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B (X i) p.2 p.1)
            ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) := by
  filter_upwards [condDistrib_deviation_normativeHierarchy hModel hτ hσ i] with p hp u_hat
  rw [hp, posteriorDeviationKernelJoint_apply, integral_sqErrorLoss_multivariateGaussian]
  rfl

/-- **Supplementary Proposition S4 (full `NormativeHierarchy` pointwise optimality and
uniqueness)**:
Almost everywhere under the marginal law of $(\{\bm{Y}_{it}\}, b_i)$, `posteriorMean` uniquely
minimizes posterior expected squared-error loss. -/
theorem condDistrib_sqErrorLoss_optimal_normativeHierarchy_ae {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)]
    (u_hat : (T i → EuclideanSpace ℝ R) × ℝ → EuclideanSpace ℝ R) :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω))),
      ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B (X i) p.2 p.1)
          ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) ≤
        ∫ v, sqErrorLoss v (u_hat p)
          ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) ∧
      (∫ v, sqErrorLoss v (u_hat p)
            ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) =
          ∫ v, sqErrorLoss v (posteriorMean W ρ τ_u σ B (X i) p.2 p.1)
            ∂(condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p) ↔
        u_hat p = posteriorMean W ρ τ_u σ B (X i) p.2 p.1) := by
  filter_upwards [condDistrib_deviation_normativeHierarchy hModel hτ hσ i] with p hp
  rw [hp, posteriorDeviationKernelJoint_apply]
  exact ⟨integral_sqErrorLoss_multivariateGaussian_le _ _ _,
    integral_sqErrorLoss_multivariateGaussian_eq_iff _ _ _⟩

/-! #### Global Bayes risk optimality (`lintegral` and $L^2$ Bochner forms) -/

omit [Fintype V] in
private lemma aemeasurable_visits_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite V] {P : Measure Ω} {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    AEMeasurable (fun ω t ↦ Y t ω) P :=
  aemeasurable_pi_iff.mpr fun t ↦ by
    simp_rw [hY t, normativeVectorResponse_def]
    exact (aemeasurable_const.add hu.aemeasurable).add (hε t).aemeasurable

private lemma condDistrib_deviation_fixed_intercept_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      condDistrib u (fun ω t ↦ Y t ω) P y =
        multivariateGaussian (posteriorMean W ρ τ_u σ B X_i b_i y)
          (posteriorCov W ρ τ_u σ (Fintype.card V)) := by
  filter_upwards [condDistrib_deviation_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep hY]
    with y hy
  simpa only [posteriorDeviationKernel_apply] using hy

private lemma aemeasurable_visits_intercept_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) [Finite (T i)] :
    AEMeasurable (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P := by
  have hb := (hModel.hasLaw_intercept i).aemeasurable
  have hu := (hModel.hasLaw_deviation i).aemeasurable
  have hY : AEMeasurable (fun ω t ↦ Y i t ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ by
      simp_rw [hModel.response_eq i t, normativeVectorResponse_def]
      exact ((aemeasurable_const.add (hb.smul measurable_const.aemeasurable)).add hu).add
        (hModel.hasLaw_residual i t).aemeasurable
  exact hY.prodMk hb

private lemma condDistrib_deviation_normativeHierarchy_gaussian {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω))),
      condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P p =
        multivariateGaussian (posteriorMean W ρ τ_u σ B (X i) p.2 p.1)
          (posteriorCov W ρ τ_u σ (Fintype.card (T i))) := by
  filter_upwards [condDistrib_deviation_normativeHierarchy hModel hτ hσ i] with p hp
  simpa only [posteriorDeviationKernelJoint_apply] using hp

/-- **Global Bayes risk optimality (`lintegral` form, fixed-`b_i` model)**:
Without any integrability assumption on `u_hat`, the posterior mean minimizes integrated squared
error loss over all measurable estimators $\widehat{\bm{u}}(\bm{Y}_i)$. -/
theorem lintegral_sqErrorLossENN_posteriorMean_le_fixed_intercept {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    {u_hat : (V → EuclideanSpace ℝ R) → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat) :
    ∫⁻ ω, sqErrorLossENN (u ω) (posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) ∂P ≤
      ∫⁻ ω, sqErrorLossENN (u ω) (u_hat (fun t ↦ Y t ω)) ∂P :=
  lintegral_sqErrorLossENN_le_of_condDistrib_gaussian
    (aemeasurable_visits_fixed_intercept B X_i b_i hu hε hY) hu.aemeasurable
    (measurable_posteriorMean W ρ τ_u σ B X_i b_i)
    (condDistrib_deviation_fixed_intercept_gaussian hQ hτ hσ B X_i b_i hu hε hIndep hY) hu_hat

/-- **Global Bayes risk optimality (`lintegral` form, full `NormativeHierarchy`)**:
Without any integrability assumption on `u_hat`, the posterior mean minimizes integrated squared
error loss over all measurable estimators $\widehat{\bm{u}}(\bm{Y}_i, b_i)$. -/
theorem lintegral_sqErrorLossENN_posteriorMean_le_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)]
    {u_hat : (T i → EuclideanSpace ℝ R) × ℝ → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat) :
    ∫⁻ ω, sqErrorLossENN (u i ω)
        (posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) ∂P ≤
      ∫⁻ ω, sqErrorLossENN (u i ω) (u_hat (fun t ↦ Y i t ω, b i ω)) ∂P :=
  lintegral_sqErrorLossENN_le_of_condDistrib_gaussian
    (aemeasurable_visits_intercept_normativeHierarchy hModel i)
    (hModel.hasLaw_deviation i).aemeasurable
    (measurable_posteriorMean_joint W ρ τ_u σ B (X i))
    (condDistrib_deviation_normativeHierarchy_gaussian hModel hτ hσ i) hu_hat

/-- Exact global Bayes risk of the posterior mean (fixed-`b_i` model):
$\mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2] = \mathrm{tr}(\bm{S}_i)$. -/
theorem integral_sqErrorLoss_posteriorMean_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    ∫ ω, sqErrorLoss (u ω) (posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) ∂P =
      (posteriorCov W ρ τ_u σ (Fintype.card V)).trace :=
  (integrable_and_integral_sqErrorLoss_posterior_of_condDistrib
    (aemeasurable_visits_fixed_intercept B X_i b_i hu hε hY) hu.aemeasurable
    (measurable_posteriorMean W ρ τ_u σ B X_i b_i)
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).posSemidef
    (condDistrib_deviation_fixed_intercept_gaussian hQ hτ hσ B X_i b_i hu hε hIndep hY)).2

/-- **Global $L^2$ Pythagorean decomposition (fixed-`b_i` model)**:
For any measurable square-integrable estimator $\widehat{\bm{u}}(\bm{Y}_i)$,
$\mathbb{E}[\|\widehat{\bm{u}} - \bm{u}_i\|_2^2] =
  \mathbb{E}[\|\widehat{\bm{u}} - \bm{m}_i\|_2^2] + \mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2]$. -/
theorem integral_sqErrorLoss_pythagorean_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    {u_hat : (V → EuclideanSpace ℝ R) → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (fun t ↦ Y t ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u ω) (u_hat (fun t ↦ Y t ω)) ∂P =
      ∫ ω, ‖u_hat (fun t ↦ Y t ω) - posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)‖ ^ 2 ∂P +
        ∫ ω, sqErrorLoss (u ω) (posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) ∂P :=
  integral_sqErrorLoss_pythagorean_of_condDistrib
    (aemeasurable_visits_fixed_intercept B X_i b_i hu hε hY) hu.hasGaussianLaw.memLp_two
    (measurable_posteriorMean W ρ τ_u σ B X_i b_i)
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).posSemidef
    (condDistrib_deviation_fixed_intercept_gaussian hQ hτ hσ B X_i b_i hu hε hIndep hY)
    hu_hat hu_hat_int

/-- **Global $L^2$ Bayes optimality and a.e. uniqueness (fixed-`b_i` model)**:
For any measurable square-integrable estimator $\widehat{\bm{u}}(\bm{Y}_i)$,
$\mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2] \le \mathbb{E}[\|\widehat{\bm{u}} - \bm{u}_i\|_2^2]$
with equality if and only if $\widehat{\bm{u}}(\bm{Y}_i) = \bm{m}_i(\bm{Y}_i)$ almost surely. -/
theorem integral_sqErrorLoss_eq_posteriorMean_iff_fixed_intercept {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    {u_hat : (V → EuclideanSpace ℝ R) → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (fun t ↦ Y t ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u ω) (posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) ∂P ≤
        ∫ ω, sqErrorLoss (u ω) (u_hat (fun t ↦ Y t ω)) ∂P ∧
      (∫ ω, sqErrorLoss (u ω) (u_hat (fun t ↦ Y t ω)) ∂P =
          ∫ ω, sqErrorLoss (u ω) (posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) ∂P ↔
        (fun ω ↦ u_hat (fun t ↦ Y t ω)) =ᵐ[P]
          fun ω ↦ posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)) := by
  refine ⟨?_, integral_sqErrorLoss_eq_iff_of_condDistrib
    (aemeasurable_visits_fixed_intercept B X_i b_i hu hε hY) hu.hasGaussianLaw.memLp_two
    (measurable_posteriorMean W ρ τ_u σ B X_i b_i)
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).posSemidef
    (condDistrib_deviation_fixed_intercept_gaussian hQ hτ hσ B X_i b_i hu hε hIndep hY)
    hu_hat hu_hat_int⟩
  rw [integral_sqErrorLoss_pythagorean_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep hY
    hu_hat hu_hat_int]
  linarith [integral_nonneg (μ := P) fun ω ↦
    sq_nonneg ‖u_hat (fun t ↦ Y t ω) - posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ Y t ω)‖]

/-- Exact global Bayes risk of the posterior mean under the full `NormativeHierarchy`:
$\mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2] = \mathrm{tr}(\bm{S}_i)$. -/
theorem integral_sqErrorLoss_posteriorMean_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] :
    ∫ ω, sqErrorLoss (u i ω)
        (posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) ∂P =
      (posteriorCov W ρ τ_u σ (Fintype.card (T i))).trace :=
  (integrable_and_integral_sqErrorLoss_posterior_of_condDistrib
    (aemeasurable_visits_intercept_normativeHierarchy hModel i)
    (hModel.hasLaw_deviation i).aemeasurable
    (measurable_posteriorMean_joint W ρ τ_u σ B (X i))
    (posDef_posteriorCov hModel.posDef_precision hτ σ (Fintype.card (T i))).posSemidef
    (condDistrib_deviation_normativeHierarchy_gaussian hModel hτ hσ i)).2

/-- **Global $L^2$ Pythagorean decomposition (full `NormativeHierarchy`)**:
For any measurable square-integrable estimator $\widehat{\bm{u}}(\bm{Y}_i, b_i)$,
$\mathbb{E}[\|\widehat{\bm{u}} - \bm{u}_i\|_2^2] =
  \mathbb{E}[\|\widehat{\bm{u}} - \bm{m}_i\|_2^2] + \mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2]$. -/
theorem integral_sqErrorLoss_pythagorean_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)]
    {u_hat : (T i → EuclideanSpace ℝ R) × ℝ → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (fun t ↦ Y i t ω, b i ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u i ω) (u_hat (fun t ↦ Y i t ω, b i ω)) ∂P =
      ∫ ω, ‖u_hat (fun t ↦ Y i t ω, b i ω) -
          posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)‖ ^ 2 ∂P +
        ∫ ω, sqErrorLoss (u i ω)
          (posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) ∂P :=
  integral_sqErrorLoss_pythagorean_of_condDistrib
    (aemeasurable_visits_intercept_normativeHierarchy hModel i)
    (hModel.hasLaw_deviation i).hasGaussianLaw.memLp_two
    (measurable_posteriorMean_joint W ρ τ_u σ B (X i))
    (posDef_posteriorCov hModel.posDef_precision hτ σ (Fintype.card (T i))).posSemidef
    (condDistrib_deviation_normativeHierarchy_gaussian hModel hτ hσ i) hu_hat hu_hat_int

/-- **Global $L^2$ Bayes optimality and a.e. uniqueness (full `NormativeHierarchy`)**:
For any measurable square-integrable estimator $\widehat{\bm{u}}(\bm{Y}_i, b_i)$,
$\mathbb{E}[\|\bm{m}_i - \bm{u}_i\|_2^2] \le \mathbb{E}[\|\widehat{\bm{u}} - \bm{u}_i\|_2^2]$
with equality if and only if $\widehat{\bm{u}}(\bm{Y}_i, b_i) = \bm{m}_i(\bm{Y}_i, b_i)$ almost
surely. -/
theorem integral_sqErrorLoss_eq_posteriorMean_iff_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)]
    {u_hat : (T i → EuclideanSpace ℝ R) × ℝ → EuclideanSpace ℝ R} (hu_hat : Measurable u_hat)
    (hu_hat_int : Integrable (fun ω ↦ ‖u_hat (fun t ↦ Y i t ω, b i ω)‖ ^ 2) P) :
    ∫ ω, sqErrorLoss (u i ω)
          (posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) ∂P ≤
        ∫ ω, sqErrorLoss (u i ω) (u_hat (fun t ↦ Y i t ω, b i ω)) ∂P ∧
      (∫ ω, sqErrorLoss (u i ω) (u_hat (fun t ↦ Y i t ω, b i ω)) ∂P =
          ∫ ω, sqErrorLoss (u i ω)
            (posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) ∂P ↔
        (fun ω ↦ u_hat (fun t ↦ Y i t ω, b i ω)) =ᵐ[P]
          fun ω ↦ posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)) := by
  refine ⟨?_, integral_sqErrorLoss_eq_iff_of_condDistrib
    (aemeasurable_visits_intercept_normativeHierarchy hModel i)
    (hModel.hasLaw_deviation i).hasGaussianLaw.memLp_two
    (measurable_posteriorMean_joint W ρ τ_u σ B (X i))
    (posDef_posteriorCov hModel.posDef_precision hτ σ (Fintype.card (T i))).posSemidef
    (condDistrib_deviation_normativeHierarchy_gaussian hModel hτ hσ i) hu_hat hu_hat_int⟩
  rw [integral_sqErrorLoss_pythagorean_normativeHierarchy hModel hτ hσ i hu_hat hu_hat_int]
  linarith [integral_nonneg (μ := P) fun ω ↦
    sq_nonneg ‖u_hat (fun t ↦ Y i t ω, b i ω) -
      posteriorMean W ρ τ_u σ B (X i) (b i ω) (fun t ↦ Y i t ω)‖]

end BayesOptimality

end Papers.arxiv_2605_14565
