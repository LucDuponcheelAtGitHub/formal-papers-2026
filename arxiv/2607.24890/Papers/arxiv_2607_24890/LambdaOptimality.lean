module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
public import Papers.arxiv_2607_24890.OrderKScoreBounds
public import Papers.arxiv_2607_24890.PointwiseRisk
public import Papers.arxiv_2607_24890.ScoreBounds
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Generalized Estimator Information $\Lambda$, Optimality, Efficiency, and Marginal Scores

Formalization in Lean with standard axioms of Section 4.2 of Paul W.
Vos, *A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations

- `Papers.arxiv_2607_24890.lambdaInfo`, `Papers.arxiv_2607_24890.efficiency`: information
  utilized by a generalized estimator and its efficiency relative to Fisher information.
- `Papers.arxiv_2607_24890.lambdaInfo_reparam`, `Papers.arxiv_2607_24890.efficiency_reparam`:
  smooth reparametrization transformation laws for $\Lambda$ and $\mathrm{Eff}$.
- `Papers.arxiv_2607_24890.score_equation_of_genEstimator`,
  `Papers.arxiv_2607_24890.score_equation_of_smoothDensity_genEstimator`: generalized estimator
  score equation $\mathbb{E}_\theta[\tau'] + \mathbb{E}_\theta[\gamma_\theta^{(1)}\tau] = 0$.
- `Papers.arxiv_2607_24890.thm_optimality`,
  `Papers.arxiv_2607_24890.lambdaInfo_higherScore_eq_fisherInfo`,
  `Papers.arxiv_2607_24890.isGeneralizedEstimator_higherScore`,
  `Papers.arxiv_2607_24890.score_attains_thm_optimality`,
  `Papers.arxiv_2607_24890.cor_eff_corr`: correlation representation, upper bound
  $\Lambda(\tau) \le I(\theta)$, almost-sure score-multiple equality characterization, and score
  generalized-estimator membership and attainment.
- `Papers.arxiv_2607_24890.lambdaInfo_expectationGenEstimator_biased`,
  `Papers.arxiv_2607_24890.lambdaInfo_expectationGenEstimator_unbiased`,
  `Papers.arxiv_2607_24890.eff_k1_projection_eq_one`,
  `Papers.arxiv_2607_24890.lambda_orthogonal_split`: rearranged Cramér–Rao inequality,
  optimality of the recentered $k = 1$ projection, and orthogonal score decomposition.
- `Papers.arxiv_2607_24890.marginalScoreGenEstimator`,
  `Papers.arxiv_2607_24890.lambdaInfo_marginalScoreGenEstimator`,
  `Papers.arxiv_2607_24890.marginalScoreGenEstimator_comp_injective`,
  `Papers.arxiv_2607_24890.eff_expectationGenEstimator_le_eff_marginalScore`: marginal score
  generalized estimator, injective relabeling invariance, and dominance over functions of $t$.

## Source correspondence

- `NewLookAtClassicalEstimation.tex`, Section 4.2
  (`\label{subsec:Lambda}`, lines 808–1028): `\label{def:Lambda}`, `\eqref{eq:Lambda}`,
  `\eqref{eq:score-eq}`,
  `\eqref{eq:CR-rearranged}`, and `\eqref{eq:score-map}`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_24890

/-! ### Definition of $\Lambda(\tau)$, standardization formula, and efficiency -/

section LambdaDefinitionAndReparam

variable {S : Type*} [MeasurableSpace S]

/-- Information utilized by a generalized estimator $\tau : S \times \mathbb{R} \to \mathbb{R}$ at
$\theta$: $\Lambda(\tau)(\theta) = (\mathbb{E}_\theta[\tau'(\cdot, \theta)])^2 /
\mathrm{Var}_{P_\theta}(\tau(\cdot, \theta))$. -/
noncomputable def lambdaInfo (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) : ℝ :=
  (∫ s, deriv (fun u ↦ τ s u) θ ∂(P θ)) ^ 2 / variance (fun s ↦ τ s θ) (P θ)

/-- Definitional unfolding of `lambdaInfo`. -/
lemma lambdaInfo_def (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    lambdaInfo P τ θ =
      (∫ s, deriv (fun u ↦ τ s u) θ ∂(P θ)) ^ 2 / variance (fun s ↦ τ s θ) (P θ) := by rfl

/-- Pointwise evaluation of `lambdaInfo`. -/
@[simp, grind =] theorem lambdaInfo_apply (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    lambdaInfo P τ θ =
      (∫ s, deriv (fun u ↦ τ s u) θ ∂(P θ)) ^ 2 / variance (fun s ↦ τ s θ) (P θ) := by rfl

/-- Nonnegativity of `lambdaInfo`. -/
theorem lambdaInfo_nonneg (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    0 ≤ lambdaInfo P τ θ :=
  div_nonneg (sq_nonneg _) (variance_nonneg (fun s ↦ τ s θ) (P θ))

/-- Definitional agreement between `lambdaInfo` and `InformationTheory.genEstimatorLambda`. -/
theorem lambdaInfo_eq_genEstimatorLambda (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    lambdaInfo P τ θ = genEstimatorLambda P (fun u s ↦ τ s u) θ := by
  rw [lambdaInfo_apply, genEstimatorLambda_def]

/-- Any estimator whose mean parameter-derivative vanishes at $\theta$ has $\Lambda = 0$. -/
theorem lambdaInfo_eq_zero_of_integral_deriv_eq_zero {P : ℝ → Measure S} {τ : S → ℝ → ℝ} {θ : ℝ}
    (h0 : ∫ s, deriv (fun u ↦ τ s u) θ ∂(P θ) = 0) : lambdaInfo P τ θ = 0 := by
  rw [lambdaInfo_apply, h0, zero_pow two_ne_zero, zero_div]

/-- A parameter-independent statistic has $\Lambda = 0$. -/
theorem lambdaInfo_const_zero (P : ℝ → Measure S) (t : S → ℝ) (θ : ℝ) :
    lambdaInfo P (fun s _ ↦ t s) θ = 0 := by
  apply lambdaInfo_eq_zero_of_integral_deriv_eq_zero
  simp only [deriv_const', integral_zero]

/-- Standardized-slope identity $\Lambda(\tau)(\theta) = (\mathbb{E}_\theta[\bar{\tau}'(\cdot,
\theta)])^2$ for $\bar{\tau}(s, \theta) = \tau(s, \theta) /
\sqrt{\mathrm{Var}_{P_\theta}(\tau(\cdot, \theta))}$. -/
theorem lambdaInfo_eq_sq_integral_deriv_standardized {P : ℝ → Measure S} {τ : S → ℝ → ℝ} {θ : ℝ}
    (hv_pos : 0 < variance (fun s ↦ τ s θ) (P θ))
    (hv_diff : DifferentiableAt ℝ (fun u ↦ variance (fun s ↦ τ s u) (P u)) θ)
    (hτ_int : Integrable (fun s ↦ τ s θ) (P θ))
    (hτ_mean : ∫ s, τ s θ ∂(P θ) = 0)
    (hτ'_int : Integrable (fun s ↦ deriv (fun u ↦ τ s u) θ) (P θ))
    (hτ_diff : ∀ᵐ s ∂(P θ), DifferentiableAt ℝ (fun u ↦ τ s u) θ) :
    lambdaInfo P τ θ = (∫ s, deriv (standardizedGenEstimator P τ s) θ ∂(P θ)) ^ 2 := by
  set σ : ℝ → ℝ := fun u ↦ √(variance (fun s ↦ τ s u) (P u))
  have hσ_pos : 0 < σ θ := Real.sqrt_pos.mpr hv_pos
  have hσ_diff : DifferentiableAt ℝ σ θ := hv_diff.sqrt hv_pos.ne'
  have hderiv_ae : (fun s ↦ deriv (standardizedGenEstimator P τ s) θ) =ᵐ[P θ]
      fun s ↦ (σ θ)⁻¹ * deriv (fun u ↦ τ s u) θ - (deriv σ θ / σ θ ^ 2) * τ s θ := by
    filter_upwards [hτ_diff] with s hs
    have hd := (hs.hasDerivAt.div hσ_diff.hasDerivAt hσ_pos.ne').deriv
    change deriv ((fun u ↦ τ s u) / σ) θ = _
    rw [hd]
    field_simp [hσ_pos.ne']
  have hint : ∫ s, deriv (standardizedGenEstimator P τ s) θ ∂(P θ) =
      (σ θ)⁻¹ * ∫ s, deriv (fun u ↦ τ s u) θ ∂(P θ) := by
    rw [integral_congr_ae hderiv_ae,
      integral_sub (hτ'_int.const_mul _) (hτ_int.const_mul _),
      integral_const_mul, integral_const_mul, hτ_mean, mul_zero, sub_zero]
  rw [hint, mul_pow, inv_pow, Real.sq_sqrt hv_pos.le, lambdaInfo_apply, div_eq_mul_inv, mul_comm]

/-- Efficiency $\mathrm{Eff}(\tau)(\theta) = \Lambda(\tau)(\theta) / I_P(\theta)$ of a
generalized estimator relative to Fisher information. -/
noncomputable def efficiency (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) : ℝ :=
  lambdaInfo P τ θ / (fisherInfo P θ).toReal

/-- Definitional unfolding of `efficiency`. -/
lemma efficiency_def (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    efficiency P τ θ = lambdaInfo P τ θ / (fisherInfo P θ).toReal := by rfl

/-- Pointwise evaluation of `efficiency`. -/
@[simp, grind =] theorem efficiency_apply (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    efficiency P τ θ = lambdaInfo P τ θ / (fisherInfo P θ).toReal := by rfl

/-- Nonnegativity of `efficiency`. -/
theorem efficiency_nonneg (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    0 ≤ efficiency P τ θ :=
  div_nonneg (lambdaInfo_nonneg P τ θ) ENNReal.toReal_nonneg

/-- Definitional agreement between `efficiency` and `InformationTheory.genEstimatorLambdaEff`. -/
theorem efficiency_eq_genEstimatorLambdaEff (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (θ : ℝ) :
    efficiency P τ θ = genEstimatorLambdaEff P (fun u s ↦ τ s u) θ := by
  rw [efficiency_apply, genEstimatorLambdaEff_def, lambdaInfo_eq_genEstimatorLambda]

/-- Smooth reparametrization law: for $\tilde{\tau}(s, \eta) = \tau(s, \varphi(\eta))$ and
$\tilde{P}(\eta) = P(\varphi(\eta))$, $\Lambda_{\tilde{P}}(\tilde{\tau})(\eta) =
(\varphi'(\eta))^2 \Lambda_P(\tau)(\varphi(\eta))$. -/
theorem lambdaInfo_reparam {P : ℝ → Measure S} {τ : S → ℝ → ℝ} {φ : ℝ → ℝ} {η : ℝ}
    (hφ : DifferentiableAt ℝ φ η)
    (hτ_diff : ∀ᵐ s ∂(P (φ η)), DifferentiableAt ℝ (fun u ↦ τ s u) (φ η)) :
    lambdaInfo (P ∘ φ) (fun s u ↦ τ s (φ u)) η = (deriv φ η) ^ 2 * lambdaInfo P τ (φ η) := by
  have hderiv_ae : (fun s ↦ deriv (fun u ↦ τ s (φ u)) η) =ᵐ[P (φ η)]
      fun s ↦ deriv (fun u ↦ τ s u) (φ η) * deriv φ η := by
    filter_upwards [hτ_diff] with s hs
    exact deriv_comp η hs hφ
  rw [lambdaInfo_apply, lambdaInfo_apply]
  change (∫ s, deriv (fun u ↦ τ s (φ u)) η ∂(P (φ η))) ^ 2 /
      variance (fun s ↦ τ s (φ η)) (P (φ η)) = _
  rw [integral_congr_ae hderiv_ae, integral_mul_const, mul_pow, mul_comm _ ((deriv φ η) ^ 2),
    mul_div_assoc]

/-- Reparametrization invariance of `efficiency` when $\varphi'(\eta) \neq 0$ and Fisher
information transforms by $(\varphi'(\eta))^2$. -/
theorem efficiency_reparam {P : ℝ → Measure S} {τ : S → ℝ → ℝ} {φ : ℝ → ℝ} {η : ℝ}
    (hφ : DifferentiableAt ℝ φ η)
    (hτ_diff : ∀ᵐ s ∂(P (φ η)), DifferentiableAt ℝ (fun u ↦ τ s u) (φ η))
    (hφ' : deriv φ η ≠ 0)
    (hfi : (fisherInfo (P ∘ φ) η).toReal = (deriv φ η) ^ 2 * (fisherInfo P (φ η)).toReal) :
    efficiency (P ∘ φ) (fun s u ↦ τ s (φ u)) η = efficiency P τ (φ η) := by
  rw [efficiency_apply, efficiency_apply, lambdaInfo_reparam hφ hτ_diff, hfi]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hφ')

/-- Reparametrization invariance of `efficiency` derived from `HasScoreAt` via the Fisher
information chain rule. -/
theorem efficiency_reparam_of_hasScoreAt {P : ℝ → Measure S} {τ : S → ℝ → ℝ} {φ : ℝ → ℝ} {η : ℝ}
    {u : Lp ℝ 2 (P (φ η))} (hP : HasScoreAt P (φ η) u) (hφ : DifferentiableAt ℝ φ η)
    (hτ_diff : ∀ᵐ s ∂(P (φ η)), DifferentiableAt ℝ (fun u ↦ τ s u) (φ η))
    (hφ' : deriv φ η ≠ 0) :
    efficiency (P ∘ φ) (fun s u ↦ τ s (φ u)) η = efficiency P τ (φ η) := by
  refine efficiency_reparam hφ hτ_diff hφ' ?_
  have hchain := hP.fisherInfo_comp_hasDerivAt hφ.hasDerivAt
  change fisherInfo (P ∘ φ) η = ENNReal.ofReal ((deriv φ η) ^ 2) * fisherInfo P (φ η) at hchain
  rw [hchain, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

end LambdaDefinitionAndReparam

/-! ### Score equation, Theorem 1, and Corollary 1 -/

section OptimalityAndEfficiency

variable {S : Type*} [MeasurableSpace S]

/-- Generalized estimator score equation under `HasScoreAt`:
$\mathbb{E}_\theta[\tau'(\cdot, \theta)] + \mathbb{E}_\theta[u\,\tau(\cdot, \theta)] = 0$. -/
theorem score_equation_of_genEstimator {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {τ : S → ℝ → ℝ} {τ' : S → ℝ}
    (hτθ_meas : Measurable (fun s ↦ τ s θ))
    (hτθ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s θ) 2 (P v))
    (hτθ_cont : ContinuousAt (fun v ↦ ∫ s, τ s θ ^ 2 ∂(P v)) θ)
    (hτ'_meas : Measurable τ')
    (hτ'_lp : ∀ᶠ v in 𝓝 θ, MemLp τ' 2 (P v))
    (hτ'_cont : ContinuousAt (fun v ↦ ∫ s, τ' s ^ 2 ∂(P v)) θ)
    (hτ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s v) 2 (P v))
    (hτ_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ s, (τ s (θ + h) - τ s θ - h * τ' s) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (hτ_mean : ∀ᶠ v in 𝓝 θ, ∫ s, τ s v ∂(P v) = 0)
    (hτ_deriv : ∀ᵐ s ∂(P θ), HasDerivAt (fun v ↦ τ s v) (τ' s) θ) :
    (∫ s, deriv (fun v ↦ τ s v) θ ∂(P θ)) + ∫ s, u s * τ s θ ∂(P θ) = 0 := by
  have hcov := hP.integral_deriv_ae_eq_neg_covariance hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
    hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv
  have hmul : ∫ s, u s * τ s θ ∂(P θ) = cov[fun s ↦ τ s θ, u; P θ] := by
    rw [← hP.integral_mul_score_eq_covariance hτθ_lp.self_of_nhds]
    exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  linarith

/-- Generalized estimator score equation in a smooth positive density family via
`deriv_integral_param_eq`:
$\mathbb{E}_\theta[\tau'(\cdot, \theta)] + \mathbb{E}_\theta[\gamma_\theta^{(1)} \tau(\cdot,
\theta)] = 0$. -/
theorem score_equation_of_smoothDensity_genEstimator {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε) (hball : Metric.closedBall θ ε ⊆ Θ)
    {τ : S → ℝ → ℝ}
    (hτ_meas : ∀ δ ∈ Metric.closedBall θ ε, Measurable (fun s ↦ τ s δ))
    (hτ_int : Integrable (fun s ↦ τ s θ) (P θ))
    (hτ_score_int : Integrable (fun s ↦ higherScore ℓ 1 θ s * τ s θ) (P θ))
    (hτ_diff : ∀ s, ∀ δ ∈ Metric.closedBall θ ε, DifferentiableAt ℝ (fun v ↦ τ s v) δ)
    {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |deriv (fun v ↦ τ s v * ℓ v s) δ| ≤ B s * ℓ θ s)
    (hτ_mean : ∀ δ ∈ Θ, ∫ s, τ s δ ∂(P δ) = 0) :
    (∫ s, deriv (fun v ↦ τ s v) θ ∂(P θ)) + ∫ s, higherScore ℓ 1 θ s * τ s θ ∂(P θ) = 0 := by
  have hev : (fun δ ↦ ∫ s, τ s δ ∂(P δ)) =ᶠ[𝓝 θ] 0 :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds θ hε) fun δ hδ ↦ hτ_mean δ (hball hδ)
  have hd0 : deriv (fun δ ↦ ∫ s, τ s δ ∂(P δ)) θ = 0 := by
    rw [hev.deriv_eq]
    exact deriv_const θ (0 : ℝ)
  rw [← hd0]
  exact (deriv_integral_param_eq hsm hθ hε hball hτ_meas hτ_int hτ_score_int hτ_diff
    hB_int hB_bd).symm

/-- Generalized-estimator optimality bound and correlation representation: for every regular
generalized estimator $\tau$ on an open set $\Theta$ and $\theta \in \Theta$ with $0 < I_P(\theta)$,
1. $\Lambda(\tau)(\theta) = \mathrm{Corr}(\tau(\cdot, \theta), u)^2 I_P(\theta)$,
2. $\Lambda(\tau)(\theta) \le I_P(\theta)$, and
3. $\Lambda(\tau)(\theta) = I_P(\theta)$ if and only if $\tau(\cdot, \theta)$ is $P_\theta$-a.s. a
   nonzero scalar multiple of $u$. -/
theorem thm_optimality {P : ℝ → Measure S} {Θ : Set ℝ} (hopen : IsOpen Θ) {θ : ℝ}
    (hθ : θ ∈ Θ) {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {τ : S → ℝ → ℝ}
    (hτ : IsGeneralizedEstimator P Θ τ) {τ' : S → ℝ}
    (hτθ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s θ) 2 (P v))
    (hτθ_cont : ContinuousAt (fun v ↦ ∫ s, τ s θ ^ 2 ∂(P v)) θ)
    (hτ'_meas : Measurable τ')
    (hτ'_lp : ∀ᶠ v in 𝓝 θ, MemLp τ' 2 (P v))
    (hτ'_cont : ContinuousAt (fun v ↦ ∫ s, τ' s ^ 2 ∂(P v)) θ)
    (hτ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s v) 2 (P v))
    (hτ_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ s, (τ s (θ + h) - τ s θ - h * τ' s) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (hτ_deriv : ∀ᵐ s ∂(P θ), HasDerivAt (fun v ↦ τ s v) (τ' s) θ)
    (hI : 0 < (fisherInfo P θ).toReal) :
    lambdaInfo P τ θ =
      (cov[fun s ↦ τ s θ, u; P θ] /
        (√(variance (fun s ↦ τ s θ) (P θ)) * √(variance u (P θ)))) ^ 2 *
        (fisherInfo P θ).toReal ∧
      lambdaInfo P τ θ ≤ (fisherInfo P θ).toReal ∧
      (lambdaInfo P τ θ = (fisherInfo P θ).toReal ↔
        ∃ a : ℝ, a ≠ 0 ∧ ∀ᵐ s ∂(P θ), τ s θ = a * u s) := by
  have hτθ_meas : Measurable (fun s ↦ τ s θ) := (hτ.1 θ hθ).1
  have hτ_mean : ∀ᶠ v in 𝓝 θ, ∫ s, τ s v ∂(P v) = 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hθ) fun v hv ↦ (hτ.1 v hv).2.2
  have hcov := hP.integral_deriv_ae_eq_neg_covariance hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
    hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv
  have hvar_u : variance u (P θ) = (fisherInfo P θ).toReal := hP.toReal_fisherInfo_eq_variance.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [lambdaInfo_apply, hcov, neg_sq, div_pow, mul_pow,
      Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _), hvar_u]
    field_simp [hI.ne']
  · rw [lambdaInfo_eq_genEstimatorLambda]
    exact hP.genEstimatorLambda_le_fisherInfo hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
      hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv
  · rw [lambdaInfo_eq_genEstimatorLambda]
    exact hP.genEstimatorLambda_eq_fisherInfo_iff hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
      hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv hI

/-- Score attainment: in a $C^2$ dominated smooth density family with $0 < I_P(\theta)$, the
score generalized estimator $\tau(s, \theta) = \gamma_\theta^{(1)}(s)$ attains
$\Lambda(\gamma^{(1)})(\theta) = I_P(\theta)$. -/
theorem lambdaInfo_higherScore_eq_fisherInfo {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) (hdom : IsScoreDomAt P Θ ℓ θ)
    (hI : 0 < (fisherInfo P θ).toReal) {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 2, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s) :
    lambdaInfo P (fun s δ ↦ higherScore ℓ 1 δ s) θ = (fisherInfo P θ).toReal := by
  have hsc := hasScoreAt_of_scoreDomAt hsm hθ hdom
  have hae : (fun s ↦ higherScore ℓ 1 θ s) =ᵐ[P θ] (densityScoreLp hsm hθ hdom : S → ℝ) := by
    rw [densityScoreLp_def]
    exact (MemLp.coeFn_toLp (memLp_higherScore_one hsm hθ hdom)).symm
  have hderiv_eq : ∀ s, deriv (fun δ ↦ higherScore ℓ 1 δ s) θ =
      iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ := fun s ↦ by
    have hev : (fun δ ↦ higherScore ℓ 1 δ s) =ᶠ[𝓝 θ] fun δ ↦ deriv (fun u ↦ Real.log (ℓ u s)) δ :=
      Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦
        (deriv_log_eq_higherScore_one (hsm.2.2.2.2.2.1 δ hδ s)
          (((hc2 s).contDiffAt (hsm.1.mem_nhds hδ)).of_le one_le_two |>.differentiableAt
            one_ne_zero)).symm
    rw [hev.deriv_eq,
      show (fun δ ↦ deriv (fun u ↦ Real.log (ℓ u s)) δ) =
        iteratedDeriv 1 (fun u ↦ Real.log (ℓ u s)) by ext δ; rw [iteratedDeriv_one],
      ← iteratedDeriv_succ]
  have hint : ∫ s, deriv (fun δ ↦ higherScore ℓ 1 δ s) θ ∂(P θ) =
      -variance (densityScoreLp hsm hθ hdom) (P θ) := by
    simp_rw [hderiv_eq]
    rw [item13_expected_second_deriv_log hsm hc2 hθ hdom hε hball hB_int hB_bd,
      hsc.toReal_fisherInfo_eq_variance]
  rw [lambdaInfo_eq_genEstimatorLambda]
  exact hsc.genEstimatorLambda_eq_fisherInfo_of_score hI hae hint

/-- Under first-order score regularity and $C^2$ smooth densities, the score
$\gamma_\theta^{(1)}(s)$ defines a generalized estimator on $\Theta$. -/
theorem isGeneralizedEstimator_higherScore {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hreg : HasScoreRegularity P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) :
    IsGeneralizedEstimator P Θ (fun s δ ↦ higherScore ℓ 1 δ s) := by
  have hsm := hreg.1.1
  refine ⟨fun θ hθ ↦ ?_, fun _ _ ↦ ae_of_all _ fun s ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hdom := hreg.1.2 θ hθ
    exact ⟨measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hsm.2.2.2.2.2.2,
      memLp_higherScore_one hsm hθ hdom,
      (fisherInfo_eq_second_moment_and_variance hsm hθ hdom).1⟩
  · have hc2' : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (fun δ ↦ ℓ δ s) Θ := by
      simpa using hc2 s
    have hd_cd : ContDiffOn ℝ 1 (fun δ ↦ deriv (fun u ↦ ℓ u s) δ) Θ :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        hsm.1.uniqueDiffOn).mp hc2').2.congr fun δ hδ ↦ by
        rw [iteratedDerivWithin_of_isOpen hsm.1 hδ, iteratedDeriv_one]
    have hdiv : ContDiffOn ℝ 1 (fun δ ↦ deriv (fun u ↦ ℓ u s) δ / ℓ δ s) Θ :=
      hd_cd.div ((hc2 s).of_le one_le_two) fun δ hδ ↦ (hsm.2.2.2.2.2.1 δ hδ s).ne'
    exact hdiv.congr fun δ _ ↦ higherScore_one ℓ δ s
  · have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
    rw [← (fisherInfo_eq_second_moment_and_variance hsm hθ (hreg.1.2 θ hθ)).2.2]
    exact hreg.2 θ hθ

/-- Under second-order score regularity, the score $\gamma^{(1)}$ is a generalized estimator on
$\Theta$ that uniformly attains Fisher information ($\Lambda(\gamma^{(1)})(\theta) = I_P(\theta)$
and $\mathrm{Eff}(\gamma^{(1)})(\theta) = 1$) at every $\theta \in \Theta$. -/
theorem score_attains_thm_optimality {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hreg : HasOrderKScoreRegularity P μ Θ ℓ 2) :
    IsGeneralizedEstimator P Θ (fun s δ ↦ higherScore ℓ 1 δ s) ∧
      ∀ θ ∈ Θ, lambdaInfo P (fun s δ ↦ higherScore ℓ 1 δ s) θ = (fisherInfo P θ).toReal ∧
        efficiency P (fun s δ ↦ higherScore ℓ 1 δ s) θ = 1 := by
  have hreg1 := hreg.to_hasScoreRegularity one_le_two
  refine ⟨isGeneralizedEstimator_higherScore hreg1 hreg.2.1, fun θ hθ ↦ ?_⟩
  have hsm := hreg.1
  have hdom1 := hreg1.1.2 θ hθ
  have hI := hreg.2.2.2 θ hθ
  obtain ⟨ε, hε, hball, B, _, hB_lp, hB_bd⟩ := hreg.2.2.1 θ hθ
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have hlam := lambdaInfo_higherScore_eq_fisherInfo hsm hreg.2.1 hθ hε hball hdom1 hI
    (hB_lp.integrable one_le_two) hB_bd
  exact ⟨hlam, by rw [efficiency_apply, hlam, div_self hI.ne']⟩

/-- Efficiency-correlation identity: for every regular generalized estimator $\tau$ on an open
set $\Theta$ and $\theta \in \Theta$ with $0 < I_P(\theta)$,
1. $\mathrm{Eff}(\tau)(\theta) = \mathrm{Corr}(\tau(\cdot, \theta), u)^2$,
2. $0 \le \mathrm{Eff}(\tau)(\theta) \le 1$, and
3. $\mathrm{Eff}(\tau)(\theta) = 1$ if and only if $\tau(\cdot, \theta)$ is $P_\theta$-a.s. a
   nonzero scalar multiple of $u$. -/
theorem cor_eff_corr {P : ℝ → Measure S} {Θ : Set ℝ} (hopen : IsOpen Θ) {θ : ℝ}
    (hθ : θ ∈ Θ) {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {τ : S → ℝ → ℝ}
    (hτ : IsGeneralizedEstimator P Θ τ) {τ' : S → ℝ}
    (hτθ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s θ) 2 (P v))
    (hτθ_cont : ContinuousAt (fun v ↦ ∫ s, τ s θ ^ 2 ∂(P v)) θ)
    (hτ'_meas : Measurable τ')
    (hτ'_lp : ∀ᶠ v in 𝓝 θ, MemLp τ' 2 (P v))
    (hτ'_cont : ContinuousAt (fun v ↦ ∫ s, τ' s ^ 2 ∂(P v)) θ)
    (hτ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s v) 2 (P v))
    (hτ_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ s, (τ s (θ + h) - τ s θ - h * τ' s) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (hτ_deriv : ∀ᵐ s ∂(P θ), HasDerivAt (fun v ↦ τ s v) (τ' s) θ)
    (hI : 0 < (fisherInfo P θ).toReal) :
    efficiency P τ θ =
      (cov[fun s ↦ τ s θ, u; P θ] /
        (√(variance (fun s ↦ τ s θ) (P θ)) * √(variance u (P θ)))) ^ 2 ∧
      0 ≤ efficiency P τ θ ∧ efficiency P τ θ ≤ 1 ∧
      (efficiency P τ θ = 1 ↔ ∃ a : ℝ, a ≠ 0 ∧ ∀ᵐ s ∂(P θ), τ s θ = a * u s) := by
  have hτθ_meas : Measurable (fun s ↦ τ s θ) := (hτ.1 θ hθ).1
  have hτ_mean : ∀ᶠ v in 𝓝 θ, ∫ s, τ s v ∂(P v) = 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hθ) fun v hv ↦ (hτ.1 v hv).2.2
  obtain ⟨hcorr, _, hiff⟩ := thm_optimality hopen hθ hP hτ hτθ_lp hτθ_cont hτ'_meas hτ'_lp
    hτ'_cont hτ_lp hτ_rem hτ_deriv hI
  refine ⟨?_, efficiency_nonneg P τ θ, ?_, ?_⟩
  · rw [efficiency_apply, hcorr, mul_div_cancel_right₀ _ hI.ne']
  · rw [efficiency_eq_genEstimatorLambdaEff]
    exact hP.genEstimatorLambdaEff_le_one hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
      hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv hI
  · rw [efficiency_apply, div_eq_one_iff_eq hI.ne']
    exact hiff

/-- Any smooth non-vanishing scalar multiple $A(\theta)\gamma_\theta^{(1)}$ attains unit
efficiency at $\theta$. -/
theorem efficiency_smul_higherScore_eq_one {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) (hdom : IsScoreDomAt P Θ ℓ θ)
    (hI : 0 < (fisherInfo P θ).toReal) {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 2, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s)
    {A : ℝ → ℝ} (hA_diff : DifferentiableAt ℝ A θ) (hA0 : A θ ≠ 0) :
    efficiency P (fun s δ ↦ A δ * higherScore ℓ 1 δ s) θ = 1 := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  obtain ⟨hmean0, _, hvarI⟩ := fisherInfo_eq_second_moment_and_variance hsm hθ hdom
  have hγ_lp := memLp_higherScore_one hsm hθ hdom
  have hγ_diff : ∀ s, DifferentiableAt ℝ (fun δ ↦ higherScore ℓ 1 δ s) θ := fun s ↦ by
    have hev : (fun δ ↦ higherScore ℓ 1 δ s) =ᶠ[𝓝 θ]
        iteratedDerivWithin 1 (fun u ↦ Real.log (ℓ u s)) Θ :=
      Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦ by
        rw [iteratedDerivWithin_of_isOpen hsm.1 hδ, iteratedDeriv_one]
        exact (deriv_log_eq_higherScore_one (hsm.2.2.2.2.2.1 δ hδ s)
          (((hc2 s).contDiffAt (hsm.1.mem_nhds hδ)).of_le one_le_two |>.differentiableAt
            one_ne_zero)).symm
    have hlog_on : ContDiffOn ℝ 2 (fun δ ↦ Real.log (ℓ δ s)) Θ :=
      (hc2 s).log fun δ hδ ↦ (hsm.2.2.2.2.2.1 δ hδ s).ne'
    have hd_within : DifferentiableAt ℝ (iteratedDerivWithin 1 (fun u ↦ Real.log (ℓ u s)) Θ) θ :=
      ((hlog_on.differentiableOn_iteratedDerivWithin (by norm_num : (1 : WithTop ℕ∞) < 2)
        hsm.1.uniqueDiffOn) θ hθ).differentiableAt (hsm.1.mem_nhds hθ)
    exact hd_within.congr_of_eventuallyEq hev
  have hprod_deriv : ∀ s, deriv (fun δ ↦ A δ * higherScore ℓ 1 δ s) θ =
      deriv A θ * higherScore ℓ 1 θ s + A θ * deriv (fun δ ↦ higherScore ℓ 1 δ s) θ := fun s ↦
    (hA_diff.hasDerivAt.mul (hγ_diff s).hasDerivAt).deriv
  have hγ'_eq : ∀ s, deriv (fun δ ↦ higherScore ℓ 1 δ s) θ =
      iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ := fun s ↦ by
    have hev : (fun δ ↦ higherScore ℓ 1 δ s) =ᶠ[𝓝 θ] fun δ ↦ deriv (fun u ↦ Real.log (ℓ u s)) δ :=
      Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦
        (deriv_log_eq_higherScore_one (hsm.2.2.2.2.2.1 δ hδ s)
          (((hc2 s).contDiffAt (hsm.1.mem_nhds hδ)).of_le one_le_two |>.differentiableAt
            one_ne_zero)).symm
    rw [hev.deriv_eq,
      show (fun δ ↦ deriv (fun u ↦ Real.log (ℓ u s)) δ) =
        iteratedDeriv 1 (fun u ↦ Real.log (ℓ u s)) by ext δ; rw [iteratedDeriv_one],
      ← iteratedDeriv_succ]
  have hγ'_int : Integrable (fun s ↦ deriv (fun δ ↦ higherScore ℓ 1 δ s) θ) (P θ) := by
    simp_rw [hγ'_eq]
    have hγ2_int : Integrable (higherScore ℓ 2 θ) (P θ) :=
      hB_int.mono' (measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hc2).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, higherScore_def, abs_div, abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s),
            div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
          exact hB_bd 2 (Finset.mem_Icc.mpr ⟨one_le_two, le_rfl⟩) θ
            (Metric.mem_closedBall_self hε.le) s)
    rw [show (fun s ↦ iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ) =
        fun s ↦ higherScore ℓ 2 θ s - higherScore ℓ 1 θ s ^ 2 by
      ext s; exact iteratedDeriv_two_log_eq_higherScore_two_sub_sq hsm.1 hθ
        (fun δ hδ ↦ hsm.2.2.2.2.2.1 δ hδ s) (hc2 s)]
    exact hγ2_int.sub hγ_lp.integrable_sq
  have hint_num : ∫ s, deriv (fun δ ↦ A δ * higherScore ℓ 1 δ s) θ ∂(P θ) =
      -A θ * (fisherInfo P θ).toReal := by
    simp_rw [hprod_deriv]
    rw [integral_add ((hγ_lp.integrable one_le_two).const_mul _) (hγ'_int.const_mul _),
      integral_const_mul, integral_const_mul, hmean0, mul_zero, zero_add]
    simp_rw [hγ'_eq]
    rw [item13_expected_second_deriv_log hsm hc2 hθ hdom hε hball hB_int hB_bd]
    ring
  have hvar_den : variance (fun s ↦ A θ * higherScore ℓ 1 θ s) (P θ) =
      A θ ^ 2 * (fisherInfo P θ).toReal := by
    rw [variance_const_mul, ← hvarI]
  rw [efficiency_apply, lambdaInfo_apply, hint_num, hvar_den, neg_mul, neg_sq, mul_pow]
  field_simp [hA0, hI.ne']

end OptimalityAndEfficiency

/-! ### Rearranged Cramér–Rao, $k = 1$ projection optimality, and orthogonal decomposition -/

section CramerRaoAndOrthogonalSplit

variable {S : Type*} [MeasurableSpace S]

/-- Rearranged Cramér–Rao inequality for a statistic $t$ with differentiable mean function
$h(\theta) = \mathbb{E}_\theta[t]$:
$\Lambda(\tau_{E(t)})(\theta) = (h'(\theta))^2 / \mathrm{Var}_{P_\theta}(t) \le I_P(\theta)$. -/
theorem lambdaInfo_expectationGenEstimator_biased {P : ℝ → Measure S} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : S → ℝ} (ht_meas : Measurable t)
    (ht_lp : ∀ᶠ v in 𝓝 θ, MemLp t 2 (P v))
    (ht_cont : ContinuousAt (fun v ↦ ∫ s, t s ^ 2 ∂(P v)) θ)
    {h : ℝ → ℝ} (hh : (fun v ↦ ∫ s, t s ∂(P v)) =ᶠ[𝓝 θ] h) (hd : DifferentiableAt ℝ h θ) :
    lambdaInfo P (expectationGenEstimator P t) θ = (deriv h θ) ^ 2 / variance t (P θ) ∧
      lambdaInfo P (expectationGenEstimator P t) θ ≤ (fisherInfo P θ).toReal := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hd_int : DifferentiableAt ℝ (fun v ↦ ∫ s, t s ∂(P v)) θ :=
    hd.congr_of_eventuallyEq hh
  have hfun : (fun v s ↦ expectationGenEstimator P t s v) = centeredTestStat P t := by
    ext v s
    rw [expectationGenEstimator_apply, centeredTestStat_apply]
  have hlam : lambdaInfo P (expectationGenEstimator P t) θ = pointEstimatorLambda P t θ := by
    rw [lambdaInfo_eq_genEstimatorLambda, hfun]
    exact genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda ht_meas.aestronglyMeasurable
      hd_int
  refine ⟨?_, ?_⟩
  · rw [hlam, pointEstimatorLambda_def, hh.deriv_eq]
  · rw [hlam]
    exact hP.pointEstimatorLambda_le_fisherInfo ht_meas ht_lp ht_cont

/-- Unbiased specialization of the rearranged Cramér–Rao inequality: for $t \in U_g$ on an open
set $\Theta$,
$\Lambda(\tau_{E(t)})(\theta) = (g'(\theta))^2 / \mathrm{Var}_{P_\theta}(t) \le I_P(\theta)$. -/
theorem lambdaInfo_expectationGenEstimator_unbiased {P : ℝ → Measure S} {Θ : Set ℝ}
    {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (hopen : IsOpen Θ) (hθ : θ ∈ Θ)
    {g : ℝ → ℝ} {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ g)
    (ht_lp : ∀ᶠ v in 𝓝 θ, MemLp t 2 (P v))
    (ht_cont : ContinuousAt (fun v ↦ ∫ s, t s ^ 2 ∂(P v)) θ)
    (hd : DifferentiableAt ℝ g θ) :
    lambdaInfo P (expectationGenEstimator P t) θ = (deriv g θ) ^ 2 / variance t (P θ) ∧
      lambdaInfo P (expectationGenEstimator P t) θ ≤ (fisherInfo P θ).toReal :=
  lambdaInfo_expectationGenEstimator_biased hP ht.1.1 ht_lp ht_cont
    (Filter.eventually_of_mem (hopen.mem_nhds hθ) fun v hv ↦ ht.2 v hv) hd

/-- Optimality of the recentered $k = 1$ projection
$\tau_1^*(s, \theta) = (g'(\theta) / I_P(\theta))\,\gamma_\theta^{(1)}(s)$: whenever
$g'(\theta) \neq 0$ and $A(\delta) = g'(\delta) / I_P(\delta)$ is differentiable at $\theta$,
$\mathrm{Eff}(\tau_1^*)(\theta) = 1$. -/
theorem eff_k1_projection_eq_one {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) (hdom : IsScoreDomAt P Θ ℓ θ)
    (hI : 0 < (fisherInfo P θ).toReal) {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 2, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s)
    {g : ℝ → ℝ} (ha_diff : DifferentiableAt ℝ (fun δ ↦ deriv g δ / (fisherInfo P δ).toReal) θ)
    (hg' : deriv g θ ≠ 0) :
    efficiency P (fun s δ ↦ (deriv g δ / (fisherInfo P δ).toReal) * higherScore ℓ 1 δ s) θ = 1 :=
  efficiency_smul_higherScore_eq_one hsm hc2 hθ hε hball hdom hI hB_int hB_bd ha_diff
    (div_ne_zero hg' hI.ne')

/-- Orthogonal score decomposition: if $\tau(\cdot, \theta) = a\,u + \tau^\perp$ in $L^2(P_\theta)$
with $\langle \tau^\perp, u \rangle_{L^2(P_\theta)} = 0$, then
1. $\mathrm{Var}_{P_\theta}(\tau(\cdot, \theta)) =
   a^2 I_P(\theta) + \mathrm{Var}_{P_\theta}(\tau^\perp)$,
2. $\Lambda(\tau)(\theta) =
   a^2 I_P(\theta)^2 / (a^2 I_P(\theta) + \mathrm{Var}_{P_\theta}(\tau^\perp))$,
3. whenever $a \neq 0$, $0 < I_P(\theta)$, and $0 < \mathrm{Var}_{P_\theta}(\tau^\perp)$, we have
   $\Lambda(\tau)(\theta) < I_P(\theta)$. -/
theorem lambda_orthogonal_split {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {τ : S → ℝ → ℝ} {τ' τ_perp : S → ℝ} {a : ℝ}
    (hτθ_meas : Measurable (fun s ↦ τ s θ))
    (hτθ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s θ) 2 (P v))
    (hτθ_cont : ContinuousAt (fun v ↦ ∫ s, τ s θ ^ 2 ∂(P v)) θ)
    (hτ'_meas : Measurable τ')
    (hτ'_lp : ∀ᶠ v in 𝓝 θ, MemLp τ' 2 (P v))
    (hτ'_cont : ContinuousAt (fun v ↦ ∫ s, τ' s ^ 2 ∂(P v)) θ)
    (hτ_lp : ∀ᶠ v in 𝓝 θ, MemLp (fun s ↦ τ s v) 2 (P v))
    (hτ_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ s, (τ s (θ + h) - τ s θ - h * τ' s) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (hτ_mean : ∀ᶠ v in 𝓝 θ, ∫ s, τ s v ∂(P v) = 0)
    (hτ_deriv : ∀ᵐ s ∂(P θ), HasDerivAt (fun v ↦ τ s v) (τ' s) θ)
    (hperp_lp : MemLp τ_perp 2 (P θ))
    (hdecomp : (fun s ↦ τ s θ) =ᵐ[P θ] fun s ↦ a * u s + τ_perp s)
    (horth : inner ℝ (hperp_lp.toLp τ_perp) u = 0) :
    variance (fun s ↦ τ s θ) (P θ) = a ^ 2 * (fisherInfo P θ).toReal + variance τ_perp (P θ) ∧
      lambdaInfo P τ θ =
        a ^ 2 * (fisherInfo P θ).toReal ^ 2 /
          (a ^ 2 * (fisherInfo P θ).toReal + variance τ_perp (P θ)) ∧
      (a ≠ 0 → 0 < (fisherInfo P θ).toReal → 0 < variance τ_perp (P θ) →
        lambdaInfo P τ θ < (fisherInfo P θ).toReal) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have horth_int : ∫ s, τ_perp s * u s ∂(P θ) = 0 := by
    have hinner : inner ℝ (hperp_lp.toLp τ_perp) u = ∫ s, τ_perp s * u s ∂(P θ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hperp_lp.coeFn_toLp] with s hs
      dsimp only [RCLike.inner_apply]
      rw [hs, conj_trivial, mul_comm]
    linarith
  have hperp_mean : ∫ s, τ_perp s ∂(P θ) = 0 := by
    have h0 : ∫ s, (a * u s + τ_perp s) ∂(P θ) = 0 :=
      (integral_congr_ae hdecomp).symm.trans hτ_mean.self_of_nhds
    rw [integral_add (((Lp.memLp u).integrable one_le_two).const_mul a)
      (hperp_lp.integrable one_le_two), integral_const_mul, hP.integral_eq_zero, mul_zero,
      zero_add] at h0
    exact h0
  have hvar_split : variance (fun s ↦ τ s θ) (P θ) =
      a ^ 2 * (fisherInfo P θ).toReal + variance τ_perp (P θ) := by
    have hsq_eq : ∫ s, τ s θ ^ 2 ∂(P θ) = ∫ s, (a * u s + τ_perp s) ^ 2 ∂(P θ) :=
      integral_congr_ae (hdecomp.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs])
    rw [variance_of_integral_eq_zero hτθ_meas.aemeasurable hτ_mean.self_of_nhds,
      variance_of_integral_eq_zero hperp_lp.aemeasurable hperp_mean, hsq_eq]
    have h1 : Integrable (fun s ↦ a ^ 2 * u s ^ 2) (P θ) :=
      (Lp.memLp u).integrable_sq.const_mul (a ^ 2)
    have h2 : Integrable (fun s ↦ 2 * a * (τ_perp s * u s)) (P θ) :=
      (hperp_lp.integrable_mul (Lp.memLp u)).const_mul (2 * a)
    rw [show (fun s ↦ (a * u s + τ_perp s) ^ 2) =
        fun s ↦ (a ^ 2 * u s ^ 2 + 2 * a * (τ_perp s * u s)) + τ_perp s ^ 2 by ext s; ring,
      integral_add (f := fun s ↦ a ^ 2 * u s ^ 2 + 2 * a * (τ_perp s * u s))
        (g := fun s ↦ τ_perp s ^ 2) (h1.add h2) hperp_lp.integrable_sq,
      integral_add h1 h2,
      integral_const_mul, integral_const_mul, horth_int, mul_zero, add_zero,
      ← hP.toReal_fisherInfo_eq_integral_sq]
  have hscore_eq := score_equation_of_genEstimator hP hτθ_meas hτθ_lp hτθ_cont hτ'_meas hτ'_lp
    hτ'_cont hτ_lp hτ_rem hτ_mean hτ_deriv
  have hint_uτ : ∫ s, u s * τ s θ ∂(P θ) = a * (fisherInfo P θ).toReal := by
    have hprod_eq : ∫ s, u s * τ s θ ∂(P θ) = ∫ s, u s * (a * u s + τ_perp s) ∂(P θ) :=
      integral_congr_ae (hdecomp.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs])
    rw [hprod_eq]
    have h1 : Integrable (fun s ↦ a * u s ^ 2) (P θ) := (Lp.memLp u).integrable_sq.const_mul a
    have h2 : Integrable (fun s ↦ τ_perp s * u s) (P θ) := hperp_lp.integrable_mul (Lp.memLp u)
    rw [show (fun s ↦ u s * (a * u s + τ_perp s)) =
        fun s ↦ a * u s ^ 2 + τ_perp s * u s by ext s; ring,
      integral_add (f := fun s ↦ a * u s ^ 2) (g := fun s ↦ τ_perp s * u s) h1 h2,
      integral_const_mul, horth_int, add_zero,
      ← hP.toReal_fisherInfo_eq_integral_sq]
  have hnum : (∫ s, deriv (fun v ↦ τ s v) θ ∂(P θ)) ^ 2 = a ^ 2 * (fisherInfo P θ).toReal ^ 2 := by
    have hd_eq : ∫ s, deriv (fun v ↦ τ s v) θ ∂(P θ) = -a * (fisherInfo P θ).toReal := by linarith
    rw [hd_eq, neg_mul, neg_sq, mul_pow]
  have hlam : lambdaInfo P τ θ =
      a ^ 2 * (fisherInfo P θ).toReal ^ 2 /
        (a ^ 2 * (fisherInfo P θ).toReal + variance τ_perp (P θ)) := by
    rw [lambdaInfo_apply, hnum, hvar_split]
  refine ⟨hvar_split, hlam, fun ha hI hperp_pos ↦ ?_⟩
  rw [hlam]
  have hden_pos : 0 < a ^ 2 * (fisherInfo P θ).toReal + variance τ_perp (P θ) := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith [sq_pos_of_ne_zero ha]

end CramerRaoAndOrthogonalSplit

/-! ### Marginal score generalized estimator `\eqref{eq:score-map}` -/

section MarginalScoreEstimator

variable {S 𝒴 𝓩 : Type*} [MeasurableSpace S] [MeasurableSpace 𝒴] [MeasurableSpace 𝓩]

private lemma variance_comp_map {μ : Measure S} {t : S → 𝒴} (ht : Measurable t)
    {f : 𝒴 → ℝ} (hf : AEMeasurable f (μ.map t)) :
    variance (fun s ↦ f (t s)) μ = variance f (μ.map t) := by
  have hint1 : ∫ x, f (t x) ∂μ = ∫ y, f y ∂(μ.map t) :=
    (integral_map ht.aemeasurable hf.aestronglyMeasurable).symm
  have hsub : AEMeasurable (fun y ↦ (f y - ∫ z, f z ∂(μ.map t)) ^ 2) (μ.map t) :=
    (hf.sub_const _).pow_const 2
  have hint2 : ∫ s, (f (t s) - ∫ y, f y ∂(μ.map t)) ^ 2 ∂μ =
      ∫ y, (f y - ∫ z, f z ∂(μ.map t)) ^ 2 ∂(μ.map t) :=
    (integral_map ht.aemeasurable hsub.aestronglyMeasurable).symm
  change variance (f ∘ t) μ = variance f (μ.map t)
  rw [variance_eq_integral (hf.comp_measurable ht), variance_eq_integral hf]
  simp only [Function.comp_apply, hint1, hint2]

private lemma cast_lp_ae {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) (v : Lp ℝ 2 μ₁) : ((h ▸ v : Lp ℝ 2 μ₂) : α → ℝ) =ᵐ[μ₁] v := by
  cases h
  exact EventuallyEq.rfl

private lemma exists_measurable_left_inv_of_measurableEmbedding {ψ : 𝒴 → 𝓩}
    (hψ : MeasurableEmbedding ψ) [Nonempty 𝒴] :
    ∃ ψ_inv : 𝓩 → 𝒴, Measurable ψ_inv ∧ ∀ y : 𝒴, ψ_inv (ψ y) = y := by
  classical
  let y₀ : 𝒴 := Classical.arbitrary 𝒴
  let ψ_inv : 𝓩 → 𝒴 := fun z ↦ if hz : z ∈ Set.range ψ then Classical.choose hz else y₀
  refine ⟨ψ_inv, fun A hA ↦ ?_, fun y ↦ ?_⟩
  · have hpre : ψ_inv ⁻¹' A = (ψ '' A) ∪ (if y₀ ∈ A then (Set.range ψ)ᶜ else ∅) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, ψ_inv]
      by_cases hz : z ∈ Set.range ψ
      · rcases hz with ⟨y, rfl⟩
        have hch : Classical.choose (⟨y, rfl⟩ : ψ y ∈ Set.range ψ) = y :=
          hψ.injective (Classical.choose_spec (⟨y, rfl⟩ : ψ y ∈ Set.range ψ))
        rw [dite_eq_left ⟨y, rfl⟩, hch]
        constructor
        · intro hy; exact Or.inl ⟨y, hy, rfl⟩
        · rintro (⟨y', hy', heq⟩ | h2)
          · exact hψ.injective heq ▸ hy'
          · split_ifs at h2 <;> simp_all
      · rw [dite_eq_right hz]
        constructor
        · intro hy₀; exact Or.inr (by split_ifs; exact hz)
        · rintro (⟨y, _, rfl⟩ | h2)
          · exact absurd ⟨y, rfl⟩ hz
          · split_ifs at h2 with hy₀
            · exact hy₀
            · simp at h2
    rw [hpre]
    refine (hψ.measurableSet_image.mpr hA).union ?_
    split_ifs
    · exact hψ.measurableSet_range.compl
    · exact MeasurableSet.empty
  · have hz : ψ y ∈ Set.range ψ := ⟨y, rfl⟩
    dsimp [ψ_inv]
    rw [dite_eq_left hz]
    exact hψ.injective (Classical.choose_spec hz)

/-- Marginal score generalized estimator associated with a statistic $t : S \to \mathcal{Y}$
and marginal parametric score $u_t : \mathbb{R} \times \mathcal{Y} \to \mathbb{R}$:
$\tau_t(s, \theta) = u_t(\theta, t(s))$. -/
def marginalScoreGenEstimator (t : S → 𝒴) (u_t : ℝ → 𝒴 → ℝ) (s : S) (θ : ℝ) : ℝ :=
  u_t θ (t s)

omit [MeasurableSpace S] [MeasurableSpace 𝒴] in
/-- Definitional unfolding of `marginalScoreGenEstimator`. -/
lemma marginalScoreGenEstimator_def (t : S → 𝒴) (u_t : ℝ → 𝒴 → ℝ) :
    marginalScoreGenEstimator t u_t = fun s θ ↦ u_t θ (t s) := by rfl

omit [MeasurableSpace S] [MeasurableSpace 𝒴] in
/-- Pointwise evaluation of `marginalScoreGenEstimator`. -/
@[simp, grind =] theorem marginalScoreGenEstimator_apply (t : S → 𝒴) (u_t : ℝ → 𝒴 → ℝ)
    (s : S) (θ : ℝ) : marginalScoreGenEstimator t u_t s θ = u_t θ (t s) := by rfl

/-- Marginal Fisher information identity: for a measurable statistic $t$ whose induced marginal
family $Q_\theta = (P_\theta)_* t$ admits regular parametric score $u_t$,
$\Lambda(\tau_t)(\theta) = I_t(\theta) \le I_P(\theta)$ and
$\mathrm{Eff}(\tau_t)(\theta) = I_t(\theta) / I_P(\theta)$. -/
theorem lambdaInfo_marginalScoreGenEstimator {P : ℝ → Measure S} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : S → 𝒴} (ht : Measurable t)
    {uR : Lp ℝ 2 ((P θ).map t)} (hQ : HasScoreAt (fun s ↦ (P s).map t) θ uR)
    {uR_param : ℝ → 𝒴 → ℝ} {uR' : 𝒴 → ℝ}
    (hu_meas : Measurable (uR_param θ))
    (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param θ) 2 ((P s).map t))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, uR_param θ y ^ 2 ∂((P s).map t)) θ)
    (hu'_meas : Measurable uR')
    (hu'_lp : ∀ᶠ s in 𝓝 θ, MemLp uR' 2 ((P s).map t))
    (hu'_cont : ContinuousAt (fun s ↦ ∫ y, uR' y ^ 2 ∂((P s).map t)) θ)
    (hu_param_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param s) 2 ((P s).map t))
    (hu_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (uR_param (θ + h) y - uR_param θ y - h * uR' y) ^ 2 ∂((P (θ + h)).map t)) (𝓝[≠] 0) (𝓝 0))
    (hu_mean : ∀ᶠ s in 𝓝 θ, ∫ y, uR_param s y ∂((P s).map t) = 0)
    (hu_ae : (uR_param θ : 𝒴 → ℝ) =ᵐ[(P θ).map t] uR)
    (hu_deriv : ∀ᵐ y ∂((P θ).map t), HasDerivAt (fun s ↦ uR_param s y) (uR' y) θ) :
    lambdaInfo P (marginalScoreGenEstimator t uR_param) θ =
      (fisherInfo (fun s ↦ (P s).map t) θ).toReal ∧
      lambdaInfo P (marginalScoreGenEstimator t uR_param) θ ≤ (fisherInfo P θ).toReal ∧
      efficiency P (marginalScoreGenEstimator t uR_param) θ =
        (fisherInfo (fun s ↦ (P s).map t) θ).toReal / (fisherInfo P θ).toReal := by
  have hderiv_y_ae : (fun y ↦ deriv (fun s ↦ uR_param s y) θ) =ᵐ[(P θ).map t] uR' :=
    hu_deriv.mono fun _ hy ↦ hy.deriv
  have hderiv_s_ae : (fun s ↦ deriv (fun δ ↦ marginalScoreGenEstimator t uR_param s δ) θ) =ᵐ[P θ]
      fun s ↦ uR' (t s) :=
    ae_of_ae_map ht.aemeasurable hderiv_y_ae
  have hnum_eq : ∫ s, deriv (fun δ ↦ marginalScoreGenEstimator t uR_param s δ) θ ∂(P θ) =
      ∫ y, deriv (fun δ ↦ uR_param δ y) θ ∂((P θ).map t) := by
    rw [integral_congr_ae hderiv_s_ae, integral_congr_ae hderiv_y_ae,
      ← integral_map ht.aemeasurable hu'_meas.aestronglyMeasurable]
  have hvar_eq : variance (fun s ↦ marginalScoreGenEstimator t uR_param s θ) (P θ) =
      variance (uR_param θ) ((P θ).map t) :=
    variance_comp_map ht hu_meas.aemeasurable
  have hlam_eq : lambdaInfo P (marginalScoreGenEstimator t uR_param) θ =
      genEstimatorLambda (fun s ↦ (P s).map t) uR_param θ := by
    rw [lambdaInfo_apply, genEstimatorLambda_def, hnum_eq, hvar_eq]
  obtain ⟨h1, h2, h3⟩ := hQ.fisherInfo_map_eq_genEstimatorLambda t hu_meas hu_lp hu_cont hu'_meas
    hu'_lp hu'_cont hu_param_lp hu_rem hu_mean hu_ae hu_deriv
  have hlam_fi : lambdaInfo P (marginalScoreGenEstimator t uR_param) θ =
      (fisherInfo (fun s ↦ (P s).map t) θ).toReal := by
    rw [hlam_eq, ← h3, ← h2, ← h1]
  refine ⟨hlam_fi, ?_, ?_⟩
  · rw [hlam_fi]
    exact ENNReal.toReal_mono hP.fisherInfo_ne_top (hP.fisherInfo_map_le ht hQ)
  · rw [efficiency_apply, hlam_fi]

/-- Relabeling invariance under a measurable embedding $\psi : \mathcal{Y} \hookrightarrow
\mathcal{Z}$: the marginal model of $\psi \circ t$ has identical Fisher information
$I_{\psi \circ t}(\theta) = I_t(\theta)$ and its marginal score generalized estimator agrees
$P_\theta$-almost everywhere with $\tau_t(\cdot, \theta)$. -/
theorem marginalScoreGenEstimator_comp_injective {P : ℝ → Measure S} {θ : ℝ}
    {t : S → 𝒴} (ht : Measurable t) {ψ : 𝒴 → 𝓩} (hψ : MeasurableEmbedding ψ)
    {v_t : Lp ℝ 2 ((P θ).map t)} (hQt : HasScoreAt (fun s ↦ (P s).map t) θ v_t)
    {v_ψt : Lp ℝ 2 ((P θ).map (ψ ∘ t))}
    (hQψt : HasScoreAt (fun s ↦ (P s).map (ψ ∘ t)) θ v_ψt)
    {u_t : ℝ → 𝒴 → ℝ} {u_ψt : ℝ → 𝓩 → ℝ}
    (hu_t : (u_t θ : 𝒴 → ℝ) =ᵐ[(P θ).map t] v_t)
    (hu_ψt : (u_ψt θ : 𝓩 → ℝ) =ᵐ[(P θ).map (ψ ∘ t)] v_ψt) :
    fisherInfo (fun s ↦ (P s).map (ψ ∘ t)) θ = fisherInfo (fun s ↦ (P s).map t) θ ∧
      (fun s ↦ marginalScoreGenEstimator (ψ ∘ t) u_ψt s θ) =ᵐ[P θ]
        fun s ↦ marginalScoreGenEstimator t u_t s θ := by
  have hQt_prob : IsProbabilityMeasure ((P θ).map t) := hQt.isProbabilityMeasure
  have hne_y : Nonempty 𝒴 := by
    by_contra! hempty
    have h0 : ((P θ).map t) Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set 𝒴), measure_empty]
    exact zero_ne_one (h0.symm.trans measure_univ)
  obtain ⟨ψ_inv, hψ_inv, hleft⟩ := exists_measurable_left_inv_of_measurableEmbedding hψ
  let κ : Kernel 𝓩 𝒴 := Kernel.deterministic ψ_inv hψ_inv
  have hmap_all : ∀ s : ℝ, (P s).map (ψ ∘ t) = ((P s).map t).map ψ := fun s ↦
    (Measure.map_map hψ.measurable ht).symm
  have hsuff : (fun s ↦ κ ∘ₘ (((P s).map t).map ψ)) =ᶠ[𝓝 θ] fun s ↦ (P s).map t :=
    Eventually.of_forall fun s ↦ by
      dsimp only [κ]
      rw [Measure.deterministic_comp_eq_map hψ_inv, Measure.map_map hψ_inv hψ.measurable]
      have hcomp : ψ_inv ∘ ψ = id := funext hleft
      rw [hcomp, Measure.map_id]
  have hQ_map : HasScoreAt (fun s ↦ ((P s).map t).map ψ) θ (hmap_all θ ▸ v_ψt) :=
    (hasScoreAt_congr_nhds (Eventually.of_forall hmap_all) (hmap_all θ) v_ψt).mp hQψt
  have hfi : fisherInfo (fun s ↦ (P s).map (ψ ∘ t)) θ = fisherInfo (fun s ↦ (P s).map t) θ := by
    rw [show (fun s ↦ (P s).map (ψ ∘ t)) = fun s ↦ ((P s).map t).map ψ from funext hmap_all]
    exact hQt.fisherInfo_map_eq_of_comp_eventuallyEq hψ.measurable hQ_map hsuff
  have hae_v : (v_t : 𝒴 → ℝ) =ᵐ[(P θ).map t] fun y ↦ (hmap_all θ ▸ v_ψt : Lp ℝ 2 _) (ψ y) :=
    hQt.score_ae_eq_comp_of_comp_eventuallyEq hψ.measurable hQ_map hsuff
  have hcast_v : ((hmap_all θ ▸ v_ψt : Lp ℝ 2 (((P θ).map t).map ψ)) : 𝓩 → ℝ) =ᵐ[(P θ).map (ψ ∘ t)]
      v_ψt :=
    cast_lp_ae (hmap_all θ) v_ψt
  have hae_u_t : (fun s ↦ u_t θ (t s)) =ᵐ[P θ] fun s ↦ v_t (t s) :=
    ae_of_ae_map ht.aemeasurable hu_t
  have hae_vt_vψt : (fun s ↦ v_t (t s)) =ᵐ[P θ]
      fun s ↦ (hmap_all θ ▸ v_ψt : Lp ℝ 2 _) (ψ (t s)) :=
    ae_of_ae_map ht.aemeasurable hae_v
  have hae_cast_s : (fun s ↦ (hmap_all θ ▸ v_ψt : Lp ℝ 2 _) (ψ (t s))) =ᵐ[P θ]
      fun s ↦ v_ψt (ψ (t s)) :=
    ae_of_ae_map (hψ.measurable.comp ht).aemeasurable hcast_v
  have hae_u_ψt : (fun s ↦ u_ψt θ (ψ (t s))) =ᵐ[P θ] fun s ↦ v_ψt (ψ (t s)) :=
    ae_of_ae_map (hψ.measurable.comp ht).aemeasurable hu_ψt
  refine ⟨hfi, ?_⟩
  filter_upwards [hae_u_ψt, hae_cast_s, hae_vt_vψt, hae_u_t] with s h1 h2 h3 h4
  simp only [marginalScoreGenEstimator_apply, Function.comp_apply]
  exact h1.trans (h2.symm.trans (h3.symm.trans h4.symm))

/-- Relabeling invariance under a measurable equivalence $e : \mathcal{Y} \simeq^m \mathcal{Z}$. -/
theorem marginalScoreGenEstimator_comp_measurableEquiv {P : ℝ → Measure S} {θ : ℝ}
    {t : S → 𝒴} (ht : Measurable t) (e : 𝒴 ≃ᵐ 𝓩)
    {v_t : Lp ℝ 2 ((P θ).map t)} (hQt : HasScoreAt (fun s ↦ (P s).map t) θ v_t)
    {v_et : Lp ℝ 2 ((P θ).map (e ∘ t))}
    (hQet : HasScoreAt (fun s ↦ (P s).map (e ∘ t)) θ v_et)
    {u_t : ℝ → 𝒴 → ℝ} {u_et : ℝ → 𝓩 → ℝ}
    (hu_t : (u_t θ : 𝒴 → ℝ) =ᵐ[(P θ).map t] v_t)
    (hu_et : (u_et θ : 𝓩 → ℝ) =ᵐ[(P θ).map (e ∘ t)] v_et) :
    fisherInfo (fun s ↦ (P s).map (e ∘ t)) θ = fisherInfo (fun s ↦ (P s).map t) θ ∧
      (fun s ↦ marginalScoreGenEstimator (e ∘ t) u_et s θ) =ᵐ[P θ]
        fun s ↦ marginalScoreGenEstimator t u_t s θ :=
  marginalScoreGenEstimator_comp_injective ht e.measurableEmbedding hQt hQet hu_t hu_et

/-- Among generalized estimators factoring through $t$ at every $\theta$, the marginal score
generalized estimator $\tau_t$ maximizes $\Lambda$ and $\mathrm{Eff}$. -/
theorem eff_comp_le_eff_marginalScore {P : ℝ → Measure S} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : S → 𝒴} (ht : Measurable t)
    {uR : Lp ℝ 2 ((P θ).map t)} (hQ : HasScoreAt (fun s ↦ (P s).map t) θ uR)
    {uR_param : ℝ → 𝒴 → ℝ} {uR' : 𝒴 → ℝ}
    (hu_meas : Measurable (uR_param θ))
    (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param θ) 2 ((P s).map t))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, uR_param θ y ^ 2 ∂((P s).map t)) θ)
    (hu'_meas : Measurable uR')
    (hu'_lp : ∀ᶠ s in 𝓝 θ, MemLp uR' 2 ((P s).map t))
    (hu'_cont : ContinuousAt (fun s ↦ ∫ y, uR' y ^ 2 ∂((P s).map t)) θ)
    (hu_param_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param s) 2 ((P s).map t))
    (hu_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (uR_param (θ + h) y - uR_param θ y - h * uR' y) ^ 2 ∂((P (θ + h)).map t)) (𝓝[≠] 0) (𝓝 0))
    (hu_mean : ∀ᶠ s in 𝓝 θ, ∫ y, uR_param s y ∂((P s).map t) = 0)
    (hu_ae : (uR_param θ : 𝒴 → ℝ) =ᵐ[(P θ).map t] uR)
    (hu_deriv : ∀ᵐ y ∂((P θ).map t), HasDerivAt (fun s ↦ uR_param s y) (uR' y) θ)
    {φ : ℝ → 𝒴 → ℝ} {φ' : 𝒴 → ℝ}
    (hφθ_meas : Measurable (φ θ))
    (hφθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (φ θ) 2 ((P s).map t))
    (hφθ_cont : ContinuousAt (fun s ↦ ∫ y, φ θ y ^ 2 ∂((P s).map t)) θ)
    (hφ'_meas : Measurable φ')
    (hφ'_lp : ∀ᶠ s in 𝓝 θ, MemLp φ' 2 ((P s).map t))
    (hφ'_cont : ContinuousAt (fun s ↦ ∫ y, φ' y ^ 2 ∂((P s).map t)) θ)
    (hφ_lp : ∀ᶠ s in 𝓝 θ, MemLp (φ s) 2 ((P s).map t))
    (hφ_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (φ (θ + h) y - φ θ y - h * φ' y) ^ 2 ∂((P (θ + h)).map t)) (𝓝[≠] 0) (𝓝 0))
    (hφ_mean : ∀ᶠ s in 𝓝 θ, ∫ y, φ s y ∂((P s).map t) = 0)
    (hφ_deriv : ∀ᵐ y ∂((P θ).map t), HasDerivAt (fun s ↦ φ s y) (φ' y) θ) :
    lambdaInfo P (fun s δ ↦ φ δ (t s)) θ ≤ lambdaInfo P (marginalScoreGenEstimator t uR_param) θ ∧
      efficiency P (fun s δ ↦ φ δ (t s)) θ ≤
        efficiency P (marginalScoreGenEstimator t uR_param) θ := by
  have hderiv_y_ae : (fun y ↦ deriv (fun s ↦ φ s y) θ) =ᵐ[(P θ).map t] φ' :=
    hφ_deriv.mono fun _ hy ↦ hy.deriv
  have hderiv_s_ae : (fun s ↦ deriv (fun δ ↦ φ δ (t s)) θ) =ᵐ[P θ] fun s ↦ φ' (t s) :=
    ae_of_ae_map ht.aemeasurable hderiv_y_ae
  have hlam_φ : lambdaInfo P (fun s δ ↦ φ δ (t s)) θ =
      genEstimatorLambda (fun s ↦ (P s).map t) φ θ := by
    rw [lambdaInfo_apply, genEstimatorLambda_def, integral_congr_ae hderiv_s_ae,
      integral_congr_ae hderiv_y_ae, ← integral_map ht.aemeasurable hφ'_meas.aestronglyMeasurable,
      variance_comp_map ht hφθ_meas.aemeasurable]
  obtain ⟨hlam_marg, _, _⟩ := lambdaInfo_marginalScoreGenEstimator hP ht hQ hu_meas hu_lp hu_cont
    hu'_meas hu'_lp hu'_cont hu_param_lp hu_rem hu_mean hu_ae hu_deriv
  have hle : lambdaInfo P (fun s δ ↦ φ δ (t s)) θ ≤
      lambdaInfo P (marginalScoreGenEstimator t uR_param) θ := by
    rw [hlam_φ, hlam_marg]
    exact hQ.genEstimatorLambda_le_fisherInfo hφθ_meas hφθ_lp hφθ_cont hφ'_meas hφ'_lp
      hφ'_cont hφ_lp hφ_rem hφ_mean hφ_deriv
  exact ⟨hle, div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg⟩

/-- Dominance of the marginal score generalized estimator over the expectation generalized
estimator: $\Lambda(\tau_{E(t)})(\theta) \le \Lambda(\tau_t)(\theta)$ and
$\mathrm{Eff}(\tau_{E(t)})(\theta) \le \mathrm{Eff}(\tau_t)(\theta)$. -/
theorem eff_expectationGenEstimator_le_eff_marginalScore {P : ℝ → Measure S} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : S → ℝ} (ht : Measurable t)
    (ht_lp : ∀ᶠ v in 𝓝 θ, MemLp t 2 (P v))
    (ht_cont : ContinuousAt (fun v ↦ ∫ s, t s ^ 2 ∂(P v)) θ)
    {uR : Lp ℝ 2 ((P θ).map t)} (hQ : HasScoreAt (fun s ↦ (P s).map t) θ uR)
    {uR_param : ℝ → ℝ → ℝ} {uR' : ℝ → ℝ}
    (hu_meas : Measurable (uR_param θ))
    (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param θ) 2 ((P s).map t))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, uR_param θ y ^ 2 ∂((P s).map t)) θ)
    (hu'_meas : Measurable uR')
    (hu'_lp : ∀ᶠ s in 𝓝 θ, MemLp uR' 2 ((P s).map t))
    (hu'_cont : ContinuousAt (fun s ↦ ∫ y, uR' y ^ 2 ∂((P s).map t)) θ)
    (hu_param_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param s) 2 ((P s).map t))
    (hu_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (uR_param (θ + h) y - uR_param θ y - h * uR' y) ^ 2 ∂((P (θ + h)).map t)) (𝓝[≠] 0) (𝓝 0))
    (hu_mean : ∀ᶠ s in 𝓝 θ, ∫ y, uR_param s y ∂((P s).map t) = 0)
    (hu_ae : (uR_param θ : ℝ → ℝ) =ᵐ[(P θ).map t] uR)
    (hu_deriv : ∀ᵐ y ∂((P θ).map t), HasDerivAt (fun s ↦ uR_param s y) (uR' y) θ) :
    lambdaInfo P (expectationGenEstimator P t) θ ≤
      lambdaInfo P (marginalScoreGenEstimator t uR_param) θ ∧
      efficiency P (expectationGenEstimator P t) θ ≤
        efficiency P (marginalScoreGenEstimator t uR_param) θ := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let Q : ℝ → Measure ℝ := fun s ↦ (P s).map t
  have hid_lp : ∀ᶠ s in 𝓝 θ, MemLp (id : ℝ → ℝ) 2 (Q s) :=
    ht_lp.mono fun s hs ↦ (memLp_map_measure_iff aestronglyMeasurable_id ht.aemeasurable).mpr hs
  have hid_cont : ContinuousAt (fun s ↦ ∫ y, (id y) ^ 2 ∂(Q s)) θ := by
    have heq : (fun s ↦ ∫ y, (id y) ^ 2 ∂(Q s)) = fun s ↦ ∫ x, t x ^ 2 ∂(P s) := by
      ext s
      exact integral_map ht.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [heq]
    exact ht_cont
  have hpt_eq : pointEstimatorLambda P t θ = pointEstimatorLambda Q id θ := by
    have hint_eq : (fun s ↦ ∫ x, t x ∂(P s)) = fun s ↦ ∫ y, id y ∂(Q s) := by
      ext s
      exact (integral_map ht.aemeasurable aestronglyMeasurable_id).symm
    have hvar_eq : variance t (P θ) = variance id (Q θ) :=
      variance_comp_map ht aestronglyMeasurable_id.aemeasurable
    rw [pointEstimatorLambda_def, pointEstimatorLambda_def, hint_eq, hvar_eq]
  have hd_int : DifferentiableAt ℝ (fun v ↦ ∫ s, t s ∂(P v)) θ :=
    (hP.hasDerivAt_integral_of_continuousAt_integral_sq ht ht_lp ht_cont).differentiableAt
  have hfun : (fun v s ↦ expectationGenEstimator P t s v) = centeredTestStat P t := by
    ext v s
    rw [expectationGenEstimator_apply, centeredTestStat_apply]
  have hlam_exp : lambdaInfo P (expectationGenEstimator P t) θ = pointEstimatorLambda P t θ := by
    rw [lambdaInfo_eq_genEstimatorLambda, hfun]
    exact genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda ht.aestronglyMeasurable
      hd_int
  obtain ⟨hlam_marg, _, _⟩ := lambdaInfo_marginalScoreGenEstimator hP ht hQ hu_meas hu_lp hu_cont
    hu'_meas hu'_lp hu'_cont hu_param_lp hu_rem hu_mean hu_ae hu_deriv
  have hle : lambdaInfo P (expectationGenEstimator P t) θ ≤
      lambdaInfo P (marginalScoreGenEstimator t uR_param) θ := by
    rw [hlam_exp, hpt_eq, hlam_marg]
    exact hQ.pointEstimatorLambda_le_fisherInfo measurable_id hid_lp hid_cont
  exact ⟨hle, div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg⟩

end MarginalScoreEstimator

end Papers.arxiv_2607_24890
