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

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_14565.SpatialModel

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2605_14565.PosteriorDeviation
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Posterior Predictive Distribution, Oracle Standardization, and Calibration

This module formalizes Supplementary Proposition S2 (posterior predictive distribution),
Supplementary Proposition S3 (oracle standardization), simulation calibration moments, and
abnormal-signal standardized-score shift from J. T. Korley, *A Bayesian Longitudinal Spatial
Normative Model for Individualized Brain Deviation Mapping* (`arXiv:2605.14565v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.14565».map_add_multivariateGaussian_prod`,
  `Papers.«arxiv-2605.14565».hasLaw_const_add_add_of_indepFun`,
  `Papers.«arxiv-2605.14565».hasLaw_const_add_residual_of_indepFun`: Gaussian convolution and
  affine sum laws for independent multivariate Gaussians.
- `Papers.«arxiv-2605.14565».posteriorPredictiveKernel`,
  `Papers.«arxiv-2605.14565».posteriorPredictiveKernelJoint`: Markov kernels mapping subject visit
  histories (fixed-$b_i$ and joint $(Y_i, b_i)$) to the posterior predictive law
  $\mathcal{N}(\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i, \bm{S}_i + \sigma^2
  \bm{I}_R)$.
- `Papers.«arxiv-2605.14565».condDistrib_predictive_fixed_intercept`,
  `Papers.«arxiv-2605.14565».condDistrib_predictive_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».condDistrib_predictive_coord_fixed_intercept`,
  `Papers.«arxiv-2605.14565».condDistrib_predictive_coord_normativeHierarchy`: Supplementary
  Proposition S2 vector and regional scalar posterior predictive `condDistrib` laws, conditional
  means, and conditional variances.
- `Papers.«arxiv-2605.14565».hasLaw_standardizedScore`,
  `Papers.«arxiv-2605.14565».oracleStandardizedScore`,
  `Papers.«arxiv-2605.14565».condDistrib_oracleStandardizedScore_fixed_intercept`,
  `Papers.«arxiv-2605.14565».hasLaw_oracleStandardizedScore_fixed_intercept`,
  `Papers.«arxiv-2605.14565».condDistrib_oracleStandardizedScore_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».hasLaw_oracleStandardizedScore_normativeHierarchy`: Supplementary
  Proposition S3 conditional and marginal $\mathcal{N}(0, 1)$ oracle standardization.
- `Papers.«arxiv-2605.14565».integral_oracleStandardizedScore_fixed_intercept`,
  `Papers.«arxiv-2605.14565».variance_oracleStandardizedScore_fixed_intercept`,
  `Papers.«arxiv-2605.14565».integral_oracleStandardizedScore_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».variance_oracleStandardizedScore_normativeHierarchy`,
  `Papers.«arxiv-2605.14565».hasLaw_oracleStandardizedScore_abnormalVectorResponse_fixed_intercept`
  and
`Papers.«arxiv-2605.14565».hasLaw_oracleStandardizedScore_abnormalVectorResponse_normativeHierarchy`
  for calibration moments ($\mathbb{E}[Z^\circ] = 0$, $\mathrm{Var}(Z^\circ) = 1$) and
  abnormal-signal mean shift $\delta_r / \sqrt{v_{it^\star r}}$.

## Source correspondence

From `main.tex` (`arXiv:2605.14565v2`):

- Supplementary Proposition S2 (`main.tex:1385-1454`): `posteriorPredictiveKernel`,
  `posteriorPredictiveKernelJoint`, `condDistrib_predictive_*`.
- Supplementary Proposition S3 (`main.tex:1458-1513`): `hasLaw_standardizedScore`,
  `oracleStandardizedScore`, `condDistrib_oracleStandardizedScore_*`,
  `hasLaw_oracleStandardizedScore_*`.
- Simulation calibration metrics (`main.tex:1689-1696`) and `\label{eq:abnormal_signal}`
  (`main.tex:548-553`): `integral_oracleStandardizedScore_*`,
  `variance_oracleStandardizedScore_*`, `hasLaw_oracleStandardizedScore_abnormalVectorResponse_*`.
-/

public section

namespace Papers.arxiv_2605_14565

open MeasureTheory ProbabilityTheory Matrix BigOperators Real
open scoped ENNReal NNReal InnerProductSpace

/-! ### Gaussian convolution and predictive Markov kernels -/

section PredictiveKernels

variable {P_cov R V : Type*} [Fintype R] [DecidableEq R]

/-- Convolution and deterministic translation of two multivariate Gaussian laws: if
$S_1, S_2 \succeq 0$, the pushforward of $\mathcal{N}(\bm{m}_1, \bm{S}_1) \otimes
\mathcal{N}(\bm{m}_2, \bm{S}_2)$ under $(u, \varepsilon) \mapsto \bm{c} + u + \varepsilon$ is
$\mathcal{N}(\bm{c} + \bm{m}_1 + \bm{m}_2, \bm{S}_1 + \bm{S}_2)$. -/
theorem map_add_multivariateGaussian_prod (c m₁ m₂ : EuclideanSpace ℝ R) {S₁ S₂ : Matrix R R ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
        (fun p ↦ c + p.1 + p.2) =
      multivariateGaussian (c + m₁ + m₂) (S₁ + S₂) := by
  have hcomp : ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
      (fun p ↦ c + p.1 + p.2) =
      ((multivariateGaussian m₁ S₁ ∗ multivariateGaussian m₂ S₂)).map (fun z ↦ c + z) := by
    have hfun : (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ c + p.1 + p.2) =
        (fun z ↦ c + z) ∘ (fun p ↦ p.1 + p.2) := by
      ext p r
      simp [add_assoc]
    rw [Measure.conv, hfun, ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [hcomp]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_const_add, charFun_conv, charFun_multivariateGaussian hS₁,
    charFun_multivariateGaussian hS₂, charFun_multivariateGaussian (hS₁.add hS₂)]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hinner : ⟪t, c + m₁ + m₂⟫_ℝ = ⟪t, m₁⟫_ℝ + ⟪t, m₂⟫_ℝ + ⟪c, t⟫_ℝ := by
    rw [inner_add_right, inner_add_right, real_inner_comm c t]
    ring
  have hquad : t ⬝ᵥ (S₁ + S₂) *ᵥ t = t ⬝ᵥ S₁ *ᵥ t + t ⬝ᵥ S₂ *ᵥ t := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hinner, hquad]
  push_cast
  ring

/-- Sum law of two independent multivariate Gaussian random vectors with a deterministic shift: if
$\bm{u} \sim \mathcal{N}(\bm{m}_1, \bm{S}_1)$ and $\bm{\varepsilon} \sim
\mathcal{N}(\bm{m}_2, \bm{S}_2)$ are independent with $\bm{S}_1, \bm{S}_2 \succeq 0$, then
$\bm{c} + \bm{u} + \bm{\varepsilon} \sim \mathcal{N}(\bm{c} + \bm{m}_1 + \bm{m}_2,
\bm{S}_1 + \bm{S}_2)$. -/
theorem hasLaw_const_add_add_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {u ε : Ω → EuclideanSpace ℝ R} (c m₁ m₂ : EuclideanSpace ℝ R) {S₁ S₂ : Matrix R R ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hu : HasLaw u (multivariateGaussian m₁ S₁) P)
    (hε : HasLaw ε (multivariateGaussian m₂ S₂) P) (hIndep : IndepFun u ε P) :
    HasLaw (fun ω ↦ c + u ω + ε ω) (multivariateGaussian (c + m₁ + m₂) (S₁ + S₂)) P := by
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure
  refine ⟨by fun_prop, ?_⟩
  have hprod : P.map (fun ω ↦ (u ω, ε ω)) =
      (multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂) := by
    rw [hIndep.map_prod_eq_prod_map_map hu.aemeasurable hε.aemeasurable, hu.map_eq, hε.map_eq]
  have hfun : (fun ω ↦ c + u ω + ε ω) =
      (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ c + p.1 + p.2) ∘
        fun ω ↦ (u ω, ε ω) := rfl
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    (hu.aemeasurable.prodMk hε.aemeasurable), hprod]
  exact map_add_multivariateGaussian_prod c m₁ m₂ hS₁ hS₂

/-- Sum law for independent signal $\bm{u} \sim \mathcal{N}(\bm{m}, \bm{S})$ and isotropic
residual $\bm{\varepsilon} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$ with deterministic offset
$\bm{c}$: $\bm{c} + \bm{u} + \bm{\varepsilon} \sim \mathcal{N}(\bm{c} + \bm{m},
\bm{S} + \sigma^2 \bm{I}_R)$. -/
theorem hasLaw_const_add_residual_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {u ε : Ω → EuclideanSpace ℝ R} (c m : EuclideanSpace ℝ R) {S : Matrix R R ℝ}
    (hS : S.PosSemidef) (σ : ℝ) (hu : HasLaw u (multivariateGaussian m S) P)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • 1)) P) (hIndep : IndepFun u ε P) :
    HasLaw (fun ω ↦ c + u ω + ε ω) (multivariateGaussian (c + m) (S + σ ^ 2 • 1)) P := by
  have hσ2 : (σ ^ 2 • (1 : Matrix R R ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)
  simpa using hasLaw_const_add_add_of_indepFun c m 0 hS hσ2 hu hε hIndep

/-- Continuity of the posterior predictive mean vector in the observed history `y`. -/
theorem continuous_posteriorPredictiveMean [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) :
    Continuous (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new) := by
  have hcont := continuous_posteriorMean W ρ τ_u σ B X_i b_i
  change Continuous fun y ↦ posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y
  simp only [posteriorPredictiveMean_def]
  exact continuous_const.add hcont

/-- Measurability of the posterior predictive mean vector in the observed history `y`. -/
@[fun_prop]
theorem measurable_posteriorPredictiveMean [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) :
    Measurable (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new) :=
  (continuous_posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new).measurable

/-- Joint continuity of the posterior predictive mean vector in `(y, b_i)`. -/
theorem continuous_posteriorPredictiveMean_joint [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (X_new : P_cov → ℝ) :
    Continuous (fun p : (V → EuclideanSpace ℝ R) × ℝ ↦
      posteriorPredictiveMean W ρ τ_u σ B X_i p.2 X_new p.1) := by
  have hcont := continuous_posteriorMean_joint W ρ τ_u σ B X_i
  simp only [posteriorPredictiveMean_def]
  exact (continuous_const.add (continuous_snd.smul continuous_const)).add hcont

/-- Joint measurability of the posterior predictive mean vector in `(y, b_i)`. -/
@[fun_prop]
theorem measurable_posteriorPredictiveMean_joint [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (X_new : P_cov → ℝ) :
    Measurable (fun p : (V → EuclideanSpace ℝ R) × ℝ ↦
      posteriorPredictiveMean W ρ τ_u σ B X_i p.2 X_new p.1) :=
  (continuous_posteriorPredictiveMean_joint W ρ τ_u σ B X_i X_new).measurable

/-- Posterior predictive Markov kernel mapping subject $i$'s observed visits $\bm{Y}_i$ to
$\mathcal{N}(\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i(\bm{Y}_i),
\bm{S}_i + \sigma^2 \bm{I}_R)$ for fixed $(\bm{W}, \rho, \tau_u, \sigma, \bm{B}, \bm{X}_i, b_i,
\bm{X}_{it^\star})$. -/
noncomputable def posteriorPredictiveKernel [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) :
    Kernel (V → EuclideanSpace ℝ R) (EuclideanSpace ℝ R) where
  toFun y := multivariateGaussian (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y)
    (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V))
  measurable' :=
    measurable_multivariateGaussian.comp
      ((measurable_posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new).prodMk measurable_const)

@[simp]
theorem posteriorPredictiveKernel_apply [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) (y : V → EuclideanSpace ℝ R) :
    posteriorPredictiveKernel W ρ τ_u σ B X_i b_i X_new y =
      multivariateGaussian (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y)
        (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V)) :=
  (rfl)

instance instIsMarkovKernelPosteriorPredictiveKernel [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ)
    (b_i : ℝ) (X_new : P_cov → ℝ) :
    IsMarkovKernel (posteriorPredictiveKernel W ρ τ_u σ B X_i b_i X_new) :=
  ⟨fun y ↦ by rw [posteriorPredictiveKernel_apply]; infer_instance⟩

/-- Joint posterior predictive Markov kernel mapping $(\bm{Y}_i, b_i)$ to
$\mathcal{N}(\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i(\bm{Y}_i, b_i),
\bm{S}_i + \sigma^2 \bm{I}_R)$. -/
noncomputable def posteriorPredictiveKernelJoint [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (X_new : P_cov → ℝ) :
    Kernel ((V → EuclideanSpace ℝ R) × ℝ) (EuclideanSpace ℝ R) where
  toFun p := multivariateGaussian (posteriorPredictiveMean W ρ τ_u σ B X_i p.2 X_new p.1)
    (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V))
  measurable' :=
    measurable_multivariateGaussian.comp
      ((measurable_posteriorPredictiveMean_joint W ρ τ_u σ B X_i X_new).prodMk measurable_const)

@[simp]
theorem posteriorPredictiveKernelJoint_apply [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (X_new : P_cov → ℝ)
    (p : (V → EuclideanSpace ℝ R) × ℝ) :
    posteriorPredictiveKernelJoint W ρ τ_u σ B X_i X_new p =
      multivariateGaussian (posteriorPredictiveMean W ρ τ_u σ B X_i p.2 X_new p.1)
        (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V)) :=
  (rfl)

instance instIsMarkovKernelPosteriorPredictiveKernelJoint [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ)
    (X_new : P_cov → ℝ) :
    IsMarkovKernel (posteriorPredictiveKernelJoint W ρ τ_u σ B X_i X_new) :=
  ⟨fun p ↦ by rw [posteriorPredictiveKernelJoint_apply]; infer_instance⟩

end PredictiveKernels

/-! ### Supplementary Proposition S2: Posterior predictive distribution -/

section PropositionS2

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R]

private lemma aemeasurable_hist_fixed_intercept [Countable V] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) (b_i : ℝ) {u : Ω → EuclideanSpace ℝ R}
    {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    AEMeasurable (fun ω t ↦ Y t ω) P :=
  aemeasurable_pi_iff.mpr fun t ↦ by
    simp_rw [hY t, normativeVectorResponse_def]
    exact (aemeasurable_const.add hu.aemeasurable).add (hε t).aemeasurable

private lemma aemeasurable_new_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (B : Matrix P_cov R ℝ)
    (X_new : P_cov → ℝ) (b_i : ℝ) {u ε_new Y_new : Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω)) :
    AEMeasurable Y_new P := by
  change AEMeasurable (fun ω ↦ Y_new ω) P
  simp_rw [hY_new, normativeVectorResponse_def]
  exact (aemeasurable_const.add hu.aemeasurable).add hε_new.aemeasurable

private lemma aemeasurable_visit_normativeHierarchy {I : Type*} {T : I → Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) (t : T i) :
    AEMeasurable (Y i t) P := by
  change AEMeasurable (fun ω ↦ Y i t ω) P
  simp_rw [hModel.response_eq i t, normativeVectorResponse_def]
  exact ((aemeasurable_const.add
    ((hModel.hasLaw_intercept i).aemeasurable.smul aemeasurable_const)).add
    (hModel.hasLaw_deviation i).aemeasurable).add
    (hModel.hasLaw_residual i t).aemeasurable

private lemma aemeasurable_hist_intercept_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Matrix R R ℝ} {ρ : ℝ}
    {B : Matrix P_cov R ℝ} {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) [Countable (T i)]
    (t_star : T i) :
    AEMeasurable (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P :=
  (aemeasurable_pi_iff.mpr fun t : {t : T i // t ≠ t_star} ↦
    aemeasurable_visit_normativeHierarchy hModel i t.1).prodMk
    (hModel.hasLaw_intercept i).aemeasurable

private theorem condDistrib_add_indep_gaussian {Ω 𝒵 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {u ε_new Y_new : Ω → EuclideanSpace ℝ R}
    (hZ : AEMeasurable Z P) (hu : AEMeasurable u P)
    (σ : ℝ) (hε : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun (fun ω ↦ (Z ω, u ω)) ε_new P)
    {m c : 𝒵 → EuclideanSpace ℝ R} (hm : Measurable m) (hc : Measurable c)
    {S : Matrix R R ℝ} (hS : S.PosSemidef)
    (hPost : ∀ᵐ z ∂(P.map Z), condDistrib u Z P z = multivariateGaussian (m z) S)
    (hY_new : ∀ ω, Y_new ω = c (Z ω) + u ω + ε_new ω) :
    ∀ᵐ z ∂(P.map Z),
      condDistrib Y_new Z P z = multivariateGaussian (c z + m z) (S + σ ^ 2 • 1) := by
  let κ_post : Kernel 𝒵 (EuclideanSpace ℝ R) :=
    ⟨fun z ↦ multivariateGaussian (m z) S,
      measurable_multivariateGaussian.comp (hm.prodMk measurable_const)⟩
  let κ_pred : Kernel 𝒵 (EuclideanSpace ℝ R) :=
    ⟨fun z ↦ multivariateGaussian (c z + m z) (S + σ ^ 2 • 1),
      measurable_multivariateGaussian.comp ((hc.add hm).prodMk measurable_const)⟩
  have : IsMarkovKernel κ_post :=
    ⟨fun z ↦ by change IsProbabilityMeasure (multivariateGaussian (m z) S); infer_instance⟩
  have : IsMarkovKernel κ_pred :=
    ⟨fun z ↦ by
      change IsProbabilityMeasure (multivariateGaussian (c z + m z) (S + σ ^ 2 • 1))
      infer_instance⟩
  have hY_meas : AEMeasurable Y_new P := by
    have hfun : Y_new = fun ω ↦ c (Z ω) + u ω + ε_new ω := funext hY_new
    rw [hfun]
    exact ((hc.comp_aemeasurable hZ).add hu).add hε.aemeasurable
  refine condDistrib_ae_eq_of_measure_eq_compProd hZ hY_meas (κ := κ_pred) ?_
  have hZu_map : P.map (fun ω ↦ (Z ω, u ω)) = (P.map Z) ⊗ₘ κ_post := by
    rw [← compProd_map_condDistrib hZ hu]
    exact Measure.compProd_congr hPost
  let ν_ε : Measure (EuclideanSpace ℝ R) := multivariateGaussian 0 (σ ^ 2 • 1)
  have hZuε_map : P.map (fun ω ↦ ((Z ω, u ω), ε_new ω)) =
      ((P.map Z) ⊗ₘ κ_post).prod ν_ε := by
    rw [hIndep.map_prod_eq_prod_map_map (hZ.prodMk hu) hε.aemeasurable, hZu_map, hε.map_eq]
  let F : (𝒵 × EuclideanSpace ℝ R) × EuclideanSpace ℝ R → 𝒵 × EuclideanSpace ℝ R :=
    fun p ↦ (p.1.1, c p.1.1 + p.1.2 + p.2)
  have hF_meas : Measurable F :=
    (measurable_fst.comp measurable_fst).prodMk
      (((hc.comp (measurable_fst.comp measurable_fst)).add
        (measurable_snd.comp measurable_fst)).add measurable_snd)
  have hZY_eq : (fun ω ↦ (Z ω, Y_new ω)) = F ∘ fun ω ↦ ((Z ω, u ω), ε_new ω) := by
    ext ω <;> simp [F, hY_new]
  rw [hZY_eq, ← AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable
    ((hZ.prodMk hu).prodMk hε.aemeasurable), hZuε_map]
  ext s hs
  rw [Measure.map_apply hF_meas hs, Measure.compProd_apply hs,
    ← lintegral_indicator_one (hs.preimage hF_meas),
    MeasureTheory.lintegral_prod _
      ((measurable_one.indicator (hs.preimage hF_meas)).aemeasurable),
    Measure.lintegral_compProd]
  · refine lintegral_congr fun z ↦ ?_
    have hinner_meas : Measurable (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦
        c z + p.1 + p.2) :=
      (measurable_const.add measurable_fst).add measurable_snd
    have hconv : ((κ_post z).prod ν_ε).map (fun p ↦ c z + p.1 + p.2) = κ_pred z := by
      have hσ2 : (σ ^ 2 • (1 : Matrix R R ℝ)).PosSemidef :=
        Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)
      exact (map_add_multivariateGaussian_prod (c z) (m z) 0 hS hσ2).trans (by
        simp only [add_zero]
        rfl)
    rw [← hconv, Measure.map_apply hinner_meas (measurable_prodMk_left hs),
      ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage hinner_meas),
      MeasureTheory.lintegral_prod _
        (measurable_one.indicator ((measurable_prodMk_left hs).preimage hinner_meas)).aemeasurable]
    rfl
  · refine Measurable.lintegral_prod_right' ?_
    exact measurable_const.indicator (hs.preimage hF_meas)

private theorem condDistrib_coord_of_multivariateGaussian {Ω 𝒵 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {Y_new : Ω → EuclideanSpace ℝ R}
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y_new P)
    {μ : 𝒵 → EuclideanSpace ℝ R} {S_mat : Matrix R R ℝ} (hS : S_mat.PosSemidef)
    (hPost : ∀ᵐ z ∂(P.map Z), condDistrib Y_new Z P z = multivariateGaussian (μ z) S_mat)
    (r : R) :
    ∀ᵐ z ∂(P.map Z),
      condDistrib (fun ω ↦ Y_new ω r) Z P z =
        gaussianReal (μ z r) (S_mat r r).toNNReal := by
  have hcomp := condDistrib_comp (Ω' := ℝ) hZ hY (f := fun v : EuclideanSpace ℝ R ↦ v r)
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
  filter_upwards [hcomp, hPost] with z hcz hpz
  exact hcz.trans <|
    (Kernel.map_apply _ (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable z).trans <|
    (congrArg (Measure.map (fun v : EuclideanSpace ℝ R ↦ v r)) hpz).trans <|
    (measurePreserving_eval_multivariateGaussian hS (μ := μ z) (i := r)).map_eq

/-- **Supplementary Proposition S2 (`main.tex:1385-1454`, fixed-`b_i` `condDistrib` form)**:
Under mutually independent $\bm{u}_i \sim \mathcal{N}(\bm{0}, \tau_u^2 \bm{Q}(\rho)^{-1})$,
history residuals $\bm{\varepsilon}_{it} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$, and future
residual $\bm{\varepsilon}_{it^\star}^{\mathrm{new}} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$,
the regular conditional distribution of $\bm{Y}_{it^\star}^{\mathrm{new}}$ given
$\{\bm{Y}_{it}\}_{t \in V}$ equals
$\mathcal{N}(\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i, \bm{S}_i + \sigma^2 \bm{I}_R)$
almost everywhere under the marginal law of $\bm{Y}_i$. -/
theorem condDistrib_predictive_fixed_intercept [Fintype V] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω)) :
    condDistrib Y_new (fun ω t ↦ Y t ω) P =ᵐ[P.map (fun ω t ↦ Y t ω)]
      posteriorPredictiveKernel W ρ τ_u σ B X_i b_i X_new := by
  classical
  have hIndep_hist : iIndepFun (Option.elim · u ε) P :=
    hIndep.precomp (g := Sum.inl) (fun _ _ h ↦ Sum.inl.inj h)
  have hPost := condDistrib_deviation_fixed_intercept hQ hτ hσ B X_i b_i hu hε hIndep_hist hY
  have hIndep_pair : IndepFun (fun ω ↦ (fun t ↦ Y t ω, u ω)) ε_new P := by
    let S : Finset (Option V ⊕ Unit) := Finset.univ.image Sum.inl
    let T : Finset (Option V ⊕ Unit) := {Sum.inr ()}
    have hST : Disjoint S T := by simp [S, T]
    have hm : ∀ k : Option V ⊕ Unit,
        AEMeasurable (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new) k) P := by
      rintro ((_ | t) | _)
      · exact hu.aemeasurable
      · exact (hε t).aemeasurable
      · exact hε_new.aemeasurable
    have hind := hIndep.indepFun_finset₀ S T hST hm
    have hφ : Measurable (fun f : (k : S) → EuclideanSpace ℝ R ↦
        ((fun t ↦ normativeVectorResponse B (X_i t) b_i
          (f ⟨Sum.inl none, by simp [S]⟩) (f ⟨Sum.inl (some t), by simp [S]⟩)),
          f ⟨Sum.inl none, by simp [S]⟩)) := by
      refine (measurable_pi_iff.mpr fun t ↦ ?_).prodMk (measurable_pi_apply _)
      simp only [normativeVectorResponse_def]
      exact (measurable_const.add (measurable_pi_apply _)).add (measurable_pi_apply _)
    have hψ : Measurable (fun f : (k : T) → EuclideanSpace ℝ R ↦
        f ⟨Sum.inr (), by simp [T]⟩) :=
      measurable_pi_apply _
    have hind' := hind.comp hφ hψ
    have hcomp_eq : (fun ω ↦ (fun t ↦ Y t ω, u ω)) =
        (fun f : (k : S) → EuclideanSpace ℝ R ↦
          ((fun t ↦ normativeVectorResponse B (X_i t) b_i
            (f ⟨Sum.inl none, by simp [S]⟩) (f ⟨Sum.inl (some t), by simp [S]⟩)),
            f ⟨Sum.inl none, by simp [S]⟩)) ∘
          fun ω (k : S) ↦ Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new) k.1 ω := by
      ext ω <;> simp [hY]
    have hcomp_eq₂ : (fun f : (k : T) → EuclideanSpace ℝ R ↦ f ⟨Sum.inr (), by simp [T]⟩) ∘
        (fun ω (k : T) ↦ Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new) k.1 ω) = ε_new :=
      rfl
    rw [← hcomp_eq, hcomp_eq₂] at hind'
    exact hind'
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P :=
    aemeasurable_hist_fixed_intercept B X_i b_i hu hε hY
  have hS_psd : (posteriorCov W ρ τ_u σ (Fintype.card V)).PosSemidef :=
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).posSemidef
  have hc_meas : Measurable (fun _ : V → EuclideanSpace ℝ R ↦
      normativeVectorMean B X_new + b_i • onesVec R) := measurable_const
  have hPost' : ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      condDistrib u (fun ω t ↦ Y t ω) P y =
        multivariateGaussian (posteriorMean W ρ τ_u σ B X_i b_i y)
          (posteriorCov W ρ τ_u σ (Fintype.card V)) := by
    filter_upwards [hPost] with y hy
    rw [hy, posteriorDeviationKernel_apply]
  have hres := condDistrib_add_indep_gaussian (Y_new := Y_new) hY_meas hu.aemeasurable σ hε_new
    hIndep_pair (measurable_posteriorMean W ρ τ_u σ B X_i b_i) hc_meas hS_psd hPost'
    (fun ω ↦ by rw [hY_new ω, normativeVectorResponse_def])
  filter_upwards [hres] with y hy
  rw [hy, posteriorPredictiveKernel_apply, posteriorPredictiveMean_def, posteriorPredictiveCov_def]

/-- **Supplementary Proposition S2 (`main.tex:1385-1454`, full `NormativeHierarchy` form)**:
Under the full hierarchical model `NormativeHierarchy`, for any subject $i$ and held-out future
visit $t^\star \in T_i$ with history visits $V = \{t : T_i \mid t \ne t^\star\}$, the regular
conditional distribution of $\bm{Y}_{it^\star}$ given $(\{\bm{Y}_{it}\}_{t \ne t^\star}, b_i)$
equals `posteriorPredictiveKernelJoint` almost everywhere. -/
theorem condDistrib_predictive_normativeHierarchy {I : Type*} {T : I → Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)] (t_star : T i) :
    condDistrib (Y i t_star)
        (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P =ᵐ[
          P.map (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω))]
      posteriorPredictiveKernelJoint W ρ τ_u σ B
        (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (X i t_star) := by
  classical
  let V_hist := {t : T i // t ≠ t_star}
  let φ : LatentIndex Unit (fun _ : Unit ↦ V_hist) → LatentIndex I T
    | Sum.inl () => Sum.inl i
    | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr ⟨(), t⟩) => Sum.inr (Sum.inr ⟨i, t.1⟩)
  have hφ_inj : Function.Injective φ := by
    rintro (_ | (_ | ⟨⟨⟩, t₁⟩)) (_ | (_ | ⟨⟨⟩, t₂⟩)) h
    · rfl
    · cases h
    · cases h
    · cases h
    · rfl
    · cases h
    · cases h
    · cases h
    · simp only [φ, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      have ht : t₁ = t₂ := Subtype.ext h
      subst ht
      rfl
  have hModel_sub : NormativeHierarchy P W ρ B (fun (_ : Unit) (t : V_hist) ↦ X i t.1)
      σ_b τ_u σ (fun _ ↦ b i) (fun _ ↦ u i) (fun _ t ↦ ε i t.1) (fun _ t ↦ Y i t.1) :=
    { posDef_precision := hModel.posDef_precision
      hasLaw_intercept := fun _ ↦ hModel.hasLaw_intercept i
      hasLaw_deviation := fun _ ↦ hModel.hasLaw_deviation i
      hasLaw_residual := fun _ t ↦ hModel.hasLaw_residual i t.1
      indep_latent := by
        have hsub := hModel.indep_latent.precomp hφ_inj
        rw [iIndepFun_iff_iIndep] at hsub ⊢
        have hm_eq : (fun idx ↦ MeasurableSpace.comap
            (latentFamily (fun _ ↦ b i) (fun _ ↦ u i) (fun _ t ↦ ε i t.1) idx) inferInstance) =
            fun idx ↦ MeasurableSpace.comap (fun ω ↦ latentFamily b u ε (φ idx) ω)
              (instMeasurableSpaceLatentCarrier R (φ idx)) := by
          ext (_ | (_ | ⟨⟨⟩, t⟩)) <;> rfl
        rw [hm_eq]
        exact hsub
      response_eq := fun _ t ω ↦ hModel.response_eq i t.1 ω }
  have hPost := condDistrib_deviation_normativeHierarchy hModel_sub hτ hσ ()
  have hIndep_pair : IndepFun
      (fun ω ↦ ((fun t : V_hist ↦ Y i t.1 ω, b i ω), u i ω)) (ε i t_star) P := by
    let S : Finset (LatentIndex I T) := Finset.univ.image φ
    let U : Finset (LatentIndex I T) := {Sum.inr (Sum.inr ⟨i, t_star⟩)}
    have hSU : Disjoint S U := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨idx, _, hidx⟩
      rcases idx with _ | (_ | ⟨_, t⟩)
      · cases hidx
      · cases hidx
      · simp only [φ, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hidx
        exact t.2 hidx
    have hm : ∀ idx : LatentIndex I T, AEMeasurable (latentFamily b u ε idx) P := by
      rintro (j | (j | ⟨j, t⟩))
      · exact MeasurableEquiv.ulift.symm.measurable.comp_aemeasurable
          (hModel.hasLaw_intercept j).aemeasurable
      · exact (hModel.hasLaw_deviation j).aemeasurable
      · exact (hModel.hasLaw_residual j t).aemeasurable
    have hind := hModel.indep_latent.indepFun_finset₀ S U hSU hm
    have hb_in : Sum.inl i ∈ S := Finset.mem_image.mpr ⟨Sum.inl (), Finset.mem_univ _, rfl⟩
    have hu_in : Sum.inr (Sum.inl i) ∈ S :=
      Finset.mem_image.mpr ⟨Sum.inr (Sum.inl ()), Finset.mem_univ _, rfl⟩
    have hε_in : ∀ t : V_hist, Sum.inr (Sum.inr ⟨i, t.1⟩) ∈ S := fun t ↦
      Finset.mem_image.mpr ⟨Sum.inr (Sum.inr ⟨(), t⟩), Finset.mem_univ _, rfl⟩
    let proj1 : ((idx : S) → LatentCarrier R idx.1) →
        ((V_hist → EuclideanSpace ℝ R) × ℝ) × EuclideanSpace ℝ R := fun f ↦
      ((fun t : V_hist ↦ normativeVectorResponse B (X i t.1)
          (f ⟨Sum.inl i, hb_in⟩).down
          (f ⟨Sum.inr (Sum.inl i), hu_in⟩)
          (f ⟨Sum.inr (Sum.inr ⟨i, t.1⟩), hε_in t⟩),
        (f ⟨Sum.inl i, hb_in⟩).down),
        f ⟨Sum.inr (Sum.inl i), hu_in⟩)
    have hproj_b : Measurable (fun f : (idx : S) → LatentCarrier R idx.1 ↦
        (f ⟨Sum.inl i, hb_in⟩).down) :=
      MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply _)
    have hproj1 : Measurable proj1 := by
      refine ((measurable_pi_iff.mpr fun t ↦ ?_).prodMk hproj_b).prodMk
        (measurable_pi_apply _)
      simp only [normativeVectorResponse_def]
      exact ((measurable_const.add
        (hproj_b.smul (measurable_const : Measurable fun _ ↦ onesVec R))).add
          (measurable_pi_apply _)).add (measurable_pi_apply _)
    have hproj2 : Measurable (fun f : (idx : U) → LatentCarrier R idx.1 ↦
        f ⟨Sum.inr (Sum.inr ⟨i, t_star⟩), by simp [U]⟩) :=
      measurable_pi_apply _
    have hind' := hind.comp hproj1 hproj2
    have hcomp_eq : (fun ω ↦ ((fun t : V_hist ↦ Y i t.1 ω, b i ω), u i ω)) =
        proj1 ∘ fun ω (idx : S) ↦ latentFamily b u ε idx.1 ω := by
      ext ω <;> simp [proj1, hModel.response_eq]
    have hcomp_eq₂ : (fun f : (idx : U) → LatentCarrier R idx.1 ↦
        f ⟨Sum.inr (Sum.inr ⟨i, t_star⟩), by simp [U]⟩) ∘
        (fun ω (idx : U) ↦ latentFamily b u ε idx.1 ω) = ε i t_star :=
      rfl
    rw [← hcomp_eq, hcomp_eq₂] at hind'
    exact hind'
  let Z : Ω → (V_hist → EuclideanSpace ℝ R) × ℝ :=
    fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω)
  have hZ_meas : AEMeasurable Z P :=
    aemeasurable_hist_intercept_normativeHierarchy hModel i t_star
  have hc_meas : Measurable (fun p : (V_hist → EuclideanSpace ℝ R) × ℝ ↦
      normativeVectorMean B (X i t_star) + p.2 • onesVec R) :=
    continuous_const.measurable.add (continuous_snd.measurable.smul measurable_const)
  have hS_psd : (posteriorCov W ρ τ_u σ (Fintype.card V_hist)).PosSemidef :=
    (posDef_posteriorCov hModel.posDef_precision hτ σ (Fintype.card V_hist)).posSemidef
  have hm_meas := measurable_posteriorMean_joint W ρ τ_u σ B (fun t : V_hist ↦ X i t.1)
  have hPost' : ∀ᵐ p ∂(P.map Z),
      condDistrib (u i) Z P p =
        multivariateGaussian
          (posteriorMean W ρ τ_u σ B (fun t : V_hist ↦ X i t.1) p.2 p.1)
          (posteriorCov W ρ τ_u σ (Fintype.card V_hist)) := by
    filter_upwards [hPost] with p hp
    rw [hp, posteriorDeviationKernelJoint_apply]
  have hres := condDistrib_add_indep_gaussian (Y_new := Y i t_star) hZ_meas
    (hModel.hasLaw_deviation i).aemeasurable σ (hModel.hasLaw_residual i t_star) hIndep_pair
    hm_meas hc_meas hS_psd hPost'
    (fun ω ↦ by rw [hModel.response_eq i t_star ω, normativeVectorResponse_def])
  filter_upwards [hres] with p hp
  rw [hp, posteriorPredictiveKernelJoint_apply, posteriorPredictiveMean_def,
    posteriorPredictiveCov_def]

/-- Regional scalar posterior predictive distribution (fixed-`b_i` form): for each region $r$,
the conditional law of $Y_{it^\star r}^{\mathrm{new}}$ given $\{\bm{Y}_{it}\}_{t \in V}$ is
$\mathcal{N}((\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i)_r,
(\bm{S}_i + \sigma^2 \bm{I}_R)_{rr})$ almost everywhere. -/
theorem condDistrib_predictive_coord_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      condDistrib (fun ω ↦ Y_new ω r) (fun ω t ↦ Y t ω) P y =
        gaussianReal (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y r)
          ⟨posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r,
            (posteriorPredictiveCov_diag_pos hQ hτ σ (Fintype.card V) r).le⟩ := by
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P :=
    aemeasurable_hist_fixed_intercept B X_i b_i hu hε hY
  have hYn_meas : AEMeasurable Y_new P :=
    aemeasurable_new_fixed_intercept B X_new b_i hu hε_new hY_new
  have hS : (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V)).PosSemidef :=
    (posDef_posteriorPredictiveCov hQ hτ σ (Fintype.card V)).posSemidef
  have hpred := condDistrib_predictive_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
    hIndep hY hY_new
  have hpred' : ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      condDistrib Y_new (fun ω t ↦ Y t ω) P y =
        multivariateGaussian (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y)
          (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V)) := by
    filter_upwards [hpred] with y hy
    rw [hy, posteriorPredictiveKernel_apply]
  have hcoord := condDistrib_coord_of_multivariateGaussian hY_meas hYn_meas hS hpred' r
  filter_upwards [hcoord] with y hy
  rw [hy]
  congr 1
  exact NNReal.coe_inj.mp (Real.coe_toNNReal _ (posteriorPredictiveCov_diag_pos hQ hτ σ _ r).le)

/-- Conditional predictive mean and variance in region $r$ (fixed-`b_i` form). -/
theorem conditionalMoments_predictive_coord_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    ∀ᵐ y ∂(P.map (fun ω t ↦ Y t ω)),
      ∫ x, x ∂(condDistrib (fun ω ↦ Y_new ω r) (fun ω t ↦ Y t ω) P y) =
          posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y r ∧
        Var[id; condDistrib (fun ω ↦ Y_new ω r) (fun ω t ↦ Y t ω) P y] =
          posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r := by
  filter_upwards [condDistrib_predictive_coord_fixed_intercept hQ hτ hσ B X_i b_i X_new
    hu hε hε_new hIndep hY hY_new r] with y hy
  exact ⟨by rw [hy]; exact integral_id_gaussianReal, by rw [hy]; exact variance_id_gaussianReal⟩

/-- Regional scalar posterior predictive distribution (full `NormativeHierarchy` form): for any
subject $i$, held-out visit $t^\star$, and region $r$, the conditional law of $Y_{it^\star r}$
given $(\{\bm{Y}_{it}\}_{t \ne t^\star}, b_i)$ is
$\mathcal{N}((\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i)_r,
(\bm{S}_i + \sigma^2 \bm{I}_R)_{rr})$ almost everywhere. -/
theorem condDistrib_predictive_coord_normativeHierarchy {I : Type*} {T : I → Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω))),
      condDistrib (fun ω ↦ Y i t_star ω r)
          (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P p =
        gaussianReal
          (posteriorPredictiveMean W ρ τ_u σ B
            (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) p.2 (X i t_star) p.1 r)
          ⟨posteriorPredictiveCov W ρ τ_u σ
              (Fintype.card {t : T i // t ≠ t_star}) r r,
            (posteriorPredictiveCov_diag_pos hModel.posDef_precision hτ σ
              (Fintype.card {t : T i // t ≠ t_star}) r).le⟩ := by
  let V_hist := {t : T i // t ≠ t_star}
  have hZ_meas : AEMeasurable (fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω)) P :=
    aemeasurable_hist_intercept_normativeHierarchy hModel i t_star
  have hYt_meas : AEMeasurable (Y i t_star) P :=
    aemeasurable_visit_normativeHierarchy hModel i t_star
  have hS : (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V_hist)).PosSemidef :=
    (posDef_posteriorPredictiveCov hModel.posDef_precision hτ σ (Fintype.card V_hist)).posSemidef
  have hpred := condDistrib_predictive_normativeHierarchy hModel hτ hσ i t_star
  have hpred' : ∀ᵐ p ∂(P.map (fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω))),
      condDistrib (Y i t_star) (fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω)) P p =
        multivariateGaussian
          (posteriorPredictiveMean W ρ τ_u σ B (fun t : V_hist ↦ X i t.1) p.2 (X i t_star) p.1)
          (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V_hist)) := by
    filter_upwards [hpred] with p hp
    rw [hp, posteriorPredictiveKernelJoint_apply]
  have hcoord := condDistrib_coord_of_multivariateGaussian hZ_meas hYt_meas hS hpred' r
  filter_upwards [hcoord] with p hp
  rw [hp]
  congr 1
  exact NNReal.coe_inj.mp (Real.coe_toNNReal _
    (posteriorPredictiveCov_diag_pos hModel.posDef_precision hτ σ _ r).le)

/-- Conditional predictive mean and variance in region $r$ (full `NormativeHierarchy` form). -/
theorem conditionalMoments_predictive_coord_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    ∀ᵐ p ∂(P.map (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω))),
      ∫ x, x ∂(condDistrib (fun ω ↦ Y i t_star ω r)
          (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P p) =
          posteriorPredictiveMean W ρ τ_u σ B
            (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) p.2 (X i t_star) p.1 r ∧
        Var[id; condDistrib (fun ω ↦ Y i t_star ω r)
          (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P p] =
          posteriorPredictiveCov W ρ τ_u σ (Fintype.card {t : T i // t ≠ t_star}) r r := by
  filter_upwards [condDistrib_predictive_coord_normativeHierarchy hModel hτ hσ i t_star r] with p hp
  exact ⟨by rw [hp]; exact integral_id_gaussianReal, by rw [hp]; exact variance_id_gaussianReal⟩

end PropositionS2

/-! ### Supplementary Proposition S3: Oracle standardization, moments, and abnormal-signal shift -/

section PropositionS3

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R]

/-- General scalar standardization: if $Y \sim \mathcal{N}(\mu, v)$ with $v > 0$, then
$Z = (Y - \mu) / \sqrt{v} \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_standardizedScore {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : Ω → ℝ} {μ v : ℝ} {hv_nn : 0 ≤ v} (hv : 0 < v)
    (hY : HasLaw Y (gaussianReal μ ⟨v, hv_nn⟩) P) :
    HasLaw (fun ω ↦ standardizedScore (Y ω) μ v) (gaussianReal 0 1) P := by
  have h1 := gaussianReal_sub_const hY μ
  have h2 := gaussianReal_div_const h1 √v
  have hlaw_eq :
      gaussianReal ((μ - μ) / √v) (⟨v, hv_nn⟩ / NNReal.mk (√v ^ 2) (sq_nonneg √v)) =
        gaussianReal 0 1 := by
    congr 1
    · simp
    · apply NNReal.coe_injective
      change v / √v ^ 2 = 1
      rw [Real.sq_sqrt hv_nn, div_self hv.ne']
  exact hlaw_eq ▸ h2

/-- Oracle standardized deviation score
$Z_{it^\star r}^{\circ} = (Y_{it^\star r} - \mu_{it^\star r}) / \sqrt{v_{it^\star r}}$
evaluated using the true posterior predictive mean $\mu_{it^\star r}$ and variance
$v_{it^\star r} = (\bm{S}_i + \sigma^2 \bm{I}_R)_{rr}$. -/
noncomputable def oracleStandardizedScore [Fintype V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (X_new : P_cov → ℝ)
    (y_hist : V → EuclideanSpace ℝ R) (y_new : EuclideanSpace ℝ R) (r : R) : ℝ :=
  standardizedScore (y_new r)
    (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y_hist r)
    (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r)

theorem oracleStandardizedScore_def [Fintype V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (X_new : P_cov → ℝ)
    (y_hist : V → EuclideanSpace ℝ R) (y_new : EuclideanSpace ℝ R) (r : R) :
    oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new y_hist y_new r =
      standardizedScore (y_new r)
        (posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y_hist r)
        (posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r) :=
  (rfl)

@[simp]
theorem oracleStandardizedScore_apply [Fintype V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (X_new : P_cov → ℝ)
    (y_hist : V → EuclideanSpace ℝ R) (y_new : EuclideanSpace ℝ R) (r : R) :
    oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new y_hist y_new r =
      (y_new r - posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y_hist r) /
        √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r) :=
  (rfl)

private theorem condDistrib_standardized_eq_const {Ω 𝒵 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {Y_r : Ω → ℝ} (hZ : AEMeasurable Z P) (hY_r : AEMeasurable Y_r P)
    {μ : 𝒵 → ℝ} (hμ : Measurable μ) {v : ℝ} {hv_nn : 0 ≤ v} (hv : 0 < v)
    (hCond : ∀ᵐ z ∂(P.map Z), condDistrib Y_r Z P z = gaussianReal (μ z) ⟨v, hv_nn⟩) :
    condDistrib (fun ω ↦ standardizedScore (Y_r ω) (μ (Z ω)) v) Z P =ᵐ[P.map Z]
        Kernel.const 𝒵 (gaussianReal 0 1) ∧
      HasLaw (fun ω ↦ standardizedScore (Y_r ω) (μ (Z ω)) v) (gaussianReal 0 1) P := by
  let Z_std : Ω → ℝ := fun ω ↦ standardizedScore (Y_r ω) (μ (Z ω)) v
  have hZ_std_meas : AEMeasurable Z_std P := by
    simp only [Z_std, standardizedScore_def]
    exact (hY_r.sub (hμ.comp_aemeasurable hZ)).div_const _
  let φ : 𝒵 × ℝ → 𝒵 × ℝ := fun p ↦ (p.1, standardizedScore p.2 (μ p.1) v)
  have hφ_meas : Measurable φ := by
    refine measurable_fst.prodMk ?_
    simp only [standardizedScore_def]
    exact (measurable_snd.sub (hμ.comp measurable_fst)).div_const _
  have hcomp_eq : (fun ω ↦ (Z ω, Z_std ω)) = φ ∘ fun ω ↦ (Z ω, Y_r ω) := rfl
  have hmap_cp : P.map (fun ω ↦ (Z ω, Z_std ω)) =
      (P.map Z) ⊗ₘ Kernel.const 𝒵 (gaussianReal 0 1) := by
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hZ.prodMk hY_r),
      ← compProd_map_condDistrib hZ hY_r]
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.compProd_apply hs,
      ← lintegral_indicator_one (hs.preimage hφ_meas), Measure.lintegral_compProd]
    · refine lintegral_congr_ae ?_
      filter_upwards [hCond] with z hz
      have hz_law : HasLaw (fun y : ℝ ↦ standardizedScore y (μ z) v) (gaussianReal 0 1)
          (condDistrib Y_r Z P z) := by
        rw [hz]
        exact hasLaw_standardizedScore hv (HasLaw.id (μ := gaussianReal (μ z) ⟨v, hv_nn⟩))
      have hmap_z : (condDistrib Y_r Z P z).map (fun y ↦ standardizedScore y (μ z) v) =
          gaussianReal 0 1 := hz_law.map_eq
      have hinner_meas : Measurable (fun y : ℝ ↦ standardizedScore y (μ z) v) := by
        simp only [standardizedScore_def]
        exact (measurable_id.sub measurable_const).div_const _
      rw [Kernel.const_apply, ← hmap_z, Measure.map_apply hinner_meas (measurable_prodMk_left hs),
        ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage hinner_meas)]
      rfl
    · exact measurable_const.indicator (hs.preimage hφ_meas)
  have hcond_std : condDistrib Z_std Z P =ᵐ[P.map Z] Kernel.const 𝒵 (gaussianReal 0 1) :=
    condDistrib_ae_eq_of_measure_eq_compProd hZ hZ_std_meas hmap_cp
  have hlaw_std : HasLaw Z_std (gaussianReal 0 1) P := by
    refine ⟨hZ_std_meas, ?_⟩
    have hsnd : P.map Z_std = (P.map (fun ω ↦ (Z ω, Z_std ω))).snd :=
      (Measure.snd_map_prodMk₀ hZ hZ_std_meas).symm
    rw [hsnd, hmap_cp, Measure.compProd_const, Measure.snd_prod]
  exact ⟨hcond_std, hlaw_std⟩

/-- **Supplementary Proposition S3 (`main.tex:1458-1513`, conditional fixed-`b_i` form)**:
Under the correctly specified normative model, the oracle standardized score $Z_{it^\star r}^\circ$
has conditional distribution $\mathcal{N}(0, 1)$ given history $\{\bm{Y}_{it}\}_{t \in V}$. -/
theorem condDistrib_oracleStandardizedScore_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    condDistrib
        (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new (fun t ↦ Y t ω) (Y_new ω) r)
        (fun ω t ↦ Y t ω) P =ᵐ[P.map (fun ω t ↦ Y t ω)]
      Kernel.const (V → EuclideanSpace ℝ R) (gaussianReal 0 1) := by
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P :=
    aemeasurable_hist_fixed_intercept B X_i b_i hu hε hY
  have hYr_meas : AEMeasurable (fun ω ↦ Y_new ω r) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp_aemeasurable
      (aemeasurable_new_fixed_intercept B X_new b_i hu hε_new hY_new)
  have hμ_meas : Measurable (fun y : V → EuclideanSpace ℝ R ↦
      posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
      (measurable_posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new)
  have hv_pos := posteriorPredictiveCov_diag_pos hQ hτ σ (Fintype.card V) r
  have hcond := condDistrib_predictive_coord_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
    hIndep hY hY_new r
  exact (condDistrib_standardized_eq_const hY_meas hYr_meas hμ_meas hv_pos hcond).1

/-- **Supplementary Proposition S3 (`main.tex:1458-1513`, marginal fixed-`b_i` form)**:
Under the correctly specified normative model, the oracle standardized score $Z_{it^\star r}^\circ$
is marginally standard normal: $Z_{it^\star r}^\circ \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_oracleStandardizedScore_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    HasLaw
      (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new (fun t ↦ Y t ω) (Y_new ω) r)
      (gaussianReal 0 1) P := by
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P :=
    aemeasurable_hist_fixed_intercept B X_i b_i hu hε hY
  have hYr_meas : AEMeasurable (fun ω ↦ Y_new ω r) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp_aemeasurable
      (aemeasurable_new_fixed_intercept B X_new b_i hu hε_new hY_new)
  have hμ_meas : Measurable (fun y : V → EuclideanSpace ℝ R ↦
      posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new y r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
      (measurable_posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new)
  have hv_pos := posteriorPredictiveCov_diag_pos hQ hτ σ (Fintype.card V) r
  have hcond := condDistrib_predictive_coord_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
    hIndep hY hY_new r
  exact (condDistrib_standardized_eq_const hY_meas hYr_meas hμ_meas hv_pos hcond).2

/-- **Supplementary Proposition S3 (`main.tex:1458-1513`, conditional `NormativeHierarchy` form)**:
Under `NormativeHierarchy`, for any subject $i$, held-out visit $t^\star$, and region $r$, the
conditional distribution of $Z_{it^\star r}^\circ$ given $(\{\bm{Y}_{it}\}_{t \ne t^\star}, b_i)$
equals $\mathcal{N}(0, 1)$ almost everywhere. -/
theorem condDistrib_oracleStandardizedScore_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    condDistrib
        (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B
          (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (b i ω) (X i t_star)
          (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω) (Y i t_star ω) r)
        (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω)) P =ᵐ[
          P.map (fun ω ↦ (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω, b i ω))]
      Kernel.const (({t : T i // t ≠ t_star} → EuclideanSpace ℝ R) × ℝ) (gaussianReal 0 1) := by
  let V_hist := {t : T i // t ≠ t_star}
  have hZ_meas : AEMeasurable (fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω)) P :=
    aemeasurable_hist_intercept_normativeHierarchy hModel i t_star
  have hYr_meas : AEMeasurable (fun ω ↦ Y i t_star ω r) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp_aemeasurable
      (aemeasurable_visit_normativeHierarchy hModel i t_star)
  have hμ_meas : Measurable (fun p : (V_hist → EuclideanSpace ℝ R) × ℝ ↦
      posteriorPredictiveMean W ρ τ_u σ B (fun t : V_hist ↦ X i t.1) p.2 (X i t_star) p.1 r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
      (measurable_posteriorPredictiveMean_joint W ρ τ_u σ B (fun t : V_hist ↦ X i t.1)
        (X i t_star))
  have hv_pos := posteriorPredictiveCov_diag_pos hModel.posDef_precision hτ σ
    (Fintype.card V_hist) r
  have hcond := condDistrib_predictive_coord_normativeHierarchy hModel hτ hσ i t_star r
  exact (condDistrib_standardized_eq_const hZ_meas hYr_meas hμ_meas hv_pos hcond).1

/-- **Supplementary Proposition S3 (`main.tex:1458-1513`, marginal `NormativeHierarchy` form)**:
Under `NormativeHierarchy`, for any subject $i$, held-out visit $t^\star$, and region $r$, the
oracle standardized score $Z_{it^\star r}^\circ$ is marginally $\mathcal{N}(0, 1)$. -/
theorem hasLaw_oracleStandardizedScore_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    HasLaw
      (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B
        (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (b i ω) (X i t_star)
        (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω) (Y i t_star ω) r)
      (gaussianReal 0 1) P := by
  let V_hist := {t : T i // t ≠ t_star}
  have hZ_meas : AEMeasurable (fun ω ↦ (fun t : V_hist ↦ Y i t.1 ω, b i ω)) P :=
    aemeasurable_hist_intercept_normativeHierarchy hModel i t_star
  have hYr_meas : AEMeasurable (fun ω ↦ Y i t_star ω r) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp_aemeasurable
      (aemeasurable_visit_normativeHierarchy hModel i t_star)
  have hμ_meas : Measurable (fun p : (V_hist → EuclideanSpace ℝ R) × ℝ ↦
      posteriorPredictiveMean W ρ τ_u σ B (fun t : V_hist ↦ X i t.1) p.2 (X i t_star) p.1 r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
      (measurable_posteriorPredictiveMean_joint W ρ τ_u σ B (fun t : V_hist ↦ X i t.1)
        (X i t_star))
  have hv_pos := posteriorPredictiveCov_diag_pos hModel.posDef_precision hτ σ
    (Fintype.card V_hist) r
  have hcond := condDistrib_predictive_coord_normativeHierarchy hModel hτ hσ i t_star r
  exact (condDistrib_standardized_eq_const hZ_meas hYr_meas hμ_meas hv_pos hcond).2

/-! #### Calibration moments (`main.tex:1689-1696`) -/

/-- Calibration mean (`main.tex:1689-1696`): under the fixed-`b_i` normative model,
$\mathbb{E}[Z_{it^\star r}^\circ] = 0$. -/
theorem integral_oracleStandardizedScore_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    ∫ ω, oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new (fun t ↦ Y t ω) (Y_new ω) r ∂P = 0 := by
  rw [(hasLaw_oracleStandardizedScore_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
    hIndep hY hY_new r).integral_eq, integral_id_gaussianReal]

/-- Calibration variance (`main.tex:1689-1696`): under the fixed-`b_i` normative model,
$\mathrm{Var}(Z_{it^\star r}^\circ) = 1$. -/
theorem variance_oracleStandardizedScore_fixed_intercept [Fintype V] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (r : R) :
    Var[fun ω ↦
      oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new (fun t ↦ Y t ω) (Y_new ω) r; P] = 1 := by
  rw [(hasLaw_oracleStandardizedScore_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
    hIndep hY hY_new r).variance_eq, variance_id_gaussianReal]
  rfl

/-- Calibration mean (`main.tex:1689-1696`): under `NormativeHierarchy`,
$\mathbb{E}[Z_{it^\star r}^\circ] = 0$. -/
theorem integral_oracleStandardizedScore_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    ∫ ω, oracleStandardizedScore W ρ τ_u σ B
        (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (b i ω) (X i t_star)
        (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω) (Y i t_star ω) r ∂P = 0 := by
  rw [(hasLaw_oracleStandardizedScore_normativeHierarchy hModel hτ hσ i t_star r).integral_eq,
    integral_id_gaussianReal]

/-- Calibration variance (`main.tex:1689-1696`): under `NormativeHierarchy`,
$\mathrm{Var}(Z_{it^\star r}^\circ) = 1$. -/
theorem variance_oracleStandardizedScore_normativeHierarchy {I : Type*} {T : I → Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (r : R) :
    Var[fun ω ↦ oracleStandardizedScore W ρ τ_u σ B
      (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (b i ω) (X i t_star)
      (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω) (Y i t_star ω) r; P] = 1 := by
  rw [(hasLaw_oracleStandardizedScore_normativeHierarchy hModel hτ hσ i t_star r).variance_eq,
    variance_id_gaussianReal]
  rfl

/-! #### Abnormal-signal standardized-score shift (`\label{eq:abnormal_signal}`) -/

/-- Shifting a scalar response $y$ by abnormality signal $\delta$ shifts the standardized score
$(y - \mu) / \sqrt{v}$ by $\delta / \sqrt{v}$. -/
theorem standardizedScore_abnormalResponse (y δ μ v : ℝ) :
    standardizedScore (abnormalResponse y δ) μ v = standardizedScore y μ v + δ / √v := by
  simp only [standardizedScore_def, abnormalResponse_apply]
  ring

/-- Shifting a future visit observation $\bm{Y}_{it^\star}$ by abnormality vector $\bm{\delta}$
shifts the oracle standardized score in region $r$ by $\delta_r / \sqrt{v_{it^\star r}}$. -/
theorem oracleStandardizedScore_abnormalVectorResponse [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (X_new : P_cov → ℝ)
    (y_hist : V → EuclideanSpace ℝ R) (y_new δ : EuclideanSpace ℝ R) (r : R) :
    oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new y_hist
        (abnormalVectorResponse y_new δ) r =
      oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new y_hist y_new r +
        δ r / √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r) := by
  simp only [oracleStandardizedScore_apply, abnormalVectorResponse_apply, abnormalResponse_apply]
  ring

/-- General abnormal-signal marginal shift: if $Y \sim \mathcal{N}(\mu, v)$ with $v > 0$, then the
standardized score of $Y^\ast = Y + \delta$ has law $\mathcal{N}(\delta / \sqrt{v}, 1)$. -/
theorem hasLaw_standardizedScore_abnormalResponse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} {μ v δ : ℝ} {hv_nn : 0 ≤ v} (hv : 0 < v)
    (hY : HasLaw Y (gaussianReal μ ⟨v, hv_nn⟩) P) :
    HasLaw (fun ω ↦ standardizedScore (abnormalResponse (Y ω) δ) μ v)
      (gaussianReal (δ / √v) 1) P := by
  have h0 := gaussianReal_add_const (hasLaw_standardizedScore hv hY) (δ / √v)
  simpa only [standardizedScore_abnormalResponse, zero_add] using h0

/-- Under the fixed-`b_i` normative model, injecting a regional abnormality signal $\bm{\delta}$ at
the held-out visit shifts the marginal law of $Z_{it^\star r}^\circ$ to
$\mathcal{N}(\delta_r / \sqrt{v_{it^\star r}}, 1)$. -/
theorem hasLaw_oracleStandardizedScore_abnormalVectorResponse_fixed_intercept [Fintype V]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ)
    {u ε_new Y_new : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hε_new : HasLaw ε_new (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Sum.elim (Option.elim · u ε) (fun _ : Unit ↦ ε_new)) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω))
    (hY_new : ∀ ω : Ω, Y_new ω = normativeVectorResponse B X_new b_i (u ω) (ε_new ω))
    (δ : EuclideanSpace ℝ R) (r : R) :
    HasLaw
      (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B X_i b_i X_new (fun t ↦ Y t ω)
        (abnormalVectorResponse (Y_new ω) δ) r)
      (gaussianReal (δ r / √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r)) 1) P := by
  have h0 := gaussianReal_add_const
    (hasLaw_oracleStandardizedScore_fixed_intercept hQ hτ hσ B X_i b_i X_new hu hε hε_new
      hIndep hY hY_new r)
    (δ r / √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card V) r r))
  simpa only [oracleStandardizedScore_abnormalVectorResponse, zero_add] using h0

/-- Under `NormativeHierarchy`, injecting a regional abnormality signal $\bm{\delta}$ at the
held-out visit $t^\star$ shifts the marginal law of $Z_{it^\star r}^\circ$ to
$\mathcal{N}(\delta_r / \sqrt{v_{it^\star r}}, 1)$. -/
theorem hasLaw_oracleStandardizedScore_abnormalVectorResponse_normativeHierarchy {I : Type*}
    {T : I → Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] [DecidableEq (T i)]
    (t_star : T i) (δ : EuclideanSpace ℝ R) (r : R) :
    HasLaw
      (fun ω ↦ oracleStandardizedScore W ρ τ_u σ B
        (fun t : {t : T i // t ≠ t_star} ↦ X i t.1) (b i ω) (X i t_star)
        (fun t : {t : T i // t ≠ t_star} ↦ Y i t.1 ω)
        (abnormalVectorResponse (Y i t_star ω) δ) r)
      (gaussianReal
        (δ r / √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card {t : T i // t ≠ t_star}) r r)) 1)
      P := by
  have h0 := gaussianReal_add_const
    (hasLaw_oracleStandardizedScore_normativeHierarchy hModel hτ hσ i t_star r)
    (δ r / √(posteriorPredictiveCov W ρ τ_u σ (Fintype.card {t : T i // t ≠ t_star}) r r))
  simpa only [oracleStandardizedScore_abnormalVectorResponse, zero_add] using h0

end PropositionS3

end Papers.arxiv_2605_14565
