module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kawano, Paul A. Parker, and
   Zehang Richard Li, "On Data Thinning for Model Validation in Small Area Estimation",
   arXiv:2604.04141 (v3), https://arxiv.org/abs/2604.04141. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04141.MseValidation
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Basic

/-!
# Likelihood-Based Validation with Gaussian Data Thinning

Formalization of Section 5 and Appendix J (likelihood-based validation, expected log pointwise
predictive density, and equivalence between plug-in predictive log-likelihood and precision-weighted
MSE) of Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data Thinning for Model Validation
in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.log_gaussianPDFReal`: logarithmic expansion of `gaussianPDFReal`.
- `Papers.arxiv_2604_04141.fullDataELPD`,
  `Papers.arxiv_2604_04141.fullDataELPD_eq_integral_pdf`: full-data expected log pointwise
  predictive density across `m` areas.
- `Papers.arxiv_2604_04141.multiAreaGaussianLikelihood`,
  `Papers.arxiv_2604_04141.classicalInfoCriterion`,
  `Papers.arxiv_2604_04141.classicalInfoCriterion_multiAreaGaussianLikelihood`: penalized
  in-sample deviance information criteria and their Gaussian expansion.
- `Papers.arxiv_2604_04141.thinnedDataELPD`,
  `Papers.arxiv_2604_04141.thinnedDataELPD_eq_integral_pdf`,
  `Papers.arxiv_2604_04141.plugInTestPredDensity`: thinned-data expected log pointwise
  predictive density and rescaled Gaussian plug-in predictive density.
- `Papers.arxiv_2604_04141.thinnedPredictiveLogLik`,
  `Papers.arxiv_2604_04141.measurable_thinnedPredictiveLogLik`,
  `Papers.arxiv_2604_04141.thinnedPredictiveLogLik_eq_sum`: plug-in predictive log-likelihood
  `ℓ_ε` and its pointwise quadratic expansion.
- `Papers.arxiv_2604_04141.likelihoodConst`,
  `Papers.arxiv_2604_04141.precisionWeightedSquaredError`,
  `Papers.arxiv_2604_04141.thinnedDataELPD_plugIn`: closed-form identity for thinned plug-in
  ELPD in terms of precision-weighted squared error.
- `Papers.arxiv_2604_04141.condExp_test_sub_scaled_train_sq`,
  `Papers.arxiv_2604_04141.condExp_thinnedPredictiveLogLik_eq_thinnedDataELPD`,
  `Papers.arxiv_2604_04141.condExp_thinnedPredictiveLogLik`,
  `Papers.arxiv_2604_04141.integral_thinnedPredictiveLogLik`: conditional and unconditional
  weighted-MSE equivalence of likelihood-based validation under data thinning.
- `Papers.arxiv_2604_04141.integral_thinnedPredictiveLogLik_le_iff`,
  `Papers.arxiv_2604_04141.integral_thinnedPredictiveLogLik_le_iff_thinnedOracleMSE`,
  `Papers.arxiv_2604_04141.integral_thinnedPredictiveLogLik_lt_iff_thinnedOracleMSE`:
  equivalence between expected predictive log-likelihood maximization and precision-weighted (or,
  under equal sampling variances, unweighted) oracle MSE minimization.

## Source correspondence

From `main_v2.tex`:

- Section 5 (`\label{sec:likelihood}`, lines 645--678): `fullDataELPD`,
  `fullDataELPD_eq_integral_pdf`, `multiAreaGaussianLikelihood`, `classicalInfoCriterion`,
  `classicalInfoCriterion_multiAreaGaussianLikelihood`, `thinnedDataELPD`,
  `thinnedDataELPD_eq_integral_pdf`, `plugInTestPredDensity`, `thinnedPredictiveLogLik`,
  `condExp_thinnedPredictiveLogLik`, `integral_thinnedPredictiveLogLik_le_iff`,
  `integral_thinnedPredictiveLogLik_le_iff_thinnedOracleMSE`,
  `integral_thinnedPredictiveLogLik_lt_iff_thinnedOracleMSE`.
- Appendix J (`\label{app:lik_mse}`, lines 1464--1501): `log_gaussianPDFReal`,
  `thinnedPredictiveLogLik_eq_sum`, `likelihoodConst`, `precisionWeightedSquaredError`,
  `thinnedDataELPD_plugIn`, `condExp_test_sub_scaled_train_sq`,
  `condExp_thinnedPredictiveLogLik_eq_thinnedDataELPD`, `condExp_thinnedPredictiveLogLik`,
  `integral_thinnedPredictiveLogLik`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_04141

/-! ### Section 5: Gaussian Log-Density, Information Criteria, and ELPD -/

section GaussianLogDensityAndELPD

/-- Logarithmic expansion of the univariate Gaussian probability density function
`gaussianPDFReal μ s.toNNReal x` for positive variance `0 < s`. -/
theorem log_gaussianPDFReal (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.log (gaussianPDFReal μ s.toNNReal x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * s) - (x - μ) ^ 2 / (2 * s) := by
  have h2πs : 0 < 2 * Real.pi * s := by positivity
  have hsqrt_ne : (√(2 * Real.pi * s))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos_of_pos h2πs).ne'
  rw [gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal s hs.le, Real.log_mul hsqrt_ne (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt h2πs.le, Real.log_exp]
  ring

private lemma integral_sub_sq_gaussianReal (μ c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : ℝ, (x - c) ^ 2 ∂(gaussianReal μ s.toNNReal) = (c - μ) ^ 2 + s := by
  have hlaw : HasLaw (fun x : ℝ ↦ x - μ) (gaussianReal 0 s.toNNReal)
      (gaussianReal μ s.toNNReal) :=
    ⟨(measurable_id.sub_const μ).aemeasurable, by
      simpa using gaussianReal_map_sub_const (μ := μ) (v := s.toNNReal) μ⟩
  have hcomp := hlaw.integral_comp (f := fun z : ℝ ↦ ((c - μ) - z) ^ 2) (by fun_prop)
  change ∫ x : ℝ, ((c - μ) - (x - μ)) ^ 2 ∂(gaussianReal μ s.toNNReal) =
    ∫ z : ℝ, ((c - μ) - z) ^ 2 ∂(gaussianReal 0 s.toNNReal) at hcomp
  have heq : (fun x : ℝ ↦ (x - c) ^ 2) = fun x : ℝ ↦ ((c - μ) - (x - μ)) ^ 2 := by
    ext x
    ring
  rw [heq, hcomp, integral_const_sub_sq_gaussianReal (c - μ) hs]

private lemma integrable_sub_sq_gaussianReal (μ c : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2) (gaussianReal μ v) :=
  ((memLp_id_gaussianReal' (μ := μ) (v := v) 2 ENNReal.ofNat_ne_top).sub
    (memLp_const c)).integrable_sq

private lemma integral_log_gaussianPDFReal_gaussianReal (μ μHat : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Real.log (gaussianPDFReal μHat s.toNNReal x) ∂(gaussianReal μ s.toNNReal) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * s) - (μHat - μ) ^ 2 / (2 * s) - 1 / 2 := by
  simp_rw [log_gaussianPDFReal μHat hs]
  have hint_sq : Integrable (fun x : ℝ ↦ (x - μHat) ^ 2 / (2 * s))
      (gaussianReal μ s.toNNReal) :=
    (integrable_sub_sq_gaussianReal μ μHat s.toNNReal).div_const (2 * s)
  rw [integral_sub (integrable_const _) hint_sq, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_div, integral_sub_sq_gaussianReal μ μHat hs.le]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Full-data expected log pointwise predictive density across `m` areas under independent
Gaussian data-generating distributions `N(θ_i, d_i)`. -/
def fullDataELPD {m : ℕ} (θ d : Fin m → ℝ)
    (predDensity : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ yTilde, Real.log (predDensity y i yTilde) ∂(gaussianReal (θ i) (d i).toNNReal)

lemma fullDataELPD_def {m : ℕ} (θ d : Fin m → ℝ)
    (predDensity : (Fin m → ℝ) → Fin m → ℝ → ℝ) :
    fullDataELPD θ d predDensity = fun y ↦ ∑ i : Fin m,
      ∫ yTilde, Real.log (predDensity y i yTilde) ∂(gaussianReal (θ i) (d i).toNNReal) := by
  rfl

@[simp, grind =]
lemma fullDataELPD_apply {m : ℕ} (θ d : Fin m → ℝ)
    (predDensity : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y : Fin m → ℝ) :
    fullDataELPD θ d predDensity y = ∑ i : Fin m,
      ∫ yTilde, Real.log (predDensity y i yTilde) ∂(gaussianReal (θ i) (d i).toNNReal) := by
  rfl

/-- Expresses `fullDataELPD` as a sum of Lebesgue integrals against the true area-level Gaussian
densities `gaussianPDFReal (θ i) (d i).toNNReal` when `∀ i, 0 < d i`. -/
theorem fullDataELPD_eq_integral_pdf {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) (predDensity : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y : Fin m → ℝ) :
    fullDataELPD θ d predDensity y =
      ∑ i : Fin m, ∫ yTilde,
        Real.log (predDensity y i yTilde) * gaussianPDFReal (θ i) (d i).toNNReal yTilde := by
  rw [fullDataELPD_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (d i).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hd i)).ne'
  rw [integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun yTilde ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Joint Gaussian likelihood `∏_i φ(y_i | θ_i, d_i)` across `m` independent areas with known
sampling variances `d`. -/
def multiAreaGaussianLikelihood {m : ℕ} (d : Fin m → ℝ) (y θ : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, gaussianPDFReal (θ i) (d i).toNNReal (y i)

lemma multiAreaGaussianLikelihood_def {m : ℕ} (d : Fin m → ℝ) :
    multiAreaGaussianLikelihood d = fun y θ ↦
      ∏ i : Fin m, gaussianPDFReal (θ i) (d i).toNNReal (y i) := by
  rfl

@[simp, grind =]
lemma multiAreaGaussianLikelihood_apply {m : ℕ} (d : Fin m → ℝ) (y θ : Fin m → ℝ) :
    multiAreaGaussianLikelihood d y θ =
      ∏ i : Fin m, gaussianPDFReal (θ i) (d i).toNNReal (y i) := by
  rfl

/-- Classical penalized in-sample information criterion `-2 * log p(y | θHat(y)) + λ` for a
likelihood `lik`, point estimator `thetaHat`, and complexity penalty `penalty`. -/
def classicalInfoCriterion {m : ℕ} (lik : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (thetaHat : (Fin m → ℝ) → Fin m → ℝ) (penalty : ℝ) (y : Fin m → ℝ) : ℝ :=
  -2 * Real.log (lik y (thetaHat y)) + penalty

lemma classicalInfoCriterion_def {m : ℕ} (lik : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (thetaHat : (Fin m → ℝ) → Fin m → ℝ) (penalty : ℝ) :
    classicalInfoCriterion lik thetaHat penalty = fun y ↦
      -2 * Real.log (lik y (thetaHat y)) + penalty := by
  rfl

@[simp, grind =]
lemma classicalInfoCriterion_apply {m : ℕ} (lik : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (thetaHat : (Fin m → ℝ) → Fin m → ℝ) (penalty : ℝ) (y : Fin m → ℝ) :
    classicalInfoCriterion lik thetaHat penalty y =
      -2 * Real.log (lik y (thetaHat y)) + penalty := by
  rfl

/-- Under the independent Gaussian area-level likelihood with positive variances `0 < d_i`, the
classical information criterion expands into log-variance constants, precision-weighted in-sample
residual sum of squares, and the complexity penalty. -/
theorem classicalInfoCriterion_multiAreaGaussianLikelihood {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) (thetaHat : (Fin m → ℝ) → Fin m → ℝ) (penalty : ℝ) (y : Fin m → ℝ) :
    classicalInfoCriterion (multiAreaGaussianLikelihood d) thetaHat penalty y =
      (∑ i : Fin m, Real.log (2 * Real.pi * d i)) +
        (∑ i : Fin m, (y i - thetaHat y i) ^ 2 / d i) + penalty := by
  rw [classicalInfoCriterion_apply, multiAreaGaussianLikelihood_apply, Real.log_prod]
  · simp_rw [log_gaussianPDFReal _ (hd _)]
    rw [Finset.mul_sum]
    have hsum : ∑ i : Fin m, -2 * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * d i) -
        (y i - thetaHat y i) ^ 2 / (2 * d i)) =
        ∑ i : Fin m, (Real.log (2 * Real.pi * d i) + (y i - thetaHat y i) ^ 2 / d i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : d i ≠ 0 := (hd i).ne'
      field_simp
      ring
    rw [hsum, Finset.sum_add_distrib]
  · intro i _
    have hv : (d i).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hd i)).ne'
    exact (gaussianPDFReal_pos (thetaHat y i) (d i).toNNReal (y i) hv).ne'

/-- Thinned-data expected log pointwise predictive density across `m` areas with respect to the
marginal test distributions `N((1 - ε) * θ_i, (1 - ε) * d_i)`. -/
def thinnedDataELPD {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (predDensity1 : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y1 : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ y2Tilde, Real.log (predDensity1 y1 i y2Tilde)
    ∂(gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal)

lemma thinnedDataELPD_def {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (predDensity1 : (Fin m → ℝ) → Fin m → ℝ → ℝ) :
    thinnedDataELPD θ d ε predDensity1 = fun y1 ↦ ∑ i : Fin m,
      ∫ y2Tilde, Real.log (predDensity1 y1 i y2Tilde)
        ∂(gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal) := by
  rfl

@[simp, grind =]
lemma thinnedDataELPD_apply {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (predDensity1 : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y1 : Fin m → ℝ) :
    thinnedDataELPD θ d ε predDensity1 y1 = ∑ i : Fin m,
      ∫ y2Tilde, Real.log (predDensity1 y1 i y2Tilde)
        ∂(gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal) := by
  rfl

/-- Expresses `thinnedDataELPD` as a sum of Lebesgue integrals against the marginal test Gaussian
densities `gaussianPDFReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal` when `∀ i, 0 < d i` and
`ε < 1`. -/
theorem thinnedDataELPD_eq_integral_pdf {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε1 : ε < 1)
    (predDensity1 : (Fin m → ℝ) → Fin m → ℝ → ℝ) (y1 : Fin m → ℝ) :
    thinnedDataELPD θ d ε predDensity1 y1 =
      ∑ i : Fin m, ∫ y2Tilde, Real.log (predDensity1 y1 i y2Tilde) *
        gaussianPDFReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal y2Tilde := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [thinnedDataELPD_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : 0 < (1 - ε) * d i := mul_pos h1ε (hd i)
  have hv : ((1 - ε) * d i).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y2Tilde ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Plug-in Gaussian predictive density `φ(y2_i | (1 - ε) * thetaHat1_i(y^(1)), (1 - ε) * d_i)`
for area `i`'s thinned test observation given training data `y1`. -/
def plugInTestPredDensity {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y1 : Fin m → ℝ) (i : Fin m) (y2i : ℝ) : ℝ :=
  gaussianPDFReal ((1 - ε) * thetaHat1 y1 i) ((1 - ε) * d i).toNNReal y2i

lemma plugInTestPredDensity_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    plugInTestPredDensity d ε thetaHat1 = fun y1 i y2i ↦
      gaussianPDFReal ((1 - ε) * thetaHat1 y1 i) ((1 - ε) * d i).toNNReal y2i := by
  rfl

@[simp, grind =]
lemma plugInTestPredDensity_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y1 : Fin m → ℝ) (i : Fin m) (y2i : ℝ) :
    plugInTestPredDensity d ε thetaHat1 y1 i y2i =
      gaussianPDFReal ((1 - ε) * thetaHat1 y1 i) ((1 - ε) * d i).toNNReal y2i := by
  rfl

end GaussianLogDensityAndELPD

/-! ### Plug-In Predictive Log-Likelihood under Data Thinning -/

section PlugInPredictiveLogLik

/-- Plug-in predictive log-likelihood `ℓ_ε` evaluating the rescaled training estimate
`(1 - ε) * thetaHat1(y^(1))` against the thinned test vector `y^(2)` under Gaussian densities
with variances `(1 - ε) * d_i`. -/
def thinnedPredictiveLogLik {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × ℝ) : ℝ :=
  ∑ i : Fin m, Real.log (gaussianPDFReal ((1 - ε) * thetaHat1 (multiAreaTrain ε ω) i)
    ((1 - ε) * d i).toNNReal (multiAreaTest ε ω i))

lemma thinnedPredictiveLogLik_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    thinnedPredictiveLogLik d ε thetaHat1 = fun ω ↦ ∑ i : Fin m,
      Real.log (gaussianPDFReal ((1 - ε) * thetaHat1 (multiAreaTrain ε ω) i)
        ((1 - ε) * d i).toNNReal (multiAreaTest ε ω i)) := by
  rfl

@[simp, grind =]
lemma thinnedPredictiveLogLik_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × ℝ) :
    thinnedPredictiveLogLik d ε thetaHat1 ω = ∑ i : Fin m,
      Real.log (gaussianPDFReal ((1 - ε) * thetaHat1 (multiAreaTrain ε ω) i)
        ((1 - ε) * d i).toNNReal (multiAreaTest ε ω i)) := by
  rfl

private lemma measurable_multiAreaTrain_fin {m : ℕ} (ε : ℝ) :
    Measurable (multiAreaTrain (ι := Fin m) ε) := by
  rw [measurable_pi_iff]
  exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)

private lemma measurable_multiAreaTest_fin {m : ℕ} (ε : ℝ) :
    Measurable (multiAreaTest (ι := Fin m) ε) := by
  rw [measurable_pi_iff]
  exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)

@[fun_prop]
lemma measurable_thinnedPredictiveLogLik {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) :
    Measurable (thinnedPredictiveLogLik d ε thetaHat1) := by
  have htr := measurable_multiAreaTrain_fin (m := m) ε
  have hte := measurable_multiAreaTest_fin (m := m) ε
  change Measurable fun ω : Fin m → ℝ × ℝ ↦ ∑ i : Fin m,
    Real.log (gaussianPDFReal ((1 - ε) * thetaHat1 (multiAreaTrain ε ω) i)
      ((1 - ε) * d i).toNNReal (multiAreaTest ε ω i))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hμ : Measurable fun ω : Fin m → ℝ × ℝ ↦ (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i :=
    ((measurable_pi_apply i).comp (htheta.comp htr)).const_mul (1 - ε)
  have hx : Measurable fun ω : Fin m → ℝ × ℝ ↦ multiAreaTest ε ω i :=
    (measurable_pi_apply i).comp hte
  exact Real.measurable_log.comp
    (measurable_uncurry_gaussianPDFReal.comp (hμ.prodMk (measurable_const.prodMk hx)))

/-- Pointwise quadratic expansion of the plug-in predictive log-likelihood `ℓ_ε` when
`∀ i, 0 < d i` and `ε < 1`. -/
theorem thinnedPredictiveLogLik_eq_sum {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {ε : ℝ} (hε1 : ε < 1) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × ℝ) :
    thinnedPredictiveLogLik d ε thetaHat1 ω =
      ∑ i : Fin m, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 - ε) * d i) -
        (multiAreaTest ε ω i - (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i) ^ 2 /
          (2 * (1 - ε) * d i)) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [thinnedPredictiveLogLik_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [log_gaussianPDFReal _ (mul_pos h1ε (hd i))]
  ring_nf

end PlugInPredictiveLogLik

/-! ### Appendix J: Weighted MSE Equivalence of Likelihood Validation -/

section WeightedMseEquivalence

/-- Model-independent normalization constant
`C = -m / 2 - (1 / 2) * ∑_i log(2 * π * (1 - ε) * d_i)` in the expected thinned predictive
log-likelihood. -/
def likelihoodConst {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) : ℝ :=
  -(m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ i : Fin m, Real.log (2 * Real.pi * (1 - ε) * d i)

lemma likelihoodConst_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) :
    likelihoodConst d ε =
      -(m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ i : Fin m, Real.log (2 * Real.pi * (1 - ε) * d i) := by
  rfl

/-- Precision-weighted squared estimation error
`∑_i ((1 - ε) / d_i) * (thetaHat1_i(y^(1)) - θ_i)^2` conditional on the training split `y1`. -/
def precisionWeightedSquaredError {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y1 : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ((1 - ε) / d i) * (thetaHat1 y1 i - θ i) ^ 2

lemma precisionWeightedSquaredError_def {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    precisionWeightedSquaredError θ d ε thetaHat1 =
      fun y1 ↦ ∑ i : Fin m, ((1 - ε) / d i) * (thetaHat1 y1 i - θ i) ^ 2 := by
  rfl

@[simp, grind =]
lemma precisionWeightedSquaredError_apply {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y1 : Fin m → ℝ) :
    precisionWeightedSquaredError θ d ε thetaHat1 y1 =
      ∑ i : Fin m, ((1 - ε) / d i) * (thetaHat1 y1 i - θ i) ^ 2 := by
  rfl

/-- Evaluating `thinnedDataELPD` at the Gaussian plug-in predictive density yields
`likelihoodConst d ε - (1 / 2) * precisionWeightedSquaredError θ d ε thetaHat1 y1` when
`∀ i, 0 < d i` and `ε < 1`. -/
theorem thinnedDataELPD_plugIn {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε1 : ε < 1)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y1 : Fin m → ℝ) :
    thinnedDataELPD θ d ε (plugInTestPredDensity d ε thetaHat1) y1 =
      likelihoodConst d ε - (1 / 2 : ℝ) * precisionWeightedSquaredError θ d ε thetaHat1 y1 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [thinnedDataELPD_apply, likelihoodConst_def, precisionWeightedSquaredError_apply]
  have hterm : ∀ i : Fin m,
      ∫ y2Tilde, Real.log (plugInTestPredDensity d ε thetaHat1 y1 i y2Tilde)
          ∂(gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal) =
        (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 - ε) * d i) -
          (1 / 2 : ℝ) * (((1 - ε) / d i) * (thetaHat1 y1 i - θ i) ^ 2)) - 1 / 2 := by
    intro i
    simp_rw [plugInTestPredDensity_apply]
    rw [integral_log_gaussianPDFReal_gaussianReal _ _ (mul_pos h1ε (hd i))]
    have h1ε_ne : 1 - ε ≠ 0 := h1ε.ne'
    have hdi_ne : d i ≠ 0 := (hd i).ne'
    have hmul : 2 * Real.pi * ((1 - ε) * d i) = 2 * Real.pi * (1 - ε) * d i := by ring
    rw [hmul]
    field_simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma hasLaw_rescaledTest_sub_coord {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i)
      (gaussianReal 0 (d i / (1 - ε)).toNNReal) (multiAreaThinningMeasure θ d ε) := by
  have hdiv := hasLaw_multiAreaTest_div_coord θ hd hε0 hε1 i
  have hdiv_meas : Measurable (fun ω : Fin m → ℝ × ℝ ↦ multiAreaTest ε ω i / (1 - ε)) :=
    ((measurable_thinningTest ε).comp (measurable_pi_apply i)).div_const (1 - ε)
  have hsub : (fun ω : Fin m → ℝ × ℝ ↦ multiAreaTest ε ω i / (1 - ε) - θ i) =
      (fun x : ℝ ↦ (-θ i) + x) ∘ (fun ω ↦ multiAreaTest ε ω i / (1 - ε)) := by
    ext ω
    simp [Function.comp_apply, sub_eq_neg_add]
  refine ⟨(hdiv_meas.sub_const _).aemeasurable, ?_⟩
  rw [hsub, ← Measure.map_map (measurable_const_add (-θ i)) hdiv_meas, hdiv.map_eq,
    gaussianReal_map_const_add, add_neg_cancel]

private lemma integrable_test_sub_scaled_train_sq {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) (i : Fin m) :
    Integrable (fun ω ↦ (multiAreaTest ε ω i - (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i) ^ 2)
      (multiAreaThinningMeasure θ d ε) := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε_ne : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
  have hη : MemLp (fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i) 2 P :=
    (hasLaw_rescaledTest_sub_coord θ hd hε0 hε1 i).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (d i / (1 - ε)).toNNReal) 2 ENNReal.ofNat_ne_top)
  have hδ : MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i - θ i) 2 P :=
    (htheta_mem i).sub (memLp_const (θ i))
  have hlin : MemLp (fun ω ↦ (1 - ε) *
      ((multiAreaTest ε ω i / (1 - ε) - θ i) -
        (thetaHat1 (multiAreaTrain ε ω) i - θ i))) 2 P :=
    (hη.sub hδ).const_mul (1 - ε)
  have heq : (fun ω ↦ (multiAreaTest ε ω i - (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i) ^ 2) =
      fun ω ↦ ((1 - ε) * ((multiAreaTest ε ω i / (1 - ε) - θ i) -
        (thetaHat1 (multiAreaTrain ε ω) i - θ i))) ^ 2 := by
    ext ω
    field_simp
    ring
  rw [heq]
  exact hlin.integrable_sq

/-- Integrability of the plug-in predictive log-likelihood `thinnedPredictiveLogLik` under
`multiAreaThinningMeasure θ d ε` when `∀ i, 0 < d i`, `0 < ε`, `ε < 1`, and the training
estimator coordinates belong to `L^2`. -/
theorem integrable_thinnedPredictiveLogLik {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    Integrable (thinnedPredictiveLogLik d ε thetaHat1) (multiAreaThinningMeasure θ d ε) := by
  have heq : thinnedPredictiveLogLik d ε thetaHat1 = fun ω ↦
      ∑ i : Fin m, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 - ε) * d i) -
        (multiAreaTest ε ω i - (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i) ^ 2 /
          (2 * (1 - ε) * d i)) := by
    ext ω
    exact thinnedPredictiveLogLik_eq_sum hd hε1 thetaHat1 ω
  rw [heq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (integrable_const _).sub
    ((integrable_test_sub_scaled_train_sq θ (fun j ↦ (hd j).le) hε0 hε1 htheta_mem i).div_const _)

private lemma condExp_train_test_comp {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {g : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_int : Integrable (fun ω ↦ g (multiAreaTrain ε ω) (multiAreaTest ε ω))
      (multiAreaThinningMeasure θ d ε)) :
    (multiAreaThinningMeasure θ d ε)[fun ω ↦ g (multiAreaTrain ε ω) (multiAreaTest ε ω) |
        MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[multiAreaThinningMeasure θ d ε]
      fun ω ↦ ∫ y2, g (multiAreaTrain ε ω) y2
        ∂((multiAreaThinningMeasure θ d ε).map (multiAreaTest ε)) := by
  let P := multiAreaThinningMeasure θ d ε
  have htr_meas := measurable_multiAreaTrain_fin (m := m) ε
  have hte_meas := measurable_multiAreaTest_fin (m := m) ε
  have hind_vec : IndepFun (multiAreaTrain ε) (multiAreaTest ε) P :=
    indepFun_multiAreaTrain_multiAreaTest θ hd hε0 hε1
  have hpair_law : HasLaw (fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω))
      ((P.map (multiAreaTrain ε)).prod (P.map (multiAreaTest ε))) P :=
    ⟨(htr_meas.prodMk hte_meas).aemeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map htr_meas.aemeasurable hte_meas.aemeasurable).mp
        hind_vec⟩
  have hg_prod : Integrable (Function.uncurry g)
      ((P.map (multiAreaTrain ε)).prod (P.map (multiAreaTest ε))) := by
    rw [← hpair_law.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hpair_law.aemeasurable).mpr hg_int
  exact condExp_comp_of_indepFun htr_meas hte_meas hind_vec hg_prod

/-- Conditional expectation of the squared test-set prediction residual given `y^(1)`:
`E_{y^(2)}[(y_i^(2) - (1 - ε) * thetaHat1_i(y^(1)))^2 | y^(1)] =
(1 - ε)^2 * ((thetaHat1_i(y^(1)) - θ_i)^2 + d_i / (1 - ε))` almost surely. -/
theorem condExp_test_sub_scaled_train_sq {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) (i : Fin m) :
    (multiAreaThinningMeasure θ d ε)[fun ω ↦
        (multiAreaTest ε ω i - (1 - ε) * thetaHat1 (multiAreaTrain ε ω) i) ^ 2 |
        MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[multiAreaThinningMeasure θ d ε]
      fun ω ↦ (1 - ε) ^ 2 *
        ((thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 + d i / (1 - ε)) := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let g : (Fin m → ℝ) → (Fin m → ℝ) → ℝ :=
    fun y1 y2 ↦ (y2 i - (1 - ε) * thetaHat1 y1 i) ^ 2
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      (p.2 i - (1 - ε) * thetaHat1 p.1 i) ^ 2
    have h1 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have h2 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (1 - ε) * thetaHat1 p.1 i :=
      ((measurable_pi_apply i).comp (htheta_meas.comp measurable_fst)).const_mul (1 - ε)
    exact (h1.sub h2).pow_const 2
  have hcoord_sub : HasLaw (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i)
      (gaussianReal 0 (d i / (1 - ε)).toNNReal) (P.map (multiAreaTest ε)) := by
    have hl := hasLaw_rescaledTest_sub_coord θ hd hε0 hε1 i
    have hm2 : Measurable (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) := by fun_prop
    exact ⟨hm2.aemeasurable, by
      rw [Measure.map_map hm2 (measurable_multiAreaTest_fin ε)]; exact hl.map_eq⟩
  filter_upwards [condExp_train_test_comp θ hd hε0.le hε1.le hg_meas
    (integrable_test_sub_scaled_train_sq θ hd hε0 hε1 htheta_mem i)] with ω hω
  refine hω.trans ?_
  have heq : (fun y2 : Fin m → ℝ ↦ g (multiAreaTrain ε ω) y2) = fun y2 ↦
      (1 - ε) ^ 2 * ((thetaHat1 (multiAreaTrain ε ω) i - θ i) -
        (y2 i / (1 - ε) - θ i)) ^ 2 := by
    ext y2
    dsimp [g]
    have h1ε_ne : 1 - ε ≠ 0 := h1ε.ne'
    field_simp
    ring
  rw [heq, integral_const_mul]
  congr 1
  have hcomp := hcoord_sub.integral_comp
    (f := fun x : ℝ ↦ ((thetaHat1 (multiAreaTrain ε ω) i - θ i) - x) ^ 2) (by fun_prop)
  change ∫ y2 : Fin m → ℝ,
      ((thetaHat1 (multiAreaTrain ε ω) i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2
        ∂(P.map (multiAreaTest ε)) =
    ∫ x : ℝ, ((thetaHat1 (multiAreaTrain ε ω) i - θ i) - x) ^ 2
      ∂(gaussianReal 0 (d i / (1 - ε)).toNNReal) at hcomp
  rw [hcomp, integral_const_sub_sq_gaussianReal _ (div_nonneg (hd i) h1ε.le)]

/-- Conditional expectation of the plug-in predictive log-likelihood `thinnedPredictiveLogLik`
given the training split `y^(1)` equals the thinned-data ELPD `thinnedDataELPD` evaluated at
`plugInTestPredDensity` almost surely. -/
theorem condExp_thinnedPredictiveLogLik_eq_thinnedDataELPD {m : ℕ} (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    (multiAreaThinningMeasure θ d ε)[thinnedPredictiveLogLik d ε thetaHat1 |
        MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[multiAreaThinningMeasure θ d ε]
      fun ω ↦ thinnedDataELPD θ d ε (plugInTestPredDensity d ε thetaHat1)
        (multiAreaTrain ε ω) := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let g : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun y1 y2 ↦
    ∑ i : Fin m, Real.log (plugInTestPredDensity d ε thetaHat1 y1 i (y2 i))
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∑ i : Fin m,
      Real.log (gaussianPDFReal ((1 - ε) * thetaHat1 p.1 i) ((1 - ε) * d i).toNNReal (p.2 i))
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hμ : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (1 - ε) * thetaHat1 p.1 i :=
      ((measurable_pi_apply i).comp (htheta_meas.comp measurable_fst)).const_mul (1 - ε)
    have hx : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact Real.measurable_log.comp
      (measurable_uncurry_gaussianPDFReal.comp (hμ.prodMk (measurable_const.prodMk hx)))
  have hcoord_law : ∀ i : Fin m,
      HasLaw (fun y2 : Fin m → ℝ ↦ y2 i)
        (gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal) (P.map (multiAreaTest ε)) := by
    intro i
    have hl := hasLaw_multiAreaTest_coord θ (fun j ↦ (hd j).le) hε0.le hε1.le i
    exact ⟨(measurable_pi_apply i).aemeasurable, by
      rw [Measure.map_map (measurable_pi_apply i) (measurable_multiAreaTest_fin ε)]
      exact hl.map_eq⟩
  have hlik_eq : thinnedPredictiveLogLik d ε thetaHat1 =
      fun ω ↦ g (multiAreaTrain ε ω) (multiAreaTest ε ω) := rfl
  rw [hlik_eq]
  filter_upwards [condExp_train_test_comp θ (fun i ↦ (hd i).le) hε0.le hε1.le hg_meas
    (integrable_thinnedPredictiveLogLik θ hd hε0 hε1 htheta_mem)] with ω hω
  refine hω.trans ?_
  dsimp [g]
  have hint_i : ∀ i : Fin m, Integrable (fun y2 : Fin m → ℝ ↦
      Real.log (plugInTestPredDensity d ε thetaHat1 (multiAreaTrain ε ω) i (y2 i)))
      (P.map (multiAreaTest ε)) := by
    intro i
    have hs : 0 < (1 - ε) * d i := mul_pos h1ε (hd i)
    have hlog_int : Integrable (fun x : ℝ ↦
        Real.log (plugInTestPredDensity d ε thetaHat1 (multiAreaTrain ε ω) i x))
        (gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal) := by
      simp_rw [plugInTestPredDensity_apply, log_gaussianPDFReal _ hs]
      exact (integrable_const _).sub ((integrable_sub_sq_gaussianReal _ _ _).div_const _)
    exact (hcoord_law i).integrable_fun_comp hlog_int
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i, thinnedDataELPD_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf_meas : Measurable fun x : ℝ ↦
      Real.log (plugInTestPredDensity d ε thetaHat1 (multiAreaTrain ε ω) i x) :=
    Real.measurable_log.comp (measurable_gaussianPDFReal _ _)
  exact (hcoord_law i).integral_comp hf_meas.aestronglyMeasurable

/-- Conditional weighted-MSE equivalence of likelihood-based validation under data thinning:
`E_{y^(2)}[ℓ_ε | y^(1)] = C - (1 / 2) * ∑_i ((1 - ε) / d_i) * (thetaHat1_i(y^(1)) - θ_i)^2`
almost surely. -/
theorem condExp_thinnedPredictiveLogLik {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    (multiAreaThinningMeasure θ d ε)[thinnedPredictiveLogLik d ε thetaHat1 |
        MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[multiAreaThinningMeasure θ d ε]
      fun ω ↦ likelihoodConst d ε -
        (1 / 2 : ℝ) * precisionWeightedSquaredError θ d ε thetaHat1 (multiAreaTrain ε ω) := by
  filter_upwards [condExp_thinnedPredictiveLogLik_eq_thinnedDataELPD θ hd hε0 hε1 htheta_meas
    htheta_mem] with ω hω
  exact hω.trans (thinnedDataELPD_plugIn θ hd hε1 thetaHat1 (multiAreaTrain ε ω))

/-- Unconditional expectation of the plug-in predictive log-likelihood `ℓ_ε`:
`E[ℓ_ε] = C - (1 / 2) * ∑_i ((1 - ε) / d_i) * E[(thetaHat1_i(y^(1)) - θ_i)^2]`. -/
theorem integral_thinnedPredictiveLogLik {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedPredictiveLogLik d ε thetaHat1 ω ∂(multiAreaThinningMeasure θ d ε) =
      likelihoodConst d ε - (1 / 2 : ℝ) * ∑ i : Fin m, ((1 - ε) / d i) *
        ∫ ω, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 ∂(multiAreaThinningMeasure θ d ε) := by
  let P := multiAreaThinningMeasure θ d ε
  rw [← integral_condExp (measurable_multiAreaTrain_fin (m := m) ε).comap_le,
    integral_congr_ae (condExp_thinnedPredictiveLogLik θ hd hε0 hε1 htheta_meas htheta_mem)]
  have hint_sq : ∀ i : Fin m,
      Integrable (fun ω ↦ (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2) P :=
    fun i ↦ ((htheta_mem i).sub (memLp_const (θ i))).integrable_sq
  have hint_pw : Integrable (fun ω ↦
      precisionWeightedSquaredError θ d ε thetaHat1 (multiAreaTrain ε ω)) P := by
    simp only [precisionWeightedSquaredError_apply]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hint_sq i).const_mul _
  rw [integral_sub (integrable_const _) (hint_pw.const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
  simp only [precisionWeightedSquaredError_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_sq i).const_mul _]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Ranking two candidate training estimators by expected plug-in predictive log-likelihood is
equivalent to ranking them in reverse order by precision-weighted oracle MSE. -/
theorem integral_thinnedPredictiveLogLik_le_iff {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHatA thetaHatB : (Fin m → ℝ) → Fin m → ℝ}
    (hA_meas : Measurable thetaHatA)
    (hA_mem : ∀ i, MemLp (fun ω ↦ thetaHatA (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε))
    (hB_meas : Measurable thetaHatB)
    (hB_mem : ∀ i, MemLp (fun ω ↦ thetaHatB (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedPredictiveLogLik d ε thetaHatA ω ∂(multiAreaThinningMeasure θ d ε) ≤
        ∫ ω, thinnedPredictiveLogLik d ε thetaHatB ω ∂(multiAreaThinningMeasure θ d ε) ↔
      ∑ i : Fin m, ((1 - ε) / d i) *
          ∫ ω, (thetaHatB (multiAreaTrain ε ω) i - θ i) ^ 2
            ∂(multiAreaThinningMeasure θ d ε) ≤
        ∑ i : Fin m, ((1 - ε) / d i) *
          ∫ ω, (thetaHatA (multiAreaTrain ε ω) i - θ i) ^ 2
            ∂(multiAreaThinningMeasure θ d ε) := by
  rw [integral_thinnedPredictiveLogLik θ hd hε0 hε1 hA_meas hA_mem,
    integral_thinnedPredictiveLogLik θ hd hε0 hε1 hB_meas hB_mem]
  constructor <;> intro h <;> linarith

/-- Under equal sampling variances `∀ i, d i = d₀` with `0 < d₀`, the expected plug-in predictive
log-likelihood is an affine decreasing function of the unweighted thinned-data oracle MSE
`thinnedOracleMSE`. -/
theorem integral_thinnedPredictiveLogLik_eq_const_sub_thinnedOracleMSE {m : ℕ} (θ : Fin m → ℝ)
    {d : Fin m → ℝ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hd : ∀ i, d i = d₀) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedPredictiveLogLik d ε thetaHat1 ω ∂(multiAreaThinningMeasure θ d ε) =
      likelihoodConst d ε -
        ((m : ℝ) * (1 - ε) / (2 * d₀)) * thinnedOracleMSE θ d ε thetaHat1 := by
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by rw [hd i]; exact hd₀
  rw [integral_thinnedPredictiveLogLik θ hd_pos hε0 hε1 htheta_meas htheta_mem,
    thinnedOracleMSE_def]
  simp_rw [hd]
  rw [← Finset.mul_sum]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
    field_simp

/-- Under equal positive sampling variances `∀ i, d i = d₀` across `0 < m` areas, weak preference
under expected plug-in predictive log-likelihood is equivalent to weak preference under
unweighted `thinnedOracleMSE`. -/
theorem integral_thinnedPredictiveLogLik_le_iff_thinnedOracleMSE {m : ℕ} (hm : 0 < m)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hd : ∀ i, d i = d₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHatA thetaHatB : (Fin m → ℝ) → Fin m → ℝ}
    (hA_meas : Measurable thetaHatA)
    (hA_mem : ∀ i, MemLp (fun ω ↦ thetaHatA (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε))
    (hB_meas : Measurable thetaHatB)
    (hB_mem : ∀ i, MemLp (fun ω ↦ thetaHatB (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedPredictiveLogLik d ε thetaHatA ω ∂(multiAreaThinningMeasure θ d ε) ≤
        ∫ ω, thinnedPredictiveLogLik d ε thetaHatB ω ∂(multiAreaThinningMeasure θ d ε) ↔
      thinnedOracleMSE θ d ε thetaHatB ≤ thinnedOracleMSE θ d ε thetaHatA := by
  rw [integral_thinnedPredictiveLogLik_eq_const_sub_thinnedOracleMSE θ hd₀ hd hε0 hε1 hA_meas
      hA_mem,
    integral_thinnedPredictiveLogLik_eq_const_sub_thinnedOracleMSE θ hd₀ hd hε0 hε1 hB_meas
      hB_mem]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hc : 0 < (m : ℝ) * (1 - ε) / (2 * d₀) := by positivity
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by linarith) hc
  · have hmul : ((m : ℝ) * (1 - ε) / (2 * d₀)) * thinnedOracleMSE θ d ε thetaHatB ≤
        ((m : ℝ) * (1 - ε) / (2 * d₀)) * thinnedOracleMSE θ d ε thetaHatA :=
      mul_le_mul_of_nonneg_left h hc.le
    linarith

/-- Under equal positive sampling variances `∀ i, d i = d₀` across `0 < m` areas, strict
improvement in expected plug-in predictive log-likelihood is equivalent to strict reduction in
unweighted `thinnedOracleMSE`. -/
theorem integral_thinnedPredictiveLogLik_lt_iff_thinnedOracleMSE {m : ℕ} (hm : 0 < m)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hd : ∀ i, d i = d₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHatA thetaHatB : (Fin m → ℝ) → Fin m → ℝ}
    (hA_meas : Measurable thetaHatA)
    (hA_mem : ∀ i, MemLp (fun ω ↦ thetaHatA (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε))
    (hB_meas : Measurable thetaHatB)
    (hB_mem : ∀ i, MemLp (fun ω ↦ thetaHatB (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedPredictiveLogLik d ε thetaHatA ω ∂(multiAreaThinningMeasure θ d ε) <
        ∫ ω, thinnedPredictiveLogLik d ε thetaHatB ω ∂(multiAreaThinningMeasure θ d ε) ↔
      thinnedOracleMSE θ d ε thetaHatB < thinnedOracleMSE θ d ε thetaHatA := by
  rw [integral_thinnedPredictiveLogLik_eq_const_sub_thinnedOracleMSE θ hd₀ hd hε0 hε1 hA_meas
      hA_mem,
    integral_thinnedPredictiveLogLik_eq_const_sub_thinnedOracleMSE θ hd₀ hd hε0 hε1 hB_meas
      hB_mem]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hc : 0 < (m : ℝ) * (1 - ε) / (2 * d₀) := by positivity
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_left (by linarith) hc.le
  · have hmul : ((m : ℝ) * (1 - ε) / (2 * d₀)) * thinnedOracleMSE θ d ε thetaHatB <
        ((m : ℝ) * (1 - ε) / (2 * d₀)) * thinnedOracleMSE θ d ε thetaHatA :=
      mul_lt_mul_of_pos_left h hc
    linarith

end WeightedMseEquivalence

end Papers.arxiv_2604_04141
