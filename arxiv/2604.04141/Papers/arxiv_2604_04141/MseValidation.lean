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

public import PaperLib.Statistics.Resampling.DataThinning.Basic

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# MSE-Based Validation with Gaussian Data Thinning

Formalization of Sections 2.2, 3.1--3.2, and 3.4 (squared-Gaussian moments and variance of the
thinned MSE estimator) of Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data Thinning for
Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.misspecifiedThinningCov`: covariance between training and test
  splits under variance misspecification (`ε * (1 - ε) * (d - dTilde)`).
- `Papers.arxiv_2604_04141.multiAreaSamplingMeasure`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaFull`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaTrain_div_coord`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaTest_div_coord`,
  `Papers.arxiv_2604_04141.iIndepFun_multiAreaTrain_div`,
  `Papers.arxiv_2604_04141.iIndepFun_multiAreaTest_div`: finite-population area-level
  sampling distribution and marginal Gaussian laws and cross-area mutual independence of rescaled
  training and test direct estimators.
- `Papers.arxiv_2604_04141.fullOracleMSE`,
  `Papers.arxiv_2604_04141.thinnedOracleMSE`,
  `Papers.arxiv_2604_04141.thinnedMSEEstimator`,
  `Papers.arxiv_2604_04141.thinnedOracleMSE_one_eq_fullOracleMSE`: full-data oracle MSE,
  thinned-data oracle MSE, and single-split thinned MSE estimator.
- `Papers.arxiv_2604_04141.integral_thinnedMSEEstimator_eq_thinnedOracleMSE`: unbiasedness of
  `thinnedMSEEstimator` for `thinnedOracleMSE`.
- `Papers.arxiv_2604_04141.mseEstimator_sq_error_decomp`: squared-error bias--variance /
  thinning-gap decomposition around `fullOracleMSE`.
- `Papers.arxiv_2604_04141.sq_gaussianReal_mean`,
  `Papers.arxiv_2604_04141.sq_gaussianReal_variance`: first and second moments of the square
  of a centered Gaussian random variable.
- `Papers.arxiv_2604_04141.variance_thinnedMSEEstimator_lotv`,
  `Papers.arxiv_2604_04141.variance_thinnedMSEEstimator_closedForm`: law-of-total-variance
  decomposition and closed-form variance of `thinnedMSEEstimator`.

## Source correspondence

From `main_v2.tex`:

- Section 2.2 (`\label{sec:dt_background}`, Eq. on line 260):
  `misspecifiedThinningCov`, `hasLaw_multiAreaTrain_div_coord`, `hasLaw_multiAreaTest_div_coord`,
  `iIndepFun_multiAreaTrain_div`, `iIndepFun_multiAreaTest_div`.
- Section 3.1--3.2 (`\label{assump:framework}`, `\eqref{eq:tradeoff}`):
  `fullOracleMSE`, `thinnedOracleMSE`, `thinnedMSEEstimator`,
  `thinnedOracleMSE_one_eq_fullOracleMSE`,
  `integral_thinnedMSEEstimator_eq_thinnedOracleMSE`, `mseEstimator_sq_error_decomp`.
- Section 3.4 & Appendix `\label{app:var_deriv}` (`\label{lem:sqnorm}`,
  `\eqref{eq:var_lotv}`, `\eqref{eq:var_closedform}`): `sq_gaussianReal_mean`,
  `sq_gaussianReal_variance`, `variance_thinnedMSEEstimator_lotv`,
  `variance_thinnedMSEEstimator_closedForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_04141

/-! ### Section 2.2: Algorithm 1 and Variance Misspecification -/

section DataThinningPrelims

/-- Covariance between training and test splits under variance misspecification `dTilde` instead
of the true sampling variance `d`: `Cov[Y^{(1)}, Y^{(2)}] = ε * (1 - ε) * (d - dTilde)`. -/
theorem misspecifiedThinningCov (θ : ℝ) {d dTilde ε : ℝ}
    (hd : 0 ≤ d) (hdT : 0 ≤ dTilde) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    cov[thinningTrain ε, thinningTest ε; thinningBaseMeasure θ d dTilde ε] =
      ε * (1 - ε) * (d - dTilde) :=
  covariance_thinningTrain_thinningTest θ hd hdT hε0 hε1

/-- Independent Gaussian sampling distribution `y_i ∼ N(θ_i, d_i)` across `m` small areas. -/
def multiAreaSamplingMeasure {m : ℕ} (θ d : Fin m → ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (θ i) (d i).toNNReal

lemma multiAreaSamplingMeasure_def {m : ℕ} (θ d : Fin m → ℝ) :
    multiAreaSamplingMeasure θ d = Measure.pi fun i ↦ gaussianReal (θ i) (d i).toNNReal := by rfl

instance isProbabilityMeasure_multiAreaSamplingMeasure {m : ℕ} (θ d : Fin m → ℝ) :
    IsProbabilityMeasure (multiAreaSamplingMeasure θ d) := by
  rw [multiAreaSamplingMeasure]
  infer_instance

/-- Under `multiAreaThinningMeasure θ d ε`, the full observation vector `multiAreaFull` has the
exact independent Gaussian law `multiAreaSamplingMeasure θ d` for every `ε : ℝ`. -/
theorem hasLaw_multiAreaFull {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) :
    HasLaw (multiAreaFull (ι := Fin m)) (multiAreaSamplingMeasure θ d)
      (multiAreaThinningMeasure θ d ε) where
  aemeasurable := by
    refine Measurable.aemeasurable ?_
    rw [measurable_pi_iff]
    exact fun i ↦ measurable_thinningFull.comp (measurable_pi_apply i)
  map_eq := by
    change (Measure.pi fun i : Fin m ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
      (fun (ω : Fin m → ℝ × ℝ) (i : Fin m) ↦ thinningFull (ω i)) = _
    rw [Measure.pi_map_pi fun _ ↦ measurable_thinningFull.aemeasurable]
    simp_rw [fun i ↦ (hasLaw_thinningFull (θ i) (d i) (d i) ε).map_eq]
    rfl

/-- Rescaled training direct estimate `Y_i^{(1)} / ε ∼ N(θ_i, d_i / ε)` for area `i`. -/
theorem hasLaw_multiAreaTrain_div_coord {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaTrain ε ω i / ε) (gaussianReal (θ i) (d i / ε).toNNReal)
      (multiAreaThinningMeasure θ d ε) :=
  (hasLaw_thinningTrain_div (θ i) (hd i) hε0 hε1).comp
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Rescaled test direct estimate `Y_i^{(2)} / (1 - ε) ∼ N(θ_i, d_i / (1 - ε))` for area `i`. -/
theorem hasLaw_multiAreaTest_div_coord {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaTest ε ω i / (1 - ε))
      (gaussianReal (θ i) (d i / (1 - ε)).toNNReal) (multiAreaThinningMeasure θ d ε) :=
  (hasLaw_thinningTest_div (θ i) (hd i) hε0 hε1).comp
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Mutual independence across areas of the rescaled training direct estimates `Y_i^{(1)} / ε`. -/
theorem iIndepFun_multiAreaTrain_div {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) :
    iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ × ℝ) ↦ multiAreaTrain ε ω i / ε)
      (multiAreaThinningMeasure θ d ε) := by
  rw [multiAreaThinningMeasure_def]
  exact (iIndepFun_pi fun i ↦ ((measurable_thinningTrain ε).div_const ε).aemeasurable)

/-- Mutual independence across areas of the rescaled test direct estimates `Y_i^{(2)} / (1 - ε)`. -/
theorem iIndepFun_multiAreaTest_div {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) :
    iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ × ℝ) ↦ multiAreaTest ε ω i / (1 - ε))
      (multiAreaThinningMeasure θ d ε) := by
  rw [multiAreaThinningMeasure_def]
  exact (iIndepFun_pi fun i ↦ ((measurable_thinningTest ε).div_const (1 - ε)).aemeasurable)

end DataThinningPrelims

/-! ### Section 3.1--3.2: Oracle MSEs, Unbiased Estimation, and Trade-off Decomposition -/

section MseDefinitionsAndUnbiasedness

/-- Full-data oracle MSE averaged across `m` areas:
`MSE_full = m⁻¹ ∑_i E_y[(thetaHat_i(y) - θ_i)^2]`. -/
def fullOracleMSE {m : ℕ} (θ d : Fin m → ℝ) (thetaHat : (Fin m → ℝ) → Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ y, (thetaHat y i - θ i) ^ 2 ∂(multiAreaSamplingMeasure θ d)

lemma fullOracleMSE_def {m : ℕ} (θ d : Fin m → ℝ) (thetaHat : (Fin m → ℝ) → Fin m → ℝ) :
    fullOracleMSE θ d thetaHat =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ y, (thetaHat y i - θ i) ^ 2 ∂(multiAreaSamplingMeasure θ d) := by
  rfl

/-- Expresses `fullOracleMSE` as an expectation over `multiAreaFull` under any thinning split
parameter `ε`. -/
theorem fullOracleMSE_eq_integral_multiAreaFull {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    {thetaHat : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat) :
    fullOracleMSE θ d thetaHat =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, (thetaHat (multiAreaFull ω) i - θ i) ^ 2 ∂(multiAreaThinningMeasure θ d ε) := by
  rw [fullOracleMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : Measurable (fun y : Fin m → ℝ ↦ (thetaHat y i - θ i) ^ 2) :=
    ((measurable_pi_apply i).comp htheta |>.sub measurable_const).pow_const 2
  exact ((hasLaw_multiAreaFull θ d ε).integral_comp hcomp.aestronglyMeasurable).symm

/-- Thinned-data oracle MSE averaged across `m` areas:
`MSE_ε = m⁻¹ ∑_i E_{y^(1)}[(thetaHat1_i(y^(1)) - θ_i)^2]`. -/
def thinnedOracleMSE {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 ∂(multiAreaThinningMeasure θ d ε)

lemma thinnedOracleMSE_def {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    thinnedOracleMSE θ d ε thetaHat1 =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 ∂(multiAreaThinningMeasure θ d ε) := by
  rfl

/-- At `ε = 1`, the thinned-data oracle MSE coincides identically with the full-data oracle MSE. -/
theorem thinnedOracleMSE_one_eq_fullOracleMSE {m : ℕ} (θ d : Fin m → ℝ)
    {thetaHat : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat) :
    thinnedOracleMSE θ d 1 thetaHat = fullOracleMSE θ d thetaHat := by
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) 1) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain 1).comp (measurable_pi_apply i)
  have htr_law : HasLaw (multiAreaTrain (ι := Fin m) 1) (multiAreaSamplingMeasure θ d)
      (multiAreaThinningMeasure θ d 1) := by
    refine ⟨htr_meas.aemeasurable, ?_⟩
    change (Measure.pi fun i : Fin m ↦ thinningBaseMeasure (θ i) (d i) (d i) 1).map
      (fun (ω : Fin m → ℝ × ℝ) (i : Fin m) ↦ thinningTrain 1 (ω i)) = _
    rw [Measure.pi_map_pi fun _ ↦ (measurable_thinningTrain 1).aemeasurable]
    have hcoord : ∀ i : Fin m,
        (thinningBaseMeasure (θ i) (d i) (d i) 1).map (thinningTrain 1) =
          gaussianReal (θ i) (d i).toNNReal := by
      intro i
      have hv : ((1 : ℝ) * (1 - 1) * d i).toNNReal = 0 := by simp
      have hfst : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal (θ i) (d i).toNNReal)
          (thinningBaseMeasure (θ i) (d i) (d i) 1) :=
        ⟨measurable_fst.aemeasurable, by
          change ((gaussianReal (θ i) (d i).toNNReal).prod
            (gaussianReal 0 ((1 : ℝ) * (1 - 1) * d i).toNNReal)).map Prod.fst = _
          rw [Measure.map_fst_prod]
          simp⟩
      have hsnd : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 0)
          (thinningBaseMeasure (θ i) (d i) (d i) 1) :=
        ⟨measurable_snd.aemeasurable, by
          change ((gaussianReal (θ i) (d i).toNNReal).prod
            (gaussianReal 0 ((1 : ℝ) * (1 - 1) * d i).toNNReal)).map Prod.snd = _
          rw [Measure.map_snd_prod, hv]
          simp⟩
      have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2)
          (thinningBaseMeasure (θ i) (d i) (d i) 1) :=
        indepFun_prod₀ aemeasurable_id aemeasurable_id
      have hadd := hind.hasLaw_add hfst hsnd
      rw [gaussianReal_conv_gaussianReal, add_zero, add_zero] at hadd
      have hfun : thinningTrain 1 = (fun p : ℝ × ℝ ↦ p.1) + (fun p : ℝ × ℝ ↦ p.2) := by
        ext p
        simp [thinningTrain_apply]
      rw [hfun]
      exact hadd.map_eq
    simp_rw [hcoord]
    rfl
  rw [thinnedOracleMSE_def, fullOracleMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : Measurable (fun y : Fin m → ℝ ↦ (thetaHat y i - θ i) ^ 2) :=
    ((measurable_pi_apply i).comp htheta |>.sub measurable_const).pow_const 2
  exact htr_law.integral_comp hcomp.aestronglyMeasurable

/-- Single-split data-thinning estimator of `MSE_ε`:
`MSEHat_ε = m⁻¹ ∑_i [ (thetaHat1_i(y^(1)) - y_i^(2) / (1 - ε))^2 - d_i / (1 - ε) ]`. -/
def thinnedMSEEstimator {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ((thetaHat1 (multiAreaTrain ε ω) i - multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε))

lemma thinnedMSEEstimator_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    thinnedMSEEstimator d ε thetaHat1 = fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (multiAreaTrain ε ω) i - multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) := by
  rfl

@[simp, grind =]
lemma thinnedMSEEstimator_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × ℝ) :
    thinnedMSEEstimator d ε thetaHat1 ω = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (multiAreaTrain ε ω) i - multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) := by
  rfl

@[fun_prop]
lemma measurable_thinnedMSEEstimator {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) :
    Measurable (thinnedMSEEstimator d ε thetaHat1) := by
  have htr : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte : ∀ i : Fin m, Measurable (fun ω : Fin m → ℝ × ℝ ↦ multiAreaTest ε ω i) :=
    fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  change Measurable fun ω : Fin m → ℝ × ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
    ((thetaHat1 (multiAreaTrain ε ω) i - multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε))
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (m : ℝ)⁻¹
  exact ((((measurable_pi_apply i).comp (htheta.comp htr)).sub
    ((hte i).div_const (1 - ε))).pow_const 2).sub_const (d i / (1 - ε))

/-- Centered rescaled test error `Y_i^{(2)} / (1 - ε) - θ_i` has Gaussian law
`N(0, d_i / (1 - ε))`. -/
theorem hasLaw_rescaledTest_sub {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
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

private lemma integrable_areaTerm {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) (i : Fin m) :
    Integrable (fun ω ↦
      (thetaHat1 (multiAreaTrain ε ω) i - multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε))
      (multiAreaThinningMeasure θ d ε) := by
  let P := multiAreaThinningMeasure θ d ε
  have hδ : MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i - θ i) 2 P :=
    (htheta_mem i).sub (memLp_const (θ i))
  have hη : MemLp (fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i) 2 P :=
    (hasLaw_rescaledTest_sub θ hd hε0 hε1 i).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (d i / (1 - ε)).toNNReal) 2 ENNReal.ofNat_ne_top)
  have hdiff : MemLp (fun ω ↦ (thetaHat1 (multiAreaTrain ε ω) i - θ i) -
      (multiAreaTest ε ω i / (1 - ε) - θ i)) 2 P := hδ.sub hη
  have heq : (fun ω ↦ (thetaHat1 (multiAreaTrain ε ω) i -
      multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) =
      fun ω ↦ ((thetaHat1 (multiAreaTrain ε ω) i - θ i) -
        (multiAreaTest ε ω i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
    ext ω
    ring
  rw [heq]
  exact hdiff.integrable_sq.sub (integrable_const _)

/-- Integrability of `thinnedMSEEstimator` when the training estimator coordinates belong to
`L^2`. -/
theorem integrable_thinnedMSEEstimator {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    Integrable (thinnedMSEEstimator d ε thetaHat1) (multiAreaThinningMeasure θ d ε) := by
  rw [thinnedMSEEstimator_def]
  exact Integrable.const_mul
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_areaTerm θ hd hε0 hε1 htheta_mem i)
    (m : ℝ)⁻¹

/-- **Theorem:** Under independent Gaussian sampling and data
thinning with parameter `ε ∈ (0, 1)`, the single-split estimator `thinnedMSEEstimator` is
unbiased for the thinned-data oracle MSE `thinnedOracleMSE`. -/
theorem integral_thinnedMSEEstimator_eq_thinnedOracleMSE {m : ℕ} (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, thinnedMSEEstimator d ε thetaHat1 ω ∂(multiAreaThinningMeasure θ d ε) =
      thinnedOracleMSE θ d ε thetaHat1 := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hind_vec : IndepFun (multiAreaTrain ε) (multiAreaTest ε) P :=
    indepFun_multiAreaTrain_multiAreaTest θ hd hε0.le hε1.le
  simp only [thinnedMSEEstimator_apply, thinnedOracleMSE_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    fun i _ ↦ integrable_areaTerm θ hd hε0 hε1 htheta_mem i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let δ : (Fin m → ℝ × ℝ) → ℝ := fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i - θ i
  let η : (Fin m → ℝ × ℝ) → ℝ := fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i
  have hδ_meas : Measurable δ :=
    ((measurable_pi_apply i).comp (htheta_meas.comp htr_meas)).sub measurable_const
  have hη_meas : Measurable η :=
    (((measurable_thinningTest ε).comp (measurable_pi_apply i)).div_const _).sub measurable_const
  have hind_i : IndepFun δ η P := by
    have hf1 : Measurable (fun y1 : Fin m → ℝ ↦ thetaHat1 y1 i - θ i) :=
      ((measurable_pi_apply i).comp htheta_meas).sub measurable_const
    have hf2 : Measurable (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) :=
      ((measurable_pi_apply i).div_const _).sub measurable_const
    exact hind_vec.comp hf1 hf2
  have hδ_mem : MemLp δ 2 P := (htheta_mem i).sub (memLp_const (θ i))
  have hη_law : HasLaw η (gaussianReal 0 (d i / (1 - ε)).toNNReal) P :=
    hasLaw_rescaledTest_sub θ hd hε0 hε1 i
  have hη_mem : MemLp η 2 P :=
    hη_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := (d i / (1 - ε)).toNNReal)
      2 ENNReal.ofNat_ne_top)
  have hexp : ∀ ω, (thetaHat1 (multiAreaTrain ε ω) i -
      multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε) =
      (δ ω ^ 2 + η ω ^ 2 - 2 * (δ ω * η ω)) - d i / (1 - ε) := by
    intro ω
    dsimp [δ, η]
    ring
  have hint_prod : Integrable (fun ω ↦ 2 * (δ ω * η ω)) (multiAreaThinningMeasure θ d ε) :=
    (memLp_one_iff_integrable.mp (hδ_mem.mul hη_mem)).const_mul 2
  have hint_add : Integrable (fun ω ↦ δ ω ^ 2 + η ω ^ 2) (multiAreaThinningMeasure θ d ε) :=
    hδ_mem.integrable_sq.add hη_mem.integrable_sq
  have hint_sub : Integrable (fun ω ↦ δ ω ^ 2 + η ω ^ 2 - 2 * (δ ω * η ω))
      (multiAreaThinningMeasure θ d ε) :=
    hint_add.sub hint_prod
  simp_rw [hexp]
  rw [integral_sub hint_sub (integrable_const _),
    integral_sub hint_add hint_prod, integral_add hδ_mem.integrable_sq hη_mem.integrable_sq,
    integral_const_mul,
    hind_i.integral_fun_mul_eq_mul_integral hδ_meas.aestronglyMeasurable
      hη_meas.aestronglyMeasurable]
  have hη_mean : ∫ ω, η ω ∂P = 0 := by
    rw [hη_law.integral_eq]
    simp
  have hη_sq : ∫ ω, η ω ^ 2 ∂P = d i / (1 - ε) := by
    have hcomp := hη_law.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change ∫ ω, η ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (d i / (1 - ε)).toNNReal at hcomp
    rw [hcomp]
    simpa using integral_const_sub_sq_gaussianReal 0 (div_nonneg (hd i) h1ε.le)
  rw [hη_mean, hη_sq, integral_const, smul_eq_mul, probReal_univ, one_mul]
  dsimp [δ]
  ring

private lemma memLp_two_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf4 : MemLp f 4 Q) :
    MemLp (fun ω ↦ f ω ^ 2) 2 Q := by
  refine (memLp_two_iff_integrable_sq (hf_meas.pow_const 2).aestronglyMeasurable).mpr ?_
  have h4 : Integrable (fun ω ↦ |f ω| ^ (4 : ℝ)) Q := by
    simpa [Real.norm_eq_abs] using hf4.integrable_norm_rpow (by norm_num) (by norm_num)
  exact h4.congr (Filter.Eventually.of_forall fun ω ↦ by
    have hrpow : |f ω| ^ (4 : ℝ) = (f ω ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    exact hrpow)

/-- Square-integrability (`MemLp _ 2`) of `thinnedMSEEstimator` when the training estimator
coordinates belong to `L^4`. -/
theorem memLp_two_thinnedMSEEstimator {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    MemLp (thinnedMSEEstimator d ε thetaHat1) 2 (multiAreaThinningMeasure θ d ε) := by
  let P := multiAreaThinningMeasure θ d ε
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hterm : ∀ i : Fin m, MemLp (fun ω ↦
      (thetaHat1 (multiAreaTrain ε ω) i -
        multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) 2 P := by
    intro i
    have hδ4 : MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i - θ i) 4 P :=
      (htheta_mem4 i).sub (memLp_const (θ i))
    have hη4 : MemLp (fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i) 4 P :=
      (hasLaw_rescaledTest_sub θ hd hε0 hε1 i).memLp
        (memLp_id_gaussianReal' (μ := 0) (v := (d i / (1 - ε)).toNNReal)
          4 ENNReal.ofNat_ne_top)
    have hmeas12 : Measurable (fun ω : Fin m → ℝ × ℝ ↦
        (thetaHat1 (multiAreaTrain ε ω) i - θ i) -
          (multiAreaTest ε ω i / (1 - ε) - θ i)) :=
      (((measurable_pi_apply i).comp (htheta_meas.comp htr_meas)).sub_const (θ i)).sub
        ((((measurable_thinningTest ε).comp (measurable_pi_apply i)).div_const (1 - ε)).sub_const
          (θ i))
    have hsq2 := memLp_two_sq_of_memLp_four hmeas12 (hδ4.sub hη4)
    have heq : (fun ω ↦ (thetaHat1 (multiAreaTrain ε ω) i -
        multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) =
        fun ω ↦ ((thetaHat1 (multiAreaTrain ε ω) i - θ i) -
          (multiAreaTest ε ω i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
      ext ω
      ring
    rw [heq]
    exact hsq2.sub (memLp_const _)
  have hsum : MemLp (∑ i : Fin m, fun ω ↦
      (thetaHat1 (multiAreaTrain ε ω) i -
        multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε)) 2 P :=
    memLp_finsetSum' Finset.univ fun i _ ↦ hterm i
  have hsum' : MemLp (fun ω ↦ ∑ i : Fin m,
      ((thetaHat1 (multiAreaTrain ε ω) i -
        multiAreaTest ε ω i / (1 - ε)) ^ 2 - d i / (1 - ε))) 2 P :=
    hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)
  simpa [thinnedMSEEstimator_def] using hsum'.const_mul (m : ℝ)⁻¹

/-- **Bias--Variance / Thinning-Gap Decomposition (`\eqref{eq:tradeoff}`):**
`E[(MSEHat_ε - MSE_full)^2] = (MSE_ε - MSE_full)^2 + Var[MSEHat_ε]`. -/
theorem mseEstimator_sq_error_decomp {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε))
    (thetaHat : (Fin m → ℝ) → Fin m → ℝ) :
    ∫ ω, (thinnedMSEEstimator d ε thetaHat1 ω - fullOracleMSE θ d thetaHat) ^ 2
        ∂(multiAreaThinningMeasure θ d ε) =
      (thinnedOracleMSE θ d ε thetaHat1 - fullOracleMSE θ d thetaHat) ^ 2 +
        Var[thinnedMSEEstimator d ε thetaHat1; multiAreaThinningMeasure θ d ε] := by
  have hmem2 := memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4
  have hmem1 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε) :=
    fun i ↦ (htheta_mem4 i).mono_exponent (by norm_num)
  rw [integral_sub_sq_eq_mean_sub_sq_add_variance hmem2 (fullOracleMSE θ d thetaHat),
    integral_thinnedMSEEstimator_eq_thinnedOracleMSE θ hd hε0 hε1 htheta_meas hmem1]

end MseDefinitionsAndUnbiasedness

/-! ### Section 3.4: Squared-Gaussian Moments and Estimator Variance Decomposition -/

section EstimatorVarianceDecomposition

/-- **Lemma, Part 1:** If `X ∼ N(0, σ^2)` with `σ^2 ≥ 0`, then
`E[X^2] = σ^2`. -/
theorem sq_gaussianReal_mean {σsq : ℝ} (hσ : 0 ≤ σsq) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 σsq.toNNReal) = σsq := by
  simpa using integral_const_sub_sq_gaussianReal 0 hσ

/-- **Lemma, Part 2:** If `X ∼ N(0, σ^2)` with `σ^2 ≥ 0`, then
`Var[X^2] = 2 * σ^4`. -/
theorem sq_gaussianReal_variance {σsq : ℝ} (hσ : 0 ≤ σsq) :
    Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 σsq.toNNReal] = 2 * σsq ^ 2 :=
  variance_sq_gaussianReal hσ

/-- **Proposition, Law of Total Variance (`\eqref{eq:var_lotv}`):**
`Var[MSEHat_ε] = E_{y^(1)}[Var_{y^(2)}[MSEHat_ε | y^(1)]] +
Var_{y^(1)}[E_{y^(2)}[MSEHat_ε | y^(1)]]`. -/
theorem variance_thinnedMSEEstimator_lotv {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    Var[thinnedMSEEstimator d ε thetaHat1; multiAreaThinningMeasure θ d ε] =
      (∫ ω, Var[thinnedMSEEstimator d ε thetaHat1; multiAreaThinningMeasure θ d ε |
          MeasurableSpace.comap (multiAreaTrain ε) inferInstance] ω
          ∂(multiAreaThinningMeasure θ d ε)) +
        Var[(multiAreaThinningMeasure θ d ε)[thinnedMSEEstimator d ε thetaHat1 |
          MeasurableSpace.comap (multiAreaTrain ε) inferInstance];
          multiAreaThinningMeasure θ d ε] := by
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  exact (integral_condVar_add_variance_condExp htr_meas.comap_le
    (memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4)).symm

private lemma variance_comp_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Q : Measure Ω} {μ : Measure α} {Y : Ω → α} (hY : HasLaw Y μ Q)
    {f : α → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (Y ω); Q] = Var[f; μ] := by
  have hfY : AEMeasurable (fun ω ↦ f (Y ω)) Q := hf.aemeasurable.comp_aemeasurable hY.aemeasurable
  rw [variance_eq_integral hfY, variance_eq_integral hf.aemeasurable]
  have hm : ∫ ω', f (Y ω') ∂Q = ∫ x', f x' ∂μ :=
    hY.integral_comp hf.aestronglyMeasurable
  rw [hm]
  exact hY.integral_comp ((hf.sub_const (∫ x', f x' ∂μ)).pow_const 2).aestronglyMeasurable

/-- **Proposition, Closed Form (`\eqref{eq:var_closedform}`):**
Closed-form variance of `MSEHat_ε` decomposed into test-set variability and training-set
variability. -/
theorem variance_thinnedMSEEstimator_closedForm {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    Var[thinnedMSEEstimator d ε thetaHat1; multiAreaThinningMeasure θ d ε] =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
        ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) *
          ∫ ω, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 ∂(multiAreaThinningMeasure θ d ε)) +
        Var[fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2;
          multiAreaThinningMeasure θ d ε] := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte_meas : Measurable (multiAreaTest (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  have hind_vec : IndepFun (multiAreaTrain ε) (multiAreaTest ε) P :=
    indepFun_multiAreaTrain_multiAreaTest θ hd hε0.le hε1.le
  let g : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun y1 y2 ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ((thetaHat1 y1 i - y2 i / (1 - ε)) ^ 2 - d i / (1 - ε))
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, ((thetaHat1 p.1 i - p.2 i / (1 - ε)) ^ 2 - d i / (1 - ε))
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (m : ℝ)⁻¹
    have h1 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ thetaHat1 p.1 i :=
      (measurable_pi_apply i).comp (htheta_meas.comp measurable_fst)
    have h2 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i / (1 - ε) := by
      fun_prop
    exact ((h1.sub h2).pow_const 2).sub_const (d i / (1 - ε))
  have hpair_law : HasLaw (fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω))
      ((P.map (multiAreaTrain ε)).prod (P.map (multiAreaTest ε))) P :=
    ⟨(htr_meas.prodMk hte_meas).aemeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map htr_meas.aemeasurable hte_meas.aemeasurable).mp
        hind_vec⟩
  have hmse_eq : thinnedMSEEstimator d ε thetaHat1 =
      fun ω ↦ g (multiAreaTrain ε ω) (multiAreaTest ε ω) := rfl
  have hg_mem2 : MemLp (Function.uncurry g) 2
      ((P.map (multiAreaTrain ε)).prod (P.map (multiAreaTest ε))) := by
    rw [← hpair_law.map_eq]
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hpair_law.aemeasurable).mpr
      (memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4)
  have hte_law : P.map (multiAreaTest ε) =
      Measure.pi fun i : Fin m ↦ gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal := by
    change (Measure.pi fun i : Fin m ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
      (fun (ω : Fin m → ℝ × ℝ) (i : Fin m) ↦ thinningTest ε (ω i)) = _
    rw [Measure.pi_map_pi fun _ ↦ (measurable_thinningTest ε).aemeasurable]
    simp_rw [fun i ↦ (hasLaw_thinningTest (θ i) (hd i) hε0.le hε1.le).map_eq]
  have hcoord_sub : ∀ i : Fin m,
      HasLaw (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i)
        (gaussianReal 0 (d i / (1 - ε)).toNNReal) (P.map (multiAreaTest ε)) := by
    intro i
    have hmap : (fun ω ↦ multiAreaTest ε ω i / (1 - ε) - θ i) =
        (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) ∘ multiAreaTest ε := rfl
    have hl := hasLaw_rescaledTest_sub θ hd hε0 hε1 i
    rw [hmap] at hl
    have hm2 : Measurable (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) := by fun_prop
    exact ⟨hm2.aemeasurable, by
      rw [Measure.map_map hm2 hte_meas]
      exact hl.map_eq⟩
  have hce_slice : ∀ y1 : Fin m → ℝ,
      ∫ y2, g y1 y2 ∂(P.map (multiAreaTest ε)) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, (thetaHat1 y1 i - θ i) ^ 2 := by
    intro y1
    dsimp [g]
    have hint_i : ∀ i : Fin m,
        Integrable (fun y2 : Fin m → ℝ ↦
          (thetaHat1 y1 i - y2 i / (1 - ε)) ^ 2 - d i / (1 - ε)) (P.map (multiAreaTest ε)) := by
      intro i
      have hη : MemLp (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) 2
          (P.map (multiAreaTest ε)) :=
        (hcoord_sub i).memLp (memLp_id_gaussianReal' (μ := 0)
          (v := (d i / (1 - ε)).toNNReal) 2 ENNReal.ofNat_ne_top)
      have hsub : MemLp (fun y2 : Fin m → ℝ ↦
          (thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) 2 (P.map (multiAreaTest ε)) :=
        (memLp_const _).sub hη
      have heq : (fun y2 : Fin m → ℝ ↦ (thetaHat1 y1 i - y2 i / (1 - ε)) ^ 2 - d i / (1 - ε)) =
          fun y2 : Fin m → ℝ ↦
            ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
        ext y2
        ring
      rw [heq]
      exact hsub.integrable_sq.sub (integrable_const _)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun y2 : Fin m → ℝ ↦ (thetaHat1 y1 i - y2 i / (1 - ε)) ^ 2 - d i / (1 - ε)) =
        fun y2 : Fin m → ℝ ↦
          ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
      ext y2
      ring
    have hint_sq : Integrable (fun y2 : Fin m → ℝ ↦
        ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2) (P.map (multiAreaTest ε)) := by
      refine ((hint_i i).add (integrable_const (d i / (1 - ε)))).congr
        (Filter.Eventually.of_forall fun y2 ↦ ?_)
      simp only [Pi.add_apply]
      ring
    rw [heq, integral_sub hint_sq (integrable_const _)]
    have hcomp := (hcoord_sub i).integral_comp
      (f := fun x : ℝ ↦ ((thetaHat1 y1 i - θ i) - x) ^ 2) (by fun_prop)
    change ∫ y2 : Fin m → ℝ, ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2
        ∂(P.map (multiAreaTest ε)) =
      ∫ x : ℝ, ((thetaHat1 y1 i - θ i) - x) ^ 2 ∂gaussianReal 0 (d i / (1 - ε)).toNNReal at hcomp
    rw [hcomp, integral_const_sub_sq_gaussianReal _ (div_nonneg (hd i) h1ε.le),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    ring
  have hcv_slice : ∀ y1 : Fin m → ℝ,
      Var[fun y2 ↦ g y1 y2; P.map (multiAreaTest ε)] =
        (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
          ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (thetaHat1 y1 i - θ i) ^ 2) := by
    intro y1
    let Z : Fin m → (Fin m → ℝ) → ℝ := fun i y2 ↦
      (thetaHat1 y1 i - y2 i / (1 - ε)) ^ 2 - d i / (1 - ε)
    have hZ_mem : ∀ i : Fin m, MemLp (Z i) 2 (P.map (multiAreaTest ε)) := by
      intro i
      have hη4 : MemLp (fun y2 : Fin m → ℝ ↦ y2 i / (1 - ε) - θ i) 4
          (P.map (multiAreaTest ε)) :=
        (hcoord_sub i).memLp (memLp_id_gaussianReal' (μ := 0)
          (v := (d i / (1 - ε)).toNNReal) 4 ENNReal.ofNat_ne_top)
      have hsub4 : MemLp (fun y2 : Fin m → ℝ ↦
          (thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) 4 (P.map (multiAreaTest ε)) :=
        (memLp_const _).sub hη4
      have hmeas_sub : Measurable (fun y2 : Fin m → ℝ ↦
          (thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) := by fun_prop
      have hsq2 := memLp_two_sq_of_memLp_four hmeas_sub hsub4
      have heq : Z i = fun y2 : Fin m → ℝ ↦
          ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
        ext y2
        dsimp [Z]
        ring
      rw [heq]
      exact hsq2.sub (memLp_const _)
    have hind_pi : iIndepFun (fun (i : Fin m) (y2 : Fin m → ℝ) ↦ y2 i)
        (P.map (multiAreaTest ε)) := by
      rw [hte_law]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    have hind_Z : Pairwise fun i j ↦ IndepFun (Z i) (Z j) (P.map (multiAreaTest ε)) := by
      intro i j hij
      let f_i : ℝ → ℝ := fun x ↦ (thetaHat1 y1 i - x / (1 - ε)) ^ 2 - d i / (1 - ε)
      let f_j : ℝ → ℝ := fun x ↦ (thetaHat1 y1 j - x / (1 - ε)) ^ 2 - d j / (1 - ε)
      exact (hind_pi.indepFun hij).comp (by fun_prop : Measurable f_i)
        (by fun_prop : Measurable f_j)
    have hg_eq : (fun y2 : Fin m → ℝ ↦ g y1 y2) = (m : ℝ)⁻¹ • ∑ i : Fin m, Z i := by
      ext y2
      simp [g, Z]
    rw [hg_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hZ_mem i)
      (fun i _ j _ hij ↦ hind_Z hij)]
    have hvar_i : ∀ i : Fin m,
        Var[Z i; P.map (multiAreaTest ε)] =
          2 * ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (thetaHat1 y1 i - θ i) ^ 2) := by
      intro i
      have heq : Z i = fun y2 : Fin m → ℝ ↦
          ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2 - d i / (1 - ε) := by
        ext y2
        dsimp [Z]
        ring
      have hsq_mem : MemLp (fun y2 : Fin m → ℝ ↦
          ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2) 2 (P.map (multiAreaTest ε)) := by
        have h' := (hZ_mem i).add (memLp_const (d i / (1 - ε)))
        exact h'.ae_eq (Filter.Eventually.of_forall fun y2 ↦ by dsimp [Z]; ring)
      rw [heq, variance_sub_const hsq_mem.aestronglyMeasurable]
      have hcomp := variance_comp_of_hasLaw (hcoord_sub i)
        (f := fun x : ℝ ↦ ((thetaHat1 y1 i - θ i) - x) ^ 2) (by fun_prop)
      change Var[fun y2 : Fin m → ℝ ↦ ((thetaHat1 y1 i - θ i) - (y2 i / (1 - ε) - θ i)) ^ 2;
          P.map (multiAreaTest ε)] =
        Var[fun x : ℝ ↦ ((thetaHat1 y1 i - θ i) - x) ^ 2;
          gaussianReal 0 (d i / (1 - ε)).toNNReal] at hcomp
      rw [hcomp, variance_const_sub_sq_gaussianReal _ (div_nonneg (hd i) h1ε.le)]
      ring
    simp_rw [hvar_i]
    rw [← Finset.mul_sum]
    ring
  have hce_ae : P[thinnedMSEEstimator d ε thetaHat1 |
      MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[P]
      fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2 := by
    rw [hmse_eq]
    filter_upwards [condExp_comp_of_indepFun htr_meas hte_meas hind_vec
      (hg_mem2.integrable one_le_two)] with ω hω
    exact hω.trans (hce_slice (multiAreaTrain ε ω))
  have hcv_ae : Var[thinnedMSEEstimator d ε thetaHat1; P |
      MeasurableSpace.comap (multiAreaTrain ε) inferInstance] =ᵐ[P]
      fun ω ↦ (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
        ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) *
          (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2) := by
    rw [hmse_eq]
    filter_upwards [condVar_comp_of_indepFun htr_meas hte_meas hind_vec hg_mem2] with ω hω
    exact hω.trans (hcv_slice (multiAreaTrain ε ω))
  have hlotv := variance_thinnedMSEEstimator_lotv θ hd hε0 hε1 htheta_meas htheta_mem4
  rw [hlotv, variance_congr hce_ae, integral_congr_ae hcv_ae]
  congr 1
  have hint_sq : ∀ i : Fin m,
      Integrable (fun ω ↦ (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2) P :=
    fun i ↦ ((htheta_mem4 i).mono_exponent (by norm_num) |>.sub (memLp_const (θ i))).integrable_sq
  have hint_term : ∀ i : Fin m,
      Integrable (fun ω ↦ (d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) *
        (thetaHat1 (multiAreaTrain ε ω) i - θ i) ^ 2) P :=
    fun i ↦ (integrable_const _).add ((hint_sq i).const_mul _)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (integrable_const _) ((hint_sq i).const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]

end EstimatorVarianceDecomposition

end Papers.arxiv_2604_04141
