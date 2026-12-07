module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_21717.Preliminaries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Volume-Biased Product Measure and Initial $L\log L$-Luxemburg Discrepancy Asymptotics

This module formalizes the volume-biased probability measure $\nu_d = \mu^{\otimes d}$ on
$[0, 1]^d$, the logarithmic box-volume sum $S_d = -\log v_d(\boldsymbol{T})$, its exponential
moment generating function and Cramér–Chernoff concentration bound, and the exact first-order
dimension asymptotics of the initial $L\log L$-Luxemburg discrepancy $\mathrm{disc}_\Phi(0, d)$ in
standard Lean axioms.

Specifically, setting $\alpha_d = 2^d \|v_d\|_\Phi = 2^d \mathrm{disc}_\Phi(0, d)$ and
$c_0 = \log 2 - 1 / 2 > 0$, we construct the one-dimensional density $\mathrm{d}\mu(t) = 2 t\,
\mathrm{d}t$ on $[0, 1]$ and its $d$-fold product $\nu_d = \mu^{\otimes d}$, identify the
Radon–Nikodym density $\mathrm{d}\nu_d(\boldsymbol{t}) = 2^d v_d(\boldsymbol{t})\,
\mathrm{d}\boldsymbol{t}$ with respect to `cubeMeasure d`, derive the fixed-point equation
$\alpha_d = \mathbb{E}_{\nu_d}[\log(1 + 2^d v_d(\boldsymbol{T}) / \alpha_d)]$ together with the
two-sided bounds $\kappa^{-1} \le \alpha_d \le d \log(4 / 3) + \log(1 + \kappa)$, prove that
$Y = -\log T$ has rate-two exponential tail, mean $1 / 2$, variance $1 / 4$, and moment generating
function $2 / (2 - \lambda)$ ($\lambda < 2$) under $\mu$, establish the Cramér–Chernoff upper-tail
bound for $S_d = \sum_{j=1}^d (-\log T_j)$, and deduce $\alpha_d / d \to c_0$ and
$\mathrm{disc}_\Phi(0, d) = (c_0 + o(1))\, d / 2^d$ as $d \to \infty$. We also provide reusable
one-dimensional restricted power integrals under $\mu$ supporting the fractional-moment contraction
analysis in higher dimensions.

## Main declarations

* `Papers.arxiv_2610_21717.scaledInitialDiscrepancy`,
  `Papers.arxiv_2610_21717.scaledInitialDiscrepancy_pos`,
  `Papers.arxiv_2610_21717.initialDiscrepancy_eq_scaled_mul_two_pow_inv`,
  `Papers.arxiv_2610_21717.initialDiscrepancyConst`,
  `Papers.arxiv_2610_21717.initialDiscrepancyConst_pos`.
* `Papers.arxiv_2610_21717.biasedCoordMeasure`,
  `Papers.arxiv_2610_21717.instIsProbabilityMeasureBiasedCoordMeasure`,
  `Papers.arxiv_2610_21717.ae_mem_Ioc_biasedCoordMeasure`,
  `Papers.arxiv_2610_21717.integral_biasedCoordMeasure_eq_intervalIntegral`,
  `Papers.arxiv_2610_21717.integrable_biasedCoordMeasure_iff_intervalIntegrable`,
  `Papers.arxiv_2610_21717.integral_indicator_Ioi_rpow_biasedCoordMeasure`,
  `Papers.arxiv_2610_21717.integral_indicator_Ioi_inv_biasedCoordMeasure`,
  `Papers.arxiv_2610_21717.integral_indicator_Ioi_inv_sqrt_biasedCoordMeasure`.
* `Papers.arxiv_2610_21717.volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.instIsProbabilityMeasureVolumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.volumeBiasedMeasure_eq_withDensity`,
  `Papers.arxiv_2610_21717.integral_volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.integrable_volumeBiasedMeasure_iff`,
  `Papers.arxiv_2610_21717.ae_coord_pos_volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.ae_boxVolume_pos_volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.volumeBiasedMeasure_boxVolume_eq_zero`.
* `Papers.arxiv_2610_21717.scaledInitialDiscrepancy_eq_integral`,
  `Papers.arxiv_2610_21717.inv_kappa_le_scaledInitialDiscrepancy`,
  `Papers.arxiv_2610_21717.integral_boxVolume_volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.scaledInitialDiscrepancy_le_log`,
  `Papers.arxiv_2610_21717.scaledInitialDiscrepancy_le_linear`,
  `Papers.arxiv_2610_21717.tendsto_log_scaledInitialDiscrepancy_div_atTop`.
* `Papers.arxiv_2610_21717.logVolumeSum`,
  `Papers.arxiv_2610_21717.ae_logVolumeSum_eq_neg_log_boxVolume`,
  `Papers.arxiv_2610_21717.ae_exp_neg_logVolumeSum`,
  `Papers.arxiv_2610_21717.biasedCoordMeasure_neg_log_gt`,
  `Papers.arxiv_2610_21717.integral_logVolumeSum`,
  `Papers.arxiv_2610_21717.integral_sq_sub_logVolumeSum`,
  `Papers.arxiv_2610_21717.variance_logVolumeSum`,
  `Papers.arxiv_2610_21717.integral_exp_mul_neg_log_biasedCoordMeasure`,
  `Papers.arxiv_2610_21717.integral_exp_mul_logVolumeSum`,
  `Papers.arxiv_2610_21717.volumeBiasedMeasure_logVolumeSum_ge_le`,
  `Papers.arxiv_2610_21717.volumeBiasedMeasure_logVolumeSum_gt_le`.
* `Papers.arxiv_2610_21717.abs_scaledInitialDiscrepancy_div_sub_posPart_le`,
  `Papers.arxiv_2610_21717.tendsto_scaledInitialDiscrepancy_div_atTop`,
  `Papers.arxiv_2610_21717.tendsto_initialDiscrepancy_div_atTop`,
  `Papers.arxiv_2610_21717.isLittleO_initialDiscrepancy`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex`:
* Section 3 (`\label{eq:md-ad}`): `scaledInitialDiscrepancy`,
  `initialDiscrepancy_eq_scaled_mul_two_pow_inv`, `initialDiscrepancyConst`.
* Section 3 (`\label{eq:nud}`, `\label{eq:productmeasure}`): `biasedCoordMeasure`,
  `volumeBiasedMeasure`, `volumeBiasedMeasure_eq_withDensity`, `integral_volumeBiasedMeasure`,
  `ae_coord_pos_volumeBiasedMeasure`, `ae_boxVolume_pos_volumeBiasedMeasure`.
* Section 3 (`\label{eq:ad-equation}`, `\label{eq:ad-lower}`, `\label{eq:ad-upper}`,
  `\label{eq:logad}`): `scaledInitialDiscrepancy_eq_integral`,
  `inv_kappa_le_scaledInitialDiscrepancy`, `integral_boxVolume_volumeBiasedMeasure`,
  `scaledInitialDiscrepancy_le_log`, `scaledInitialDiscrepancy_le_linear`,
  `tendsto_log_scaledInitialDiscrepancy_div_atTop`.
* Section 3 (`\label{eq:Sd}`, `\label{eq:Sd-moments}`, line 333): `logVolumeSum`,
  `biasedCoordMeasure_neg_log_gt`, `integral_logVolumeSum`, `integral_sq_sub_logVolumeSum`,
  `variance_logVolumeSum`.
* Section 3 (`\label{eq:ad-positive-part}`, `\label{eq:ad-asymptotic}`, `\label{prop:initial}`):
  `abs_scaledInitialDiscrepancy_div_sub_posPart_le`, `tendsto_scaledInitialDiscrepancy_div_atTop`,
  `tendsto_initialDiscrepancy_div_atTop`, `isLittleO_initialDiscrepancy`.
* Section 4 (proof of `\label{lem:localization}`, lines 474–489; proof of
  `\label{lem:one-dimensional}`, lines 569–576): `integral_exp_mul_neg_log_biasedCoordMeasure`,
  `integral_exp_mul_logVolumeSum`, `volumeBiasedMeasure_logVolumeSum_ge_le`,
  `volumeBiasedMeasure_logVolumeSum_gt_le`, `integral_indicator_Ioi_rpow_biasedCoordMeasure`,
  `integral_indicator_Ioi_inv_biasedCoordMeasure`,
  `integral_indicator_Ioi_inv_sqrt_biasedCoordMeasure`.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_21717

/-! ### Scaled Initial Discrepancy $\alpha_d$ and Asymptotic Constant $c_0$ -/

/-- The scaled initial $L\log L$-Luxemburg discrepancy $\alpha_d = 2^d \|v_d\|_\Phi$. -/
def scaledInitialDiscrepancy (d : ℕ) : ℝ := (2 : ℝ) ^ d * initialDiscrepancy d

theorem scaledInitialDiscrepancy_def (d : ℕ) :
    scaledInitialDiscrepancy d = (2 : ℝ) ^ d * initialDiscrepancy d := (rfl)

/-- Strict positivity $0 < \alpha_d$ in every dimension $d \in \mathbb{N}$. -/
theorem scaledInitialDiscrepancy_pos (d : ℕ) : 0 < scaledInitialDiscrepancy d := by
  rw [scaledInitialDiscrepancy_def]
  exact mul_pos (pow_pos two_pos d) (initialDiscrepancy_pos d)

/-- Nonnegativity $0 \le \alpha_d$ in every dimension $d \in \mathbb{N}$. -/
theorem scaledInitialDiscrepancy_nonneg (d : ℕ) : 0 ≤ scaledInitialDiscrepancy d :=
  (scaledInitialDiscrepancy_pos d).le

/-- Nonvanishing $\alpha_d \ne 0$ in every dimension $d \in \mathbb{N}$. -/
theorem scaledInitialDiscrepancy_ne_zero (d : ℕ) : scaledInitialDiscrepancy d ≠ 0 :=
  (scaledInitialDiscrepancy_pos d).ne'

/-- Recovery of the initial discrepancy $\|v_d\|_\Phi = \alpha_d / 2^d$. -/
theorem initialDiscrepancy_eq_scaled_mul_two_pow_inv (d : ℕ) :
    initialDiscrepancy d = scaledInitialDiscrepancy d / (2 : ℝ) ^ d := by
  rw [scaledInitialDiscrepancy_def, mul_div_cancel_left₀ _ (pow_ne_zero d two_ne_zero)]

@[simp] theorem scaledInitialDiscrepancy_zero : scaledInitialDiscrepancy 0 = kappa⁻¹ := by
  rw [scaledInitialDiscrepancy_def, pow_zero, one_mul, initialDiscrepancy_def,
    show boxVolume 0 = fun _ : Fin 0 → ℝ ↦ (1 : ℝ) from funext boxVolume_zero_dim,
    llogLNorm_const_one]

/-- The asymptotic constant $c_0 = \log 2 - 1 / 2$ governing the initial $L\log L$-Luxemburg
discrepancy. -/
def initialDiscrepancyConst : ℝ := Real.log 2 - 1 / 2

theorem initialDiscrepancyConst_def : initialDiscrepancyConst = Real.log 2 - 1 / 2 := (rfl)

/-- Strict positivity $0 < \log 2 - 1 / 2$ of `initialDiscrepancyConst`. -/
theorem initialDiscrepancyConst_pos : 0 < initialDiscrepancyConst := by
  rw [initialDiscrepancyConst_def]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hprod : Real.log (2 / 3) + Real.log (3 / 4) = -Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (2 : ℝ) / 3 * (3 / 4) = 2⁻¹ by norm_num, Real.log_inv]
  linarith

/-! ### Volume-Biased Coordinate Measure $\mu$ and Product Measure $\nu_d$ -/

/-- The one-dimensional volume-biased probability measure $\mathrm{d}\mu(t) = 2 t\,\mathrm{d}t$ on
$[0, 1]$. -/
def biasedCoordMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (2 * t))

theorem biasedCoordMeasure_def :
    biasedCoordMeasure =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (2 * t)) := (rfl)

private lemma measurable_two_mul_ofReal : Measurable (fun t : ℝ ↦ ENNReal.ofReal (2 * t)) := by
  fun_prop

/-- `biasedCoordMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureBiasedCoordMeasure :
    IsProbabilityMeasure biasedCoordMeasure := by
  refine ⟨?_⟩
  rw [biasedCoordMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun t : ℝ ↦ 2 * t) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ 2 * t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by linarith [ht.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have heval : ∫ t in (0 : ℝ)..1, 2 * t = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [heval, ENNReal.ofReal_one]

/-- `biasedCoordMeasure` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassBiasedCoordMeasure : NullSingletonClass biasedCoordMeasure :=
  ⟨fun x ↦ by
    rw [biasedCoordMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (by simp)⟩

/-- Almost every point under `biasedCoordMeasure` lies in $(0, 1]$. -/
theorem ae_mem_Ioc_biasedCoordMeasure : ∀ᵐ t ∂biasedCoordMeasure, t ∈ Set.Ioc (0 : ℝ) 1 := by
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hae_ne : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ≠ 0 := ae_iff.2 (by simp)
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [hae_le, hae_ne] with t ht hne
    exact ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩
  rw [biasedCoordMeasure_def]
  exact withDensity_absolutelyContinuous _ _ hae

/-- Almost every point under `biasedCoordMeasure` lies in $[0, 1]$. -/
theorem ae_mem_Icc_biasedCoordMeasure : ∀ᵐ t ∂biasedCoordMeasure, t ∈ Set.Icc (0 : ℝ) 1 :=
  ae_mem_Ioc_biasedCoordMeasure.mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht

/-- Integration against `biasedCoordMeasure` reduces to the interval integral
$\int_0^1 2 t f(t)\,\mathrm{d}t$. -/
theorem integral_biasedCoordMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t, f t ∂biasedCoordMeasure = ∫ t in (0 : ℝ)..1, 2 * t * f t := by
  have hfin : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ENNReal.ofReal (2 * t) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hcongr : ∫ t, (ENNReal.ofReal (2 * t)).toReal • f t ∂volume.restrict (Set.Icc (0 : ℝ) 1) =
      ∫ t, 2 * t * f t ∂volume.restrict (Set.Icc (0 : ℝ) 1) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (by linarith [ht.1]), smul_eq_mul])
  rw [biasedCoordMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_two_mul_ofReal hfin,
    hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Integrability under `biasedCoordMeasure` is equivalent to interval integrability of
$t \mapsto 2 t f(t)$ on $[0, 1]$. -/
theorem integrable_biasedCoordMeasure_iff_intervalIntegrable {f : ℝ → ℝ} :
    Integrable f biasedCoordMeasure ↔
      IntervalIntegrable (fun t ↦ 2 * t * f t) volume 0 1 := by
  have hfin : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ENNReal.ofReal (2 * t) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [biasedCoordMeasure_def,
    integrable_withDensity_iff_integrable_smul' measurable_two_mul_ofReal hfin,
    intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one, IntegrableOn]
  refine integrable_congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by linarith [ht.1]), smul_eq_mul]

/-- Integrability of real powers $t \mapsto t^p$ under `biasedCoordMeasure` for $p > -2$. -/
theorem integrable_rpow_biasedCoordMeasure {p : ℝ} (hp : -2 < p) :
    Integrable (fun t : ℝ ↦ t ^ p) biasedCoordMeasure := by
  rw [integrable_biasedCoordMeasure_iff_intervalIntegrable,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hrpow : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (p + 1)) (Set.Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p + 1)).const_mul 2
  refine hrpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  calc 2 * t ^ (p + 1) = 2 * (t ^ p * t ^ (1 : ℝ)) := by rw [Real.rpow_add ht.1 p 1]
    _ = 2 * t * t ^ p := by rw [Real.rpow_one]; ring

/-- Exact expectation $\int t^p\,\mathrm{d}\mu(t) = \frac{2}{p + 2}$ under `biasedCoordMeasure` for
every $p > -2$. -/
theorem integral_rpow_biasedCoordMeasure {p : ℝ} (hp : -2 < p) :
    ∫ t : ℝ, t ^ p ∂biasedCoordMeasure = 2 / (p + 2) := by
  rw [integral_biasedCoordMeasure_eq_intervalIntegral]
  have hcongr : ∫ t in (0 : ℝ)..1, 2 * t * t ^ p = ∫ t in (0 : ℝ)..1, 2 * t ^ (p + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht ↦ by
      calc 2 * t * t ^ p = 2 * (t ^ p * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * t ^ (p + 1) := by rw [← Real.rpow_add ht.1 p 1]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  ring

/-- Integrability of $\mathbf{1}_{(x, \infty)}(t) t^p$ under `biasedCoordMeasure` for every
$x \in \mathbb{R}$ and $p > -2$. -/
theorem integrable_indicator_Ioi_rpow_biasedCoordMeasure {p : ℝ} (x : ℝ) (hp : -2 < p) :
    Integrable (Set.indicator (Set.Ioi x) fun t : ℝ ↦ t ^ p) biasedCoordMeasure :=
  (integrable_rpow_biasedCoordMeasure hp).indicator measurableSet_Ioi

/-- Restricted power integral $\int \mathbf{1}_{(x, \infty)}(t) t^p\,\mathrm{d}\mu(t) =
\frac{2}{p + 2}(1 - x^{p + 2})$ for $x \in [0, 1]$ and $p > -2$. -/
theorem integral_indicator_Ioi_rpow_biasedCoordMeasure {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : -2 < p) :
    ∫ t, Set.indicator (Set.Ioi x) (fun s ↦ s ^ p) t ∂biasedCoordMeasure =
      2 / (p + 2) * (1 - x ^ (p + 2)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hae : (Set.indicator (Set.Ioi (0 : ℝ)) fun s : ℝ ↦ s ^ p) =ᵐ[biasedCoordMeasure]
        fun s : ℝ ↦ s ^ p :=
      ae_mem_Ioc_biasedCoordMeasure.mono fun t ht ↦ Set.indicator_of_mem ht.1 _
    rw [integral_congr_ae hae, integral_rpow_biasedCoordMeasure hp,
      Real.zero_rpow (by linarith), sub_zero, mul_one]
  · rw [integral_biasedCoordMeasure_eq_intervalIntegral]
    have hint1 : IntervalIntegrable
        (fun t ↦ 2 * t * Set.indicator (Set.Ioi x) (fun s ↦ s ^ p) t) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx0]
      refine (integrableOn_zero (s := Set.Ioc 0 x) (μ := volume)).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioc
      have hnot : t ∉ Set.Ioi x := not_lt.2 ht.2
      simp [Set.indicator_of_notMem hnot]
    have hint2 : IntervalIntegrable
        (fun t ↦ 2 * t * Set.indicator (Set.Ioi x) (fun s ↦ s ^ p) t) volume x 1 := by
      have hall := integrable_biasedCoordMeasure_iff_intervalIntegrable.1
        (integrable_indicator_Ioi_rpow_biasedCoordMeasure x hp)
      have hsub : Set.uIcc x 1 ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hx0
      exact hall.mono_set hsub
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hz : ∫ t in (0 : ℝ)..x,
        2 * t * Set.indicator (Set.Ioi x) (fun s ↦ s ^ p) t = 0 := by
      rw [intervalIntegral.integral_of_le hx0]
      refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans (integral_zero ℝ ℝ)
      have hnot : t ∉ Set.Ioi x := not_lt.2 ht.2
      simp [Set.indicator_of_notMem hnot]
    have hpos : ∫ t in x..1, 2 * t * Set.indicator (Set.Ioi x) (fun s ↦ s ^ p) t =
        ∫ t in x..1, 2 * t ^ (p + 1) := by
      rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [Set.indicator_of_mem ht.1]
      calc 2 * t * t ^ p = 2 * (t ^ p * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * t ^ (p + 1) := by rw [← Real.rpow_add (hx_pos.trans ht.1) p 1]
    rw [hz, zero_add, hpos, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, show p + 1 + 1 = p + 2 by ring]
    ring

/-- Integrability of $\mathbf{1}_{(x, \infty)}(t) t^{-1}$ under `biasedCoordMeasure`. -/
theorem integrable_indicator_Ioi_inv_biasedCoordMeasure (x : ℝ) :
    Integrable (Set.indicator (Set.Ioi x) fun t : ℝ ↦ t⁻¹) biasedCoordMeasure := by
  refine (integrable_indicator_Ioi_rpow_biasedCoordMeasure x (p := -1) (by norm_num)).congr ?_
  exact ae_mem_Ioc_biasedCoordMeasure.mono fun t _ ↦ by
    by_cases ht : t ∈ Set.Ioi x
    · simp [ht, Real.rpow_neg_one]
    · simp [ht]

/-- One-dimensional expectation $\int \mathbf{1}_{(x, \infty)}(t) t^{-1}\,\mathrm{d}\mu(t) =
2(1 - x)$ for $x \in [0, 1]$. -/
theorem integral_indicator_Ioi_inv_biasedCoordMeasure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t, Set.indicator (Set.Ioi x) (fun s ↦ s⁻¹) t ∂biasedCoordMeasure = 2 * (1 - x) := by
  have hcongr : ∫ t, Set.indicator (Set.Ioi x) (fun s ↦ s⁻¹) t ∂biasedCoordMeasure =
      ∫ t, Set.indicator (Set.Ioi x) (fun s : ℝ ↦ s ^ (-1 : ℝ)) t ∂biasedCoordMeasure :=
    integral_congr_ae (ae_mem_Ioc_biasedCoordMeasure.mono fun t _ ↦ by
      by_cases ht : t ∈ Set.Ioi x <;> simp [ht, Real.rpow_neg_one])
  rw [hcongr, integral_indicator_Ioi_rpow_biasedCoordMeasure hx0 hx1 (by norm_num)]
  norm_num

/-- Integrability of $\mathbf{1}_{(x, \infty)}(t) t^{-1/2}$ under `biasedCoordMeasure`. -/
theorem integrable_indicator_Ioi_inv_sqrt_biasedCoordMeasure (x : ℝ) :
    Integrable (Set.indicator (Set.Ioi x) fun t : ℝ ↦ (Real.sqrt t)⁻¹) biasedCoordMeasure := by
  refine (integrable_indicator_Ioi_rpow_biasedCoordMeasure x (p := -1 / 2) (by norm_num)).congr ?_
  exact ae_mem_Ioc_biasedCoordMeasure.mono fun t ht0 ↦ by
    by_cases ht : t ∈ Set.Ioi x
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.sqrt_eq_rpow,
        ← Real.rpow_neg ht0.1.le, neg_div]
    · simp [ht]

/-- One-dimensional fractional expectation
$\int \mathbf{1}_{(x, \infty)}(t) (\sqrt{t})^{-1}\,\mathrm{d}\mu(t) =
\frac{4}{3}(1 - x^{3 / 2})$ for $x \in [0, 1]$. -/
theorem integral_indicator_Ioi_inv_sqrt_biasedCoordMeasure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t, Set.indicator (Set.Ioi x) (fun s ↦ (Real.sqrt s)⁻¹) t ∂biasedCoordMeasure =
      4 / 3 * (1 - x ^ ((3 : ℝ) / 2)) := by
  have hcongr : ∫ t, Set.indicator (Set.Ioi x) (fun s ↦ (Real.sqrt s)⁻¹) t ∂biasedCoordMeasure =
      ∫ t, Set.indicator (Set.Ioi x) (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) t ∂biasedCoordMeasure :=
    integral_congr_ae (ae_mem_Ioc_biasedCoordMeasure.mono fun t ht0 ↦ by
      by_cases ht : t ∈ Set.Ioi x
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.sqrt_eq_rpow,
          ← Real.rpow_neg ht0.1.le, neg_div]
      · simp [ht])
  rw [hcongr, integral_indicator_Ioi_rpow_biasedCoordMeasure hx0 hx1 (by norm_num)]
  ring_nf

/-- The $d$-dimensional volume-biased product probability measure $\nu_d = \mu^{\otimes d}$ on
$\mathbb{R}^d$. -/
def volumeBiasedMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ biasedCoordMeasure

theorem volumeBiasedMeasure_def (d : ℕ) :
    volumeBiasedMeasure d = Measure.pi fun _ : Fin d ↦ biasedCoordMeasure := (rfl)

/-- `volumeBiasedMeasure d` is a probability measure on $\mathbb{R}^d$ for every
$d \in \mathbb{N}$. -/
instance instIsProbabilityMeasureVolumeBiasedMeasure (d : ℕ) :
    IsProbabilityMeasure (volumeBiasedMeasure d) := by
  rw [volumeBiasedMeasure_def]
  infer_instance

private lemma lintegral_fin_prod_eq_prod :
    ∀ (d : ℕ) (ν : Fin d → Measure ℝ) [∀ i, SigmaFinite (ν i)] (g : Fin d → ℝ → ℝ≥0∞)
      (_ : ∀ i, AEMeasurable (g i) (ν i)),
      ∫⁻ t : Fin d → ℝ, ∏ i : Fin d, g i (t i) ∂Measure.pi ν =
        ∏ i : Fin d, ∫⁻ x, g i x ∂ν i
  | 0, ν, _, g, _ => by simp
  | d + 1, ν, _, g, hg => by
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcomp :
        (fun p : ℝ × (Fin d → ℝ) ↦
          ∏ i : Fin (d + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i)) =
        fun p : ℝ × (Fin d → ℝ) ↦ g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j) := by
      ext ⟨x, y⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    change ∫⁻ p : ℝ × (Fin d → ℝ),
        ∏ i : Fin (d + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i)
        ∂(ν 0).prod (Measure.pi fun j : Fin d ↦ ν j.succ) = _
    rw [hcomp]
    have hmeas_prod : AEMeasurable (fun y : Fin d → ℝ ↦ ∏ j : Fin d, g j.succ (y j))
        (Measure.pi fun j : Fin d ↦ ν j.succ) :=
      (Finset.aemeasurable_prod Finset.univ fun (j : Fin d) _ ↦
        (hg j.succ).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)).congr
        (Eventually.of_forall fun y ↦ by simp)
    rw [lintegral_prod_mul (hg 0) hmeas_prod,
      lintegral_fin_prod_eq_prod d (fun j : Fin d ↦ ν j.succ) (fun j : Fin d ↦ g j.succ)
        (fun j : Fin d ↦ hg j.succ),
      Fin.prod_univ_succ]

/-- Radon–Nikodym representation $\mathrm{d}\nu_d(\boldsymbol{t}) = 2^d v_d(\boldsymbol{t})\,
\mathrm{d}\boldsymbol{t}$ of `volumeBiasedMeasure d` with respect to `cubeMeasure d`. -/
theorem volumeBiasedMeasure_eq_withDensity (d : ℕ) :
    volumeBiasedMeasure d =
      (cubeMeasure d).withDensity (fun t ↦ ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t)) := by
  rw [volumeBiasedMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), cubeMeasure_eq_pi, Measure.restrict_pi_pi]
  have hae_nn : ∀ᵐ t : Fin d → ℝ ∂Measure.pi (fun i : Fin d ↦ μ₀.restrict (s i)),
      ∀ i : Fin d, 0 ≤ t i := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ x : ℝ ∂μ₀.restrict (s i), 0 ≤ x :=
      ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc |>.mono fun x hx ↦ hx.1)
    exact (Measure.tendsto_eval_ae_ae (μ := fun k : Fin d ↦ μ₀.restrict (s k)) (i := i)).eventually
      h1
  have hcongr : ∀ᵐ t : Fin d → ℝ ∂Measure.pi (fun i : Fin d ↦ μ₀.restrict (s i)),
      ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t) =
        ∏ i : Fin d, ENNReal.ofReal (2 * t i) := by
    filter_upwards [hae_nn] with t ht
    have hmul : (2 : ℝ) ^ d * boxVolume d t = ∏ i : Fin d, (2 * t i) := by
      rw [boxVolume_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hmul, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (ht i)]
  rw [lintegral_congr_ae hcongr,
    lintegral_fin_prod_eq_prod d (fun i ↦ μ₀.restrict (s i))
      (fun _ x ↦ ENNReal.ofReal (2 * x)) (fun _ ↦ measurable_two_mul_ofReal.aemeasurable)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [biasedCoordMeasure_def, withDensity_apply _ (hs i)]

/-- Change-of-measure formula $\int f\,\mathrm{d}\nu_d =
2^d \int_{[0, 1]^d} v_d(\boldsymbol{t}) f(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t}$. -/
theorem integral_volumeBiasedMeasure (d : ℕ) {f : (Fin d → ℝ) → ℝ} :
    ∫ t, f t ∂volumeBiasedMeasure d = (2 : ℝ) ^ d * ∫ t, boxVolume d t * f t ∂cubeMeasure d := by
  have hmeas : Measurable (fun t : Fin d → ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t)) :=
    (measurable_const.mul (measurable_boxVolume d)).ennreal_ofReal
  have hfin : ∀ᵐ t ∂cubeMeasure d, ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [volumeBiasedMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  have hcongr : (fun t ↦ (ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t)).toReal • f t)
      =ᵐ[cubeMeasure d] fun t ↦ (2 : ℝ) ^ d * (boxVolume d t * f t) :=
    (ae_mem_unitCube d).mono fun t ht ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg zero_le_two d) (boxVolume_nonneg ht)),
        smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- Integrability under `volumeBiasedMeasure d` is equivalent to integrability of
$\boldsymbol{t} \mapsto v_d(\boldsymbol{t}) f(\boldsymbol{t})$ under `cubeMeasure d`. -/
theorem integrable_volumeBiasedMeasure_iff (d : ℕ) {f : (Fin d → ℝ) → ℝ} :
    Integrable f (volumeBiasedMeasure d) ↔
      Integrable (fun t ↦ boxVolume d t * f t) (cubeMeasure d) := by
  have hmeas : Measurable (fun t : Fin d → ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t)) :=
    (measurable_const.mul (measurable_boxVolume d)).ennreal_ofReal
  have hfin : ∀ᵐ t ∂cubeMeasure d, ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [volumeBiasedMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' hmeas hfin]
  have hcongr : Integrable (fun t ↦ (ENNReal.ofReal ((2 : ℝ) ^ d * boxVolume d t)).toReal • f t)
      (cubeMeasure d) ↔ Integrable (fun t ↦ (2 : ℝ) ^ d * (boxVolume d t * f t)) (cubeMeasure d) :=
    integrable_congr ((ae_mem_unitCube d).mono fun t ht ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg zero_le_two d) (boxVolume_nonneg ht)),
        smul_eq_mul, mul_assoc])
  rw [hcongr]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul ((2 : ℝ) ^ d)⟩
  exact (h.const_mul (((2 : ℝ) ^ d)⁻¹)).congr (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [inv_mul_cancel_left₀ (pow_ne_zero d two_ne_zero)])

/-- Almost every point under `volumeBiasedMeasure d` has strictly positive coordinates in
$(0, 1]$. -/
theorem ae_coord_pos_volumeBiasedMeasure (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, ∀ j : Fin d, 0 < t j ∧ t j ≤ 1 := by
  rw [volumeBiasedMeasure_def, ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ↦ biasedCoordMeasure) (i := j)).eventually
    ae_mem_Ioc_biasedCoordMeasure

/-- Almost every point under `volumeBiasedMeasure d` lies in `unitCube d`. -/
theorem ae_mem_unitCube_volumeBiasedMeasure (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, t ∈ unitCube d :=
  (ae_coord_pos_volumeBiasedMeasure d).mono fun _ ht ↦
    mem_unitCube.2 fun j ↦ ⟨(ht j).1.le, (ht j).2⟩

/-- Almost everywhere strict positivity $0 < v_d(\boldsymbol{t})$ under `volumeBiasedMeasure d`. -/
theorem ae_boxVolume_pos_volumeBiasedMeasure (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, 0 < boxVolume d t :=
  (ae_coord_pos_volumeBiasedMeasure d).mono fun t ht ↦ by
    rw [boxVolume_def]
    exact Finset.prod_pos fun j _ ↦ (ht j).1

/-- Almost everywhere nonvanishing $v_d(\boldsymbol{t}) \ne 0$ under `volumeBiasedMeasure d`. -/
theorem ae_boxVolume_ne_zero_volumeBiasedMeasure (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, boxVolume d t ≠ 0 :=
  (ae_boxVolume_pos_volumeBiasedMeasure d).mono fun _ ht ↦ ht.ne'

/-- The coordinate-hyperplane union $\{\boldsymbol{t} : v_d(\boldsymbol{t}) = 0\}$ has
`volumeBiasedMeasure d`-measure zero. -/
theorem volumeBiasedMeasure_boxVolume_eq_zero (d : ℕ) :
    volumeBiasedMeasure d {t | boxVolume d t = 0} = 0 := by
  simpa only [Classical.not_not] using ae_iff.1 (ae_boxVolume_ne_zero_volumeBiasedMeasure d)

/-! ### Modular Fixed-Point Equation and Crude Bounds on $\alpha_d$ -/

/-- Integrability of $\boldsymbol{t} \mapsto \log(1 + 2^d v_d(\boldsymbol{t}) / \alpha_d)$ under
`volumeBiasedMeasure d`. -/
theorem integrable_log_scaled_boxVolume (d : ℕ) :
    Integrable (fun t ↦ Real.log (1 + (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d))
      (volumeBiasedMeasure d) := by
  have hm : AEStronglyMeasurable
      (fun t ↦ Real.log (1 + (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d))
      (volumeBiasedMeasure d) :=
    (Measurable.log (measurable_const.add
      ((measurable_const.mul (measurable_boxVolume d)).div_const _))).aestronglyMeasurable
  refine Integrable.of_bound hm
    (Real.log (1 + (2 : ℝ) ^ d / scaledInitialDiscrepancy d)) ?_
  filter_upwards [ae_mem_unitCube_volumeBiasedMeasure d] with t ht
  have hpos := scaledInitialDiscrepancy_pos d
  have hnn : 0 ≤ (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d :=
    div_nonneg (mul_nonneg (pow_nonneg zero_le_two d) (boxVolume_nonneg ht)) hpos.le
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  refine Real.log_le_log (by linarith) (add_le_add_right ?_ 1)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg zero_le_two d) (boxVolume_le_one ht)) hpos.le

/-- Modular fixed-point identity
$\alpha_d = \mathbb{E}_{\nu_d}\!\left[\log\!\left(1 + \frac{2^d v_d(\boldsymbol{T})}{\alpha_d}
\right)\right]$. -/
theorem scaledInitialDiscrepancy_eq_integral (d : ℕ) :
    scaledInitialDiscrepancy d =
      ∫ t, Real.log (1 + (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d)
        ∂volumeBiasedMeasure d := by
  have hmod := llogLModular_div_llogLNorm_eq_one_of_memOrlicz
    (memOrlicz_boxVolume d) (not_ae_zero_boxVolume d)
  rw [← initialDiscrepancy_def, llogLModular_def] at hmod
  rw [integral_volumeBiasedMeasure]
  have hcongr :
      (fun t ↦ boxVolume d t *
        Real.log (1 + (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d))
      =ᵐ[cubeMeasure d]
      fun t ↦ initialDiscrepancy d * llogL (boxVolume d t / initialDiscrepancy d) :=
    (ae_mem_unitCube d).mono fun t ht ↦ by
      dsimp only
      have hpos := initialDiscrepancy_pos d
      have hratio : (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d =
          boxVolume d t / initialDiscrepancy d := by
        rw [scaledInitialDiscrepancy_def, mul_div_mul_left _ _ (pow_ne_zero d two_ne_zero)]
      rw [hratio, llogL_of_nonneg (div_nonneg (boxVolume_nonneg ht) hpos.le),
        ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  rw [integral_congr_ae hcongr, integral_const_mul, hmod, mul_one, ← scaledInitialDiscrepancy_def]

/-- Lower bound $\kappa^{-1} \le \alpha_d$ derived from the $L^\Phi \hookrightarrow L_1$
embedding. -/
theorem inv_kappa_le_scaledInitialDiscrepancy (d : ℕ) :
    kappa⁻¹ ≤ scaledInitialDiscrepancy d := by
  have h := two_pow_inv_le_kappa_mul_initialDiscrepancy d
  have h1 : 1 ≤ kappa * scaledInitialDiscrepancy d := by
    have hm := mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two d)
    rw [mul_one_div_cancel (pow_ne_zero d two_ne_zero)] at hm
    calc (1 : ℝ) ≤ (2 : ℝ) ^ d * (kappa * initialDiscrepancy d) := hm
      _ = kappa * ((2 : ℝ) ^ d * initialDiscrepancy d) := by ring
      _ = kappa * scaledInitialDiscrepancy d := by rw [scaledInitialDiscrepancy_def]
  rw [inv_eq_one_div, div_le_iff₀ kappa_pos, mul_comm]
  exact h1

/-- Integrability of `boxVolume d` under `volumeBiasedMeasure d`. -/
theorem integrable_boxVolume_volumeBiasedMeasure (d : ℕ) :
    Integrable (boxVolume d) (volumeBiasedMeasure d) :=
  Integrable.of_bound (measurable_boxVolume d).aestronglyMeasurable 1
    ((ae_mem_unitCube_volumeBiasedMeasure d).mono fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact abs_boxVolume_le_one ht)

/-- Exact volume expectation $\mathbb{E}_{\nu_d}[v_d(\boldsymbol{T})] = (2 / 3)^d$. -/
theorem integral_boxVolume_volumeBiasedMeasure (d : ℕ) :
    ∫ t, boxVolume d t ∂volumeBiasedMeasure d = ((2 : ℝ) / 3) ^ d := by
  simp_rw [volumeBiasedMeasure_def, boxVolume_def]
  rw [integral_fintype_prod_eq_pow (f := fun x : ℝ ↦ x) (μ := biasedCoordMeasure),
    Fintype.card_fin]
  have h1d : ∫ x : ℝ, x ∂biasedCoordMeasure = 2 / 3 := by
    have hr := integral_rpow_biasedCoordMeasure (p := 1) (by norm_num)
    simp only [Real.rpow_one] at hr
    linarith
  rw [h1d]

/-- Concave-Jensen upper bound $\alpha_d \le \log(1 + (4 / 3)^d / \alpha_d)$. -/
theorem scaledInitialDiscrepancy_le_log (d : ℕ) :
    scaledInitialDiscrepancy d ≤
      Real.log (1 + ((4 : ℝ) / 3) ^ d / scaledInitialDiscrepancy d) := by
  have hpos := scaledInitialDiscrepancy_pos d
  let u : (Fin d → ℝ) → ℝ := fun t ↦ (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d
  let u₀ : ℝ := ((4 : ℝ) / 3) ^ d / scaledInitialDiscrepancy d
  have hu₀_nn : 0 ≤ u₀ := div_nonneg (by positivity) hpos.le
  have hu_int : Integrable u (volumeBiasedMeasure d) :=
    ((integrable_boxVolume_volumeBiasedMeasure d).const_mul ((2 : ℝ) ^ d)).div_const _
  have hu_mean : ∫ t, u t ∂volumeBiasedMeasure d = u₀ := by
    dsimp [u, u₀]
    rw [integral_div, integral_const_mul, integral_boxVolume_volumeBiasedMeasure,
      ← mul_pow, show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num]
  have hpt : ∀ᵐ t ∂volumeBiasedMeasure d,
      Real.log (1 + u t) - Real.log (1 + u₀) ≤ (u t - u₀) / (1 + u₀) := by
    filter_upwards [ae_mem_unitCube_volumeBiasedMeasure d] with t ht
    have hut : 0 ≤ u t :=
      div_nonneg (mul_nonneg (pow_nonneg zero_le_two d) (boxVolume_nonneg ht)) hpos.le
    have h1 : 0 < 1 + u t := by linarith
    have h2 : 0 < 1 + u₀ := by linarith
    calc Real.log (1 + u t) - Real.log (1 + u₀)
        = Real.log ((1 + u t) / (1 + u₀)) := (Real.log_div h1.ne' h2.ne').symm
      _ ≤ (1 + u t) / (1 + u₀) - 1 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      _ = (u t - u₀) / (1 + u₀) := by field_simp [h2.ne']; ring
  have hint_sub : Integrable (fun t ↦ Real.log (1 + u t) - Real.log (1 + u₀))
      (volumeBiasedMeasure d) :=
    (integrable_log_scaled_boxVolume d).sub (integrable_const _)
  have hint_rhs : Integrable (fun t ↦ (u t - u₀) / (1 + u₀)) (volumeBiasedMeasure d) :=
    (hu_int.sub (integrable_const u₀)).div_const _
  have hint_le := integral_mono_ae hint_sub hint_rhs hpt
  rw [integral_sub (integrable_log_scaled_boxVolume d) (integrable_const _), integral_const,
    probReal_univ, one_smul, ← scaledInitialDiscrepancy_eq_integral d, integral_div,
    integral_sub hu_int (integrable_const u₀), integral_const, probReal_univ, one_smul, hu_mean,
    sub_self, zero_div] at hint_le
  linarith

/-- Linear dimension upper bound $\alpha_d \le d \log(4 / 3) + \log(1 + \kappa)$. -/
theorem scaledInitialDiscrepancy_le_linear (d : ℕ) :
    scaledInitialDiscrepancy d ≤ (d : ℝ) * Real.log (4 / 3) + Real.log (1 + kappa) := by
  have hpos := scaledInitialDiscrepancy_pos d
  have hpow_pos : (0 : ℝ) < ((4 : ℝ) / 3) ^ d := by positivity
  have hdiv_nn : 0 ≤ ((4 : ℝ) / 3) ^ d / scaledInitialDiscrepancy d :=
    div_nonneg hpow_pos.le hpos.le
  have hkm_nn : 0 ≤ kappa * ((4 : ℝ) / 3) ^ d := mul_nonneg kappa_nonneg hpow_pos.le
  have hinv : ((4 : ℝ) / 3) ^ d / scaledInitialDiscrepancy d ≤ kappa * ((4 : ℝ) / 3) ^ d := by
    rw [div_le_iff₀ hpos]
    have hk := mul_le_mul_of_nonneg_left (inv_kappa_le_scaledInitialDiscrepancy d) kappa_nonneg
    rw [mul_inv_cancel₀ kappa_pos.ne'] at hk
    have hmul := mul_le_mul_of_nonneg_left hk hpow_pos.le
    linarith
  have hpow1 : (1 : ℝ) ≤ ((4 : ℝ) / 3) ^ d := one_le_pow₀ (by norm_num)
  have hprod : 1 + kappa * ((4 : ℝ) / 3) ^ d ≤ ((4 : ℝ) / 3) ^ d * (1 + kappa) := by
    nlinarith [kappa_nonneg]
  calc scaledInitialDiscrepancy d
      ≤ Real.log (1 + ((4 : ℝ) / 3) ^ d / scaledInitialDiscrepancy d) :=
        scaledInitialDiscrepancy_le_log d
    _ ≤ Real.log (1 + kappa * ((4 : ℝ) / 3) ^ d) :=
        Real.log_le_log (by linarith) (by linarith)
    _ ≤ Real.log (((4 : ℝ) / 3) ^ d * (1 + kappa)) :=
        Real.log_le_log (by linarith) hprod
    _ = (d : ℝ) * Real.log (4 / 3) + Real.log (1 + kappa) := by
        rw [Real.log_mul hpow_pos.ne' (by linarith [kappa_pos]), Real.log_pow]

/-- Logarithmic growth rate $\lim_{d \to \infty} (\log \alpha_d) / d = 0$. -/
theorem tendsto_log_scaledInitialDiscrepancy_div_atTop :
    Tendsto (fun d : ℕ ↦ Real.log (scaledInitialDiscrepancy d) / (d : ℝ)) atTop (𝓝 0) := by
  let C : ℝ := Real.log (4 / 3) + Real.log (1 + kappa)
  have hC_pos : 0 < C :=
    add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith [kappa_pos]))
  have hlow_tend : Tendsto (fun d : ℕ ↦ -Real.log kappa / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup_tend : Tendsto (fun d : ℕ ↦ Real.log C / (d : ℝ) + 2 / Real.sqrt (d : ℝ))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 0 by norm_num]
    refine (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add ?_
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    have hlog_ge : -Real.log kappa ≤ Real.log (scaledInitialDiscrepancy d) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 kappa_pos) (inv_kappa_le_scaledInitialDiscrepancy d)
    exact div_le_div_of_nonneg_right hlog_ge hd_pos.le
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    have hlin : scaledInitialDiscrepancy d ≤ C * (d : ℝ) := by
      have h1 := scaledInitialDiscrepancy_le_linear d
      have h2 : Real.log (1 + kappa) ≤ (d : ℝ) * Real.log (1 + kappa) :=
        le_mul_of_one_le_left (Real.log_nonneg (by linarith [kappa_pos])) hd_ge1
      dsimp [C]
      linarith
    have hlog_d : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
      have hsq := Real.log_le_sub_one_of_pos hs
      rw [Real.log_sqrt hd_pos.le] at hsq
      linarith
    have hlog_le : Real.log (scaledInitialDiscrepancy d) ≤ Real.log C + 2 * Real.sqrt (d : ℝ) := by
      calc Real.log (scaledInitialDiscrepancy d)
          ≤ Real.log (C * (d : ℝ)) :=
            Real.log_le_log (scaledInitialDiscrepancy_pos d) hlin
        _ = Real.log C + Real.log (d : ℝ) := Real.log_mul hC_pos.ne' hd_pos.ne'
        _ ≤ Real.log C + 2 * Real.sqrt (d : ℝ) := add_le_add_right hlog_d _
    calc Real.log (scaledInitialDiscrepancy d) / (d : ℝ)
        ≤ (Real.log C + 2 * Real.sqrt (d : ℝ)) / (d : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hd_pos.le
      _ = Real.log C / (d : ℝ) + 2 / Real.sqrt (d : ℝ) := by
          rw [add_div]
          congr 1
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
            Real.mul_self_sqrt hd_pos.le
          field_simp [hd_pos.ne', (Real.sqrt_pos.2 hd_pos).ne']
          linarith [hsq]

/-! ### Logarithmic Volume Sum $S_d$, Exponential Law, Moments, and Chernoff Bound -/

/-- The logarithmic box-volume sum $S_d(\boldsymbol{t}) = \sum_{j=1}^d (-\log t_j)$. -/
def logVolumeSum (d : ℕ) (t : Fin d → ℝ) : ℝ := ∑ j : Fin d, (-Real.log (t j))

theorem logVolumeSum_def (d : ℕ) (t : Fin d → ℝ) :
    logVolumeSum d t = ∑ j : Fin d, (-Real.log (t j)) := (rfl)

@[simp] theorem logVolumeSum_zero_dim (t : Fin 0 → ℝ) : logVolumeSum 0 t = 0 := by
  simp [logVolumeSum_def]

/-- Borel measurability of `logVolumeSum d` on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_logVolumeSum (d : ℕ) : Measurable (logVolumeSum d) := by
  rw [show logVolumeSum d = fun t : Fin d → ℝ ↦ ∑ j : Fin d, (-Real.log (t j)) from
    funext (logVolumeSum_def d)]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (Real.measurable_log.comp (measurable_pi_apply j)).neg

/-- Almost everywhere identity $S_d(\boldsymbol{t}) = -\log v_d(\boldsymbol{t})$ under
`volumeBiasedMeasure d`. -/
theorem ae_logVolumeSum_eq_neg_log_boxVolume (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, logVolumeSum d t = -Real.log (boxVolume d t) :=
  (ae_coord_pos_volumeBiasedMeasure d).mono fun t ht ↦ by
    rw [logVolumeSum_def, boxVolume_def, Real.log_prod fun j _ ↦ (ht j).1.ne',
      Finset.sum_neg_distrib]

/-- Almost everywhere exponential recovery $\exp(-S_d(\boldsymbol{t})) = v_d(\boldsymbol{t})$ under
`volumeBiasedMeasure d`. -/
theorem ae_exp_neg_logVolumeSum (d : ℕ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, Real.exp (-logVolumeSum d t) = boxVolume d t := by
  filter_upwards [ae_logVolumeSum_eq_neg_log_boxVolume d, ae_boxVolume_pos_volumeBiasedMeasure d]
    with t hlog hpos
  rw [hlog, neg_neg, Real.exp_log hpos]

/-- Rate-two exponential tail $\mu(\{t : -\log t > y\}) = \exp(-2 y)$ for every $y \ge 0$. -/
theorem biasedCoordMeasure_neg_log_gt {y : ℝ} (hy : 0 ≤ y) :
    biasedCoordMeasure {t : ℝ | y < -Real.log t} = ENNReal.ofReal (Real.exp (-2 * y)) := by
  set a : ℝ := Real.exp (-y)
  have ha_pos : 0 < a := Real.exp_pos (-y)
  have ha_le1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hae_set : ({t : ℝ | y < -Real.log t} : Set ℝ) =ᵐ[biasedCoordMeasure] Set.Ioo 0 a := by
    filter_upwards [ae_mem_Ioc_biasedCoordMeasure] with t ht
    change (y < -Real.log t) ↔ (0 < t ∧ t < a)
    simp only [ht.1, true_and, a]
    rw [lt_neg, Real.log_lt_iff_lt_exp ht.1]
  have hinter : Set.Ioo 0 a ∩ Set.Icc 0 1 = Set.Ioo 0 a :=
    Set.inter_eq_self_of_subset_left fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans ha_le1⟩
  rw [measure_congr hae_set, biasedCoordMeasure_def, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hinter]
  have hint : Integrable (fun t : ℝ ↦ 2 * t) (volume.restrict (Set.Ioo 0 a)) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
      (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 a), 0 ≤ 2 * t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by linarith [ht.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_const_mul, integral_id]
  congr 1
  calc 2 * ((a ^ 2 - 0 ^ 2) / 2) = a * a := by ring
    _ = Real.exp (-y) * Real.exp (-y) := rfl
    _ = Real.exp (-2 * y) := by rw [← Real.exp_add]; ring_nf

private lemma hasDerivAt_mul_log {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s) t⁻¹ t := Real.hasDerivAt_log ht
  exact ((hasDerivAt_id t).mul hlog).congr_deriv (by simp [ht])

private lemma integral_neg_log_biasedCoordMeasure :
    ∫ t : ℝ, (-Real.log t) ∂biasedCoordMeasure = 1 / 2 := by
  rw [integral_biasedCoordMeasure_eq_intervalIntegral]
  let F : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 - t * (t * Real.log t)
  have hF_cont : Continuous F := by
    have hml := Real.continuous_mul_log
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (2 * t * (-Real.log t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * (s * Real.log s))
        (1 * (t * Real.log t) + t * (Real.log t + 1)) t :=
      (hasDerivAt_id t).mul (hasDerivAt_mul_log ht.1.ne')
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * t * (-Real.log t)) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ -2 * (t * Real.log t)) :=
      continuous_const.mul Real.continuous_mul_log
    exact (hc.intervalIntegrable 0 1).congr fun t _ ↦ by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont.continuousOn
    hderiv hint]
  simp [F]

private lemma integrable_sq_neg_log_biasedCoordMeasure :
    Integrable (fun t : ℝ ↦ (-Real.log t) ^ 2) biasedCoordMeasure := by
  rw [integrable_biasedCoordMeasure_iff_intervalIntegrable]
  have hc : Continuous (fun t : ℝ ↦ 8 * (Real.sqrt t * Real.log (Real.sqrt t)) ^ 2) := by
    have h1 : Continuous (fun t : ℝ ↦ Real.sqrt t * Real.log (Real.sqrt t)) :=
      Real.continuous_mul_log.comp Real.continuous_sqrt
    exact continuous_const.mul (h1.pow 2)
  refine (hc.intervalIntegrable 0 1).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.log_sqrt ht.1.le, mul_pow, Real.sq_sqrt ht.1.le]
  ring

private lemma memLp_neg_log_biasedCoordMeasure :
    MemLp (fun t : ℝ ↦ -Real.log t) 2 biasedCoordMeasure :=
  (memLp_two_iff_integrable_sq (Real.measurable_log.neg.aestronglyMeasurable)).2
    integrable_sq_neg_log_biasedCoordMeasure

private lemma integral_sq_neg_log_biasedCoordMeasure :
    ∫ t : ℝ, (-Real.log t) ^ 2 ∂biasedCoordMeasure = 1 / 2 := by
  rw [integral_biasedCoordMeasure_eq_intervalIntegral]
  let G : ℝ → ℝ := fun t ↦ (t * Real.log t) ^ 2 - t * (t * Real.log t) + (1 / 2) * t ^ 2
  have hG_cont : Continuous G := by
    have hml := Real.continuous_mul_log
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (2 * t * (-Real.log t) ^ 2) t := by
    intro t ht
    have hml := hasDerivAt_mul_log ht.1.ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s * Real.log s) ^ 2)
        (2 * (t * Real.log t) ^ (2 - 1) * (Real.log t + 1)) t := hml.pow 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * (s * Real.log s))
        (1 * (t * Real.log t) + t * (Real.log t + 1)) t :=
      (hasDerivAt_id t).mul hml
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    exact ((hd1.sub hd2).add hd3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * t * (-Real.log t) ^ 2) volume 0 1 :=
    integrable_biasedCoordMeasure_iff_intervalIntegrable.1
      integrable_sq_neg_log_biasedCoordMeasure
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont.continuousOn
    hderiv hint]
  simp [G]

private lemma variance_neg_log_biasedCoordMeasure :
    ProbabilityTheory.variance (fun t : ℝ ↦ -Real.log t) biasedCoordMeasure = 1 / 4 := by
  rw [ProbabilityTheory.variance_eq_sub memLp_neg_log_biasedCoordMeasure]
  change (∫ t : ℝ, (-Real.log t) ^ 2 ∂biasedCoordMeasure) -
      (∫ t : ℝ, (-Real.log t) ∂biasedCoordMeasure) ^ 2 = 1 / 4
  rw [integral_sq_neg_log_biasedCoordMeasure, integral_neg_log_biasedCoordMeasure]
  norm_num

/-- `logVolumeSum d` belongs to $L_2(\nu_d)$ for every $d \in \mathbb{N}$. -/
theorem memLp_logVolumeSum (d : ℕ) :
    MemLp (logVolumeSum d) 2 (volumeBiasedMeasure d) := by
  rw [show logVolumeSum d = ∑ j : Fin d, fun t : Fin d → ℝ ↦ -Real.log (t j) by
    ext t; simp [logVolumeSum_def]]
  rw [volumeBiasedMeasure_def]
  exact memLp_finsetSum' Finset.univ fun j _ ↦
    memLp_neg_log_biasedCoordMeasure.comp_measurePreserving (measurePreserving_eval _ j)

/-- Integrability of `logVolumeSum d` under `volumeBiasedMeasure d`. -/
theorem integrable_logVolumeSum (d : ℕ) :
    Integrable (logVolumeSum d) (volumeBiasedMeasure d) :=
  (memLp_logVolumeSum d).integrable one_le_two

/-- First moment $\mathbb{E}_{\nu_d}[S_d] = d / 2$. -/
theorem integral_logVolumeSum (d : ℕ) :
    ∫ t, logVolumeSum d t ∂volumeBiasedMeasure d = (d : ℝ) / 2 := by
  have hint_coord : ∀ j : Fin d,
      Integrable (fun t : Fin d → ℝ ↦ -Real.log (t j)) (volumeBiasedMeasure d) := fun j ↦ by
    rw [volumeBiasedMeasure_def]
    exact integrable_comp_eval (μ := fun _ : Fin d ↦ biasedCoordMeasure)
      (memLp_neg_log_biasedCoordMeasure.integrable one_le_two)
  rw [show logVolumeSum d = fun t : Fin d → ℝ ↦ ∑ j : Fin d, (-Real.log (t j)) from
    funext (logVolumeSum_def d), integral_finsetSum Finset.univ fun j _ ↦ hint_coord j]
  have heval : ∀ j : Fin d,
      ∫ t : Fin d → ℝ, (-Real.log (t j)) ∂volumeBiasedMeasure d = 1 / 2 := fun j ↦ by
    rw [volumeBiasedMeasure_def,
      integral_comp_eval (μ := fun _ : Fin d ↦ biasedCoordMeasure)
        memLp_neg_log_biasedCoordMeasure.aestronglyMeasurable,
      integral_neg_log_biasedCoordMeasure]
  simp [heval, div_eq_mul_inv]

/-- Variance $\mathrm{Var}_{\nu_d}[S_d] = d / 4$. -/
theorem variance_logVolumeSum (d : ℕ) :
    ProbabilityTheory.variance (logVolumeSum d) (volumeBiasedMeasure d) = (d : ℝ) / 4 := by
  have heq : logVolumeSum d = ∑ j : Fin d, fun t : Fin d → ℝ ↦ -Real.log (t j) := by
    ext t; simp [logVolumeSum_def]
  rw [heq, volumeBiasedMeasure_def,
    ProbabilityTheory.variance_sum_pi fun _ ↦ memLp_neg_log_biasedCoordMeasure]
  simp [variance_neg_log_biasedCoordMeasure, div_eq_mul_inv]

/-- Integrability of $(S_d - d / 2)^2$ under `volumeBiasedMeasure d`. -/
theorem integrable_sq_sub_logVolumeSum (d : ℕ) :
    Integrable (fun t ↦ (logVolumeSum d t - (d : ℝ) / 2) ^ 2) (volumeBiasedMeasure d) :=
  ((memLp_logVolumeSum d).sub (memLp_const ((d : ℝ) / 2))).integrable_sq

/-- Centered second moment $\mathbb{E}_{\nu_d}[(S_d - d / 2)^2] = d / 4$. -/
theorem integral_sq_sub_logVolumeSum (d : ℕ) :
    ∫ t, (logVolumeSum d t - (d : ℝ) / 2) ^ 2 ∂volumeBiasedMeasure d = (d : ℝ) / 4 := by
  have hv := ProbabilityTheory.variance_eq_integral (μ := volumeBiasedMeasure d)
    (measurable_logVolumeSum d).aemeasurable
  rw [integral_logVolumeSum, variance_logVolumeSum] at hv
  exact hv.symm

/-- Integrability of $t \mapsto \exp(\lambda (-\log t))$ under `biasedCoordMeasure` for
$\lambda < 2$. -/
theorem integrable_exp_mul_neg_log_biasedCoordMeasure {lam : ℝ} (hlam : lam < 2) :
    Integrable (fun t : ℝ ↦ Real.exp (lam * (-Real.log t))) biasedCoordMeasure := by
  refine (integrable_rpow_biasedCoordMeasure (p := -lam) (by linarith)).congr ?_
  filter_upwards [ae_mem_Ioc_biasedCoordMeasure] with t ht
  rw [Real.rpow_def_of_pos ht.1]
  ring_nf

/-- Exponential moment generating function
$\mathbb{E}_\mu[\exp(\lambda (-\log T))] = \frac{2}{2 - \lambda}$ for every $\lambda < 2$. -/
theorem integral_exp_mul_neg_log_biasedCoordMeasure {lam : ℝ} (hlam : lam < 2) :
    ∫ t, Real.exp (lam * (-Real.log t)) ∂biasedCoordMeasure = 2 / (2 - lam) := by
  have hcongr : (fun t : ℝ ↦ Real.exp (lam * (-Real.log t))) =ᵐ[biasedCoordMeasure]
      fun t : ℝ ↦ t ^ (-lam) := by
    filter_upwards [ae_mem_Ioc_biasedCoordMeasure] with t ht
    rw [Real.rpow_def_of_pos ht.1]
    ring_nf
  rw [integral_congr_ae hcongr, integral_rpow_biasedCoordMeasure (by linarith)]
  ring

/-- Integrability of $\boldsymbol{t} \mapsto \exp(\lambda S_d(\boldsymbol{t}))$ under
`volumeBiasedMeasure d` for $\lambda < 2$. -/
theorem integrable_exp_mul_logVolumeSum {d : ℕ} {lam : ℝ} (hlam : lam < 2) :
    Integrable (fun t ↦ Real.exp (lam * logVolumeSum d t)) (volumeBiasedMeasure d) := by
  have hprod : (fun t : Fin d → ℝ ↦ Real.exp (lam * logVolumeSum d t)) =
      fun t : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (lam * (-Real.log (t j))) := by
    ext t
    rw [logVolumeSum_def, Finset.mul_sum, Real.exp_sum]
  rw [hprod, volumeBiasedMeasure_def]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_neg_log_biasedCoordMeasure hlam

/-- Product moment generating function
$\mathbb{E}_{\nu_d}[\exp(\lambda S_d)] = \left(\frac{2}{2 - \lambda}\right)^d$ for every
$\lambda < 2$. -/
theorem integral_exp_mul_logVolumeSum {d : ℕ} {lam : ℝ} (hlam : lam < 2) :
    ∫ t, Real.exp (lam * logVolumeSum d t) ∂volumeBiasedMeasure d = (2 / (2 - lam)) ^ d := by
  have hprod : (fun t : Fin d → ℝ ↦ Real.exp (lam * logVolumeSum d t)) =
      fun t : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (lam * (-Real.log (t j))) := by
    ext t
    rw [logVolumeSum_def, Finset.mul_sum, Real.exp_sum]
  rw [hprod, volumeBiasedMeasure_def,
    integral_fintype_prod_eq_pow (f := fun x : ℝ ↦ Real.exp (lam * (-Real.log x)))
      (μ := biasedCoordMeasure),
    Fintype.card_fin, integral_exp_mul_neg_log_biasedCoordMeasure hlam]

/-- Cramér–Chernoff closed upper-tail bound
$\nu_d(\{S_d \ge (1 / 2 + \delta) d\}) \le \exp(-(2\delta - \log(1 + 2\delta)) d)$ for every
$\delta > 0$ and $d \in \mathbb{N}$. -/
theorem volumeBiasedMeasure_logVolumeSum_ge_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (volumeBiasedMeasure d).real {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) ≤ logVolumeSum d t} ≤
      Real.exp (-(2 * δ - Real.log (1 + 2 * δ)) * (d : ℝ)) := by
  let lam : ℝ := 4 * δ / (1 + 2 * δ)
  have h12 : 0 < 1 + 2 * δ := by linarith
  have hlam_pos : 0 < lam := by positivity
  have h2sub : 2 - lam = 2 / (1 + 2 * δ) := by
    dsimp [lam]; field_simp [h12.ne']; ring
  have hlam_lt : lam < 2 := by
    have : 0 < 2 - lam := by rw [h2sub]; positivity
    linarith
  have hmgf_base : 2 / (2 - lam) = 1 + 2 * δ := by
    rw [h2sub]; field_simp [h12.ne']
  have hlam_mul : lam * ((1 / 2 + δ) * (d : ℝ)) = 2 * δ * (d : ℝ) := by
    dsimp [lam]; field_simp [h12.ne']; ring
  let E : Set (Fin d → ℝ) := {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) ≤ logVolumeSum d t}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (measurable_logVolumeSum d)
  have hpt : ∀ t : Fin d → ℝ,
      Set.indicator E (fun _ ↦ Real.exp (2 * δ * (d : ℝ))) t ≤
        Real.exp (lam * logVolumeSum d t) := fun t ↦ by
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht, ← hlam_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hlam_pos.le)
    · rw [Set.indicator_of_notMem ht]
      exact (Real.exp_pos _).le
  have hint_le := integral_mono ((integrable_const _).indicator hE_meas)
    (integrable_exp_mul_logVolumeSum hlam_lt) hpt
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
    integral_exp_mul_logVolumeSum hlam_lt, hmgf_base] at hint_le
  have hpow_exp : (1 + 2 * δ) ^ d = Real.exp ((d : ℝ) * Real.log (1 + 2 * δ)) := by
    rw [← Real.exp_log h12, ← Real.exp_nat_mul, Real.exp_log h12]
  rw [hpow_exp] at hint_le
  have hdiv := (le_div_iff₀ (Real.exp_pos (2 * δ * (d : ℝ)))).2 hint_le
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Cramér–Chernoff strict upper-tail bound
$\nu_d(\{S_d > (1 / 2 + \delta) d\}) \le \exp(-(2\delta - \log(1 + 2\delta)) d)$ for every
$\delta > 0$ and $d \in \mathbb{N}$. -/
theorem volumeBiasedMeasure_logVolumeSum_gt_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (volumeBiasedMeasure d).real {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) < logVolumeSum d t} ≤
      Real.exp (-(2 * δ - Real.log (1 + 2 * δ)) * (d : ℝ)) := by
  have hsub : {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) < logVolumeSum d t} ⊆
      {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) ≤ logVolumeSum d t} :=
    fun _ ht ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 ht))
  exact (measureReal_mono hsub).trans (volumeBiasedMeasure_logVolumeSum_ge_le hδ)

/-! ### Softplus Reduction and Initial Discrepancy Asymptotics -/

private lemma posPart_le_log_one_add_exp (x : ℝ) :
    max x 0 ≤ Real.log (1 + Real.exp x) := by
  refine max_le ?_ (Real.log_nonneg (by linarith [Real.exp_pos x]))
  calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
    _ ≤ Real.log (1 + Real.exp x) := Real.log_le_log (Real.exp_pos x) (by linarith)

private lemma log_one_add_exp_le_posPart_add_log_two (x : ℝ) :
    Real.log (1 + Real.exp x) ≤ max x 0 + Real.log 2 := by
  have h1 : 1 ≤ Real.exp (max x 0) := Real.one_le_exp (le_max_right x 0)
  have h2 : Real.exp x ≤ Real.exp (max x 0) := Real.exp_le_exp.2 (le_max_left x 0)
  calc Real.log (1 + Real.exp x)
      ≤ Real.log (Real.exp (max x 0) * 2) :=
        Real.log_le_log (by linarith [Real.exp_pos x]) (by linarith)
    _ = max x 0 + Real.log 2 := by
        rw [Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- Positive-part approximation
$\left|\frac{\alpha_d}{d} - \mathbb{E}_{\nu_d}\!\left[\left(\log 2 - \frac{S_d}{d} -
\frac{\log \alpha_d}{d}\right)_+\right]\right| \le \frac{\log 2}{d}$ for every $d \ge 1$. -/
theorem abs_scaledInitialDiscrepancy_div_sub_posPart_le {d : ℕ} (hd : 1 ≤ d) :
    |scaledInitialDiscrepancy d / (d : ℝ) -
      ∫ t, max (Real.log 2 - logVolumeSum d t / (d : ℝ) -
        Real.log (scaledInitialDiscrepancy d) / (d : ℝ)) 0 ∂volumeBiasedMeasure d| ≤
      Real.log 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  let q : (Fin d → ℝ) → ℝ :=
    fun t ↦ (d : ℝ) * Real.log 2 - logVolumeSum d t - Real.log (scaledInitialDiscrepancy d)
  have hq_div : ∀ t, q t / (d : ℝ) = Real.log 2 - logVolumeSum d t / (d : ℝ) -
      Real.log (scaledInitialDiscrepancy d) / (d : ℝ) := fun t ↦ by
    dsimp [q]
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hd_pos.ne']
  have hmax_div : ∀ t, max (q t) 0 / (d : ℝ) = max (q t / (d : ℝ)) 0 := fun t ↦ by
    rcases le_total (q t) 0 with hq0 | hq0
    · rw [max_eq_right hq0, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hq0 hd_pos.le)]
    · rw [max_eq_left hq0, max_eq_left (div_nonneg hq0 hd_pos.le)]
  have hae_softplus :
      (fun t ↦ Real.log (1 + (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d))
      =ᵐ[volumeBiasedMeasure d] fun t ↦ Real.log (1 + Real.exp (q t)) := by
    filter_upwards [ae_exp_neg_logVolumeSum d] with t hexp
    have h2pow : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
      rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_log two_pos]
    have harg : (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d = Real.exp (q t) := by
      calc (2 : ℝ) ^ d * boxVolume d t / scaledInitialDiscrepancy d
          = Real.exp ((d : ℝ) * Real.log 2) * Real.exp (-logVolumeSum d t) /
              Real.exp (Real.log (scaledInitialDiscrepancy d)) := by
              rw [h2pow, hexp, Real.exp_log (scaledInitialDiscrepancy_pos d)]
        _ = Real.exp (q t) := by
              rw [← Real.exp_add, ← Real.exp_sub]
              dsimp [q]
              ring_nf
    rw [harg]
  have hint_soft : Integrable (fun t ↦ Real.log (1 + Real.exp (q t))) (volumeBiasedMeasure d) :=
    (integrable_log_scaled_boxVolume d).congr hae_softplus
  have hint_pos : Integrable (fun t ↦ max (q t / (d : ℝ)) 0) (volumeBiasedMeasure d) := by
    have hq_int : Integrable (fun t ↦ q t / (d : ℝ)) (volumeBiasedMeasure d) :=
      (((integrable_const _).sub (integrable_logVolumeSum d)).sub (integrable_const _)).div_const _
    exact hq_int.sup (integrable_const 0)
  have had_eq : scaledInitialDiscrepancy d / (d : ℝ) =
      ∫ t, Real.log (1 + Real.exp (q t)) / (d : ℝ) ∂volumeBiasedMeasure d := by
    rw [scaledInitialDiscrepancy_eq_integral d, integral_congr_ae hae_softplus, ← integral_div]
  have hlow : ∫ t, max (q t / (d : ℝ)) 0 ∂volumeBiasedMeasure d ≤
      scaledInitialDiscrepancy d / (d : ℝ) := by
    rw [had_eq]
    refine integral_mono hint_pos (hint_soft.div_const _) fun t ↦ ?_
    dsimp only
    rw [← hmax_div t]
    exact div_le_div_of_nonneg_right (posPart_le_log_one_add_exp (q t)) hd_pos.le
  have hup : scaledInitialDiscrepancy d / (d : ℝ) ≤
      (∫ t, max (q t / (d : ℝ)) 0 ∂volumeBiasedMeasure d) + Real.log 2 / (d : ℝ) := by
    rw [had_eq]
    calc ∫ t, Real.log (1 + Real.exp (q t)) / (d : ℝ) ∂volumeBiasedMeasure d
        ≤ ∫ t, (max (q t / (d : ℝ)) 0 + Real.log 2 / (d : ℝ)) ∂volumeBiasedMeasure d := by
          refine integral_mono (hint_soft.div_const _) (hint_pos.add (integrable_const _))
            fun t ↦ ?_
          dsimp only
          have h := div_le_div_of_nonneg_right (log_one_add_exp_le_posPart_add_log_two (q t))
            hd_pos.le
          rwa [add_div, hmax_div t] at h
      _ = (∫ t, max (q t / (d : ℝ)) 0 ∂volumeBiasedMeasure d) + Real.log 2 / (d : ℝ) := by
          rw [integral_add hint_pos (integrable_const _), integral_const, probReal_univ, one_smul]
  simp_rw [← hq_div]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Explicit quantitative convergence bound
$\left|\frac{\alpha_d}{d} - c_0\right| \le \frac{\log 2}{d} + \frac{1}{2\sqrt{d}} +
\frac{|\log \alpha_d|}{d}$ for every $d \ge 1$. -/
theorem abs_scaledInitialDiscrepancy_div_sub_const_le {d : ℕ} (hd : 1 ≤ d) :
    |scaledInitialDiscrepancy d / (d : ℝ) - initialDiscrepancyConst| ≤
      Real.log 2 / (d : ℝ) + 1 / (2 * Real.sqrt (d : ℝ)) +
        |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
  let g : (Fin d → ℝ) → ℝ := fun t ↦
    Real.log 2 - logVolumeSum d t / (d : ℝ) - Real.log (scaledInitialDiscrepancy d) / (d : ℝ)
  have hg_int : Integrable g (volumeBiasedMeasure d) :=
    ((integrable_const _).sub ((integrable_logVolumeSum d).div_const _)).sub (integrable_const _)
  have hmax_int : Integrable (fun t ↦ max (g t) 0) (volumeBiasedMeasure d) :=
    hg_int.sup (integrable_const 0)
  have hc0_max : max initialDiscrepancyConst 0 = initialDiscrepancyConst :=
    max_eq_left initialDiscrepancyConst_pos.le
  have hdiff_int : Integrable (fun t ↦ |logVolumeSum d t / (d : ℝ) - 1 / 2|)
      (volumeBiasedMeasure d) :=
    (((integrable_logVolumeSum d).div_const _).sub (integrable_const _)).norm
  have hl1_bound : ∫ t, |logVolumeSum d t / (d : ℝ) - 1 / 2| ∂volumeBiasedMeasure d ≤
      1 / (2 * Real.sqrt (d : ℝ)) := by
    have hpt : ∀ t, |logVolumeSum d t - (d : ℝ) / 2| ≤
        (logVolumeSum d t - (d : ℝ) / 2) ^ 2 / Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) / 4 := by
      intro t
      set u : ℝ := logVolumeSum d t - (d : ℝ) / 2
      have hnn : 0 ≤ (|u| - Real.sqrt (d : ℝ) / 2) ^ 2 := sq_nonneg _
      have hexp : (|u| - Real.sqrt (d : ℝ) / 2) ^ 2 =
          u ^ 2 - Real.sqrt (d : ℝ) * |u| + (d : ℝ) / 4 := by
        calc (|u| - Real.sqrt (d : ℝ) / 2) ^ 2
            = |u| ^ 2 - Real.sqrt (d : ℝ) * |u| + (Real.sqrt (d : ℝ)) ^ 2 / 4 := by ring
          _ = u ^ 2 - Real.sqrt (d : ℝ) * |u| + (d : ℝ) / 4 := by
              rw [sq_abs, Real.sq_sqrt hd_pos.le]
      have hle : Real.sqrt (d : ℝ) * |u| ≤ u ^ 2 + (d : ℝ) / 4 := by linarith
      calc |u| ≤ (u ^ 2 + (d : ℝ) / 4) / Real.sqrt (d : ℝ) := (le_div_iff₀ hsq_pos).2 (by linarith)
        _ = u ^ 2 / Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) / 4 := by
            rw [add_div]
            congr 1
            have hsq := Real.mul_self_sqrt hd_pos.le
            field_simp [hsq_pos.ne']
            linarith
    have hint_u : Integrable (fun t ↦ |logVolumeSum d t - (d : ℝ) / 2|) (volumeBiasedMeasure d) :=
      ((integrable_logVolumeSum d).sub (integrable_const _)).norm
    have hint_rhs : Integrable
        (fun t ↦ (logVolumeSum d t - (d : ℝ) / 2) ^ 2 / Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) / 4)
        (volumeBiasedMeasure d) :=
      ((integrable_sq_sub_logVolumeSum d).div_const _).add (integrable_const _)
    have h1 := integral_mono hint_u hint_rhs hpt
    rw [integral_add ((integrable_sq_sub_logVolumeSum d).div_const _) (integrable_const _),
      integral_div, integral_sq_sub_logVolumeSum, integral_const, probReal_univ, one_smul] at h1
    have hrew : ∫ t, |logVolumeSum d t / (d : ℝ) - 1 / 2| ∂volumeBiasedMeasure d =
        (∫ t, |logVolumeSum d t - (d : ℝ) / 2| ∂volumeBiasedMeasure d) / (d : ℝ) := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hdiv : logVolumeSum d t / (d : ℝ) - 1 / 2 =
          (logVolumeSum d t - (d : ℝ) / 2) / (d : ℝ) := by field_simp [hd_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hd_pos]
    rw [hrew]
    refine (div_le_div_of_nonneg_right h1 hd_pos.le).trans_eq ?_
    have hsq := Real.mul_self_sqrt hd_pos.le
    field_simp [hd_pos.ne', hsq_pos.ne']
    linarith
  have hpos_diff : |(∫ t, max (g t) 0 ∂volumeBiasedMeasure d) - initialDiscrepancyConst| ≤
      1 / (2 * Real.sqrt (d : ℝ)) + |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ) := by
    have hconst : (∫ t, max (g t) 0 ∂volumeBiasedMeasure d) - initialDiscrepancyConst =
        ∫ t, (max (g t) 0 - max initialDiscrepancyConst 0) ∂volumeBiasedMeasure d := by
      rw [hc0_max, integral_sub hmax_int (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [hconst]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt_lip : ∀ t, |max (g t) 0 - max initialDiscrepancyConst 0| ≤
        |logVolumeSum d t / (d : ℝ) - 1 / 2| +
          |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ) := fun t ↦ by
      refine (abs_max_zero_sub_max_zero_le (g t) initialDiscrepancyConst).trans ?_
      have hsub : g t - initialDiscrepancyConst =
          -(logVolumeSum d t / (d : ℝ) - 1 / 2) -
            Real.log (scaledInitialDiscrepancy d) / (d : ℝ) := by
        dsimp [g]; rw [initialDiscrepancyConst_def]; ring
      rw [hsub]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_div, abs_of_pos hd_pos]
    have hsum_int : Integrable
        (fun t ↦ |logVolumeSum d t / (d : ℝ) - 1 / 2| +
          |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ))
        (volumeBiasedMeasure d) := hdiff_int.add (integrable_const _)
    refine (integral_mono (hmax_int.sub (integrable_const _)).norm hsum_int hpt_lip).trans ?_
    rw [integral_add hdiff_int (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith
  have hsoft := abs_scaledInitialDiscrepancy_div_sub_posPart_le hd
  calc |scaledInitialDiscrepancy d / (d : ℝ) - initialDiscrepancyConst|
      = |(scaledInitialDiscrepancy d / (d : ℝ) - ∫ t, max (g t) 0 ∂volumeBiasedMeasure d) +
          ((∫ t, max (g t) 0 ∂volumeBiasedMeasure d) - initialDiscrepancyConst)| := by ring_nf
    _ ≤ |scaledInitialDiscrepancy d / (d : ℝ) - ∫ t, max (g t) 0 ∂volumeBiasedMeasure d| +
          |(∫ t, max (g t) 0 ∂volumeBiasedMeasure d) - initialDiscrepancyConst| := abs_add_le _ _
    _ ≤ Real.log 2 / (d : ℝ) +
          (1 / (2 * Real.sqrt (d : ℝ)) + |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ)) :=
        add_le_add hsoft hpos_diff
    _ = Real.log 2 / (d : ℝ) + 1 / (2 * Real.sqrt (d : ℝ)) +
          |Real.log (scaledInitialDiscrepancy d)| / (d : ℝ) := by ring

/-- Scaled asymptotic limit $\lim_{d \to \infty} \alpha_d / d = \log 2 - 1 / 2$. -/
theorem tendsto_scaledInitialDiscrepancy_div_atTop :
    Tendsto (fun d : ℕ ↦ scaledInitialDiscrepancy d / (d : ℝ))
      atTop (𝓝 initialDiscrepancyConst) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun d : ℕ ↦
      Real.log 2 / (d : ℝ) + 1 / (2 * Real.sqrt (d : ℝ)) +
        |Real.log (scaledInitialDiscrepancy d) / (d : ℝ)|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 0 + |0| by simp]
    refine ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add ?_).add
      tendsto_log_scaledInitialDiscrepancy_div_atTop.abs
    exact tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
  exact abs_scaledInitialDiscrepancy_div_sub_const_le hd

/-- Asymptotic ratio limit
$\lim_{d \to \infty} \frac{\mathrm{disc}_\Phi(0, d)}{d / 2^d} = \log 2 - \frac{1}{2}$ for the
initial $L\log L$-Luxemburg discrepancy. -/
theorem tendsto_initialDiscrepancy_div_atTop :
    Tendsto (fun d : ℕ ↦ initialDiscrepancy d / ((d : ℝ) / (2 : ℝ) ^ d))
      atTop (𝓝 initialDiscrepancyConst) := by
  refine tendsto_scaledInitialDiscrepancy_div_atTop.congr fun d ↦ ?_
  rw [scaledInitialDiscrepancy_def, div_div_eq_mul_div, mul_comm]

/-- Asymptotic expansion
$\mathrm{disc}_\Phi(0, d) = \left(\log 2 - \frac{1}{2} + o(1)\right) \frac{d}{2^d}$ as
$d \to \infty$, stated in `Asymptotics.IsLittleO` form. -/
theorem isLittleO_initialDiscrepancy :
    (fun d : ℕ ↦ initialDiscrepancy d - initialDiscrepancyConst * ((d : ℝ) / (2 : ℝ) ^ d))
      =o[atTop] (fun d : ℕ ↦ (d : ℝ) / (2 : ℝ) ^ d) := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd hzero
    have hpos : 0 < (d : ℝ) / (2 : ℝ) ^ d :=
      div_pos (Nat.cast_pos.2 (by omega)) (pow_pos two_pos d)
    exact absurd hzero hpos.ne'
  · have htend : Tendsto
        (fun d : ℕ ↦ initialDiscrepancy d / ((d : ℝ) / (2 : ℝ) ^ d) - initialDiscrepancyConst)
        atTop (𝓝 0) := by
      simpa using tendsto_initialDiscrepancy_div_atTop.sub_const initialDiscrepancyConst
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hne : (d : ℝ) / (2 : ℝ) ^ d ≠ 0 :=
      (div_pos (Nat.cast_pos.2 (by omega)) (pow_pos two_pos d)).ne'
    rw [sub_div, mul_div_cancel_right₀ _ hne]

end Papers.arxiv_2610_21717
