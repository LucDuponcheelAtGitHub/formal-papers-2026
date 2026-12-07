module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nakamura, "The Privacy Subsidy: Kyle's
   $λ$ under Noise-Perturbed Order-Flow Observation", arXiv:2605.15746 (v5),
   https://arxiv.org/abs/2605.15746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Comparative Statics, Subsidy Asymptotics, and Numerical Evaluations

This module formalizes the closed-form equilibrium and welfare quantities, comparative statics,
low-privacy and high-privacy asymptotics, convexity/concavity inflection analysis, welfare
incidence calculus, and numerical appendix evaluations for Kyle's single-period market under
noise-perturbed order-flow observation, under standard Lean axioms.

## Main declarations

* Closed-form equilibrium parameters and welfare quantities: `eqLambda`, `eqBeta`,
  `eqInformedProfit`, `eqNoiseProfit`, `eqMMProfit`, `privacySubsidy`, and `inflectionThreshold`,
  together with `_def` lemmas, positivity, zero-noise limits, and the zero-sum welfare identity.
* Comparative statics: `hasDerivAt_eqLambda`, `deriv_eqLambda_neg`, `strictAntiOn_eqLambda`,
  `hasDerivAt_eqBeta`, `deriv_eqBeta_pos`, and `strictMonoOn_eqBeta`.
* Subsidy asymptotics and shape: `privacySubsidy_isBigO_zero`, `privacySubsidy_isBigO_nhdsWithin`,
  `privacySubsidy_isBigO_atTop`, `hasDerivAt_privacySubsidy`, `deriv_privacySubsidy_pos`,
  `strictMonoOn_privacySubsidy`, `hasDerivAt_deriv_privacySubsidy`,
  `deriv2_privacySubsidy_pos_of_lt`, `deriv2_privacySubsidy_eq_zero_iff`,
  `deriv2_privacySubsidy_neg_of_gt`, `strictConvexOn_privacySubsidy`, and
  `strictConcaveOn_privacySubsidy`.
* Welfare incidence calculus and asymptotics: `hasDerivAt_eqNoiseProfit`,
  `deriv_eqNoiseProfit_pos`, `strictMonoOn_eqNoiseProfit`, `hasDerivAt_eqInformedProfit`,
  `deriv_eqInformedProfit_pos`, `strictMonoOn_eqInformedProfit`, `deriv_privacySubsidy_eq_add`,
  `eqInformedProfit_sub_zero_isBigO_zero`, `eqNoiseProfit_sub_zero_isBigO_zero`,
  `eqInformedProfit_isBigO_atTop`, `tendsto_eqNoiseProfit_atTop`, and
  `tendsto_eqNoiseProfit_sub_zero_atTop`.
* Numerical appendix evaluations: `dimensionless_table_rows` and `btc_calibration_table_rows`.

## Source correspondence

* Closed-form equilibrium and welfare formulas: main equilibrium and welfare theorems.
* `strictAntiOn_eqLambda`, `strictMonoOn_eqBeta`, `eqLambda_mul_eqBeta`: comparative statics
  proposition.
* `privacySubsidy_isBigO_zero`, `privacySubsidy_isBigO_atTop`, `strictMonoOn_privacySubsidy`,
  `strictConvexOn_privacySubsidy`, `strictConcaveOn_privacySubsidy`: subsidy asymptotics and
  shape proposition.
* `deriv_eqNoiseProfit_pos`, `eqInformedProfit_sub_zero_isBigO_zero`,
  `eqNoiseProfit_sub_zero_isBigO_zero`, `eqInformedProfit_isBigO_atTop`,
  `tendsto_eqNoiseProfit_atTop`, `tendsto_eqNoiseProfit_sub_zero_atTop`: noise-trader benefit
  corollary and welfare incidence analysis.
* `dimensionless_table_rows`, `btc_calibration_table_rows`: numerical appendix tables and figure.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15746

open scoped Topology

/-! ## Closed-form equilibrium and welfare functions -/

/-- Closed-form equilibrium price-impact coefficient
$\lambda(\sigma_v, \sigma_u, \sigma_\varepsilon) =
\sigma_v / (2 \sqrt{\sigma_u^2 + \sigma_\varepsilon^2})$. -/
@[expose] def eqLambda (σv σu σε : ℝ) : ℝ :=
  σv / (2 * √(σu ^ 2 + σε ^ 2))

/-- Definitional unfolding lemma for `eqLambda`. -/
theorem eqLambda_def (σv σu σε : ℝ) :
    eqLambda σv σu σε = σv / (2 * √(σu ^ 2 + σε ^ 2)) :=
  rfl

/-- Closed-form equilibrium informed-trader strategy intensity
$\beta(\sigma_v, \sigma_u, \sigma_\varepsilon) = \sqrt{\sigma_u^2 + \sigma_\varepsilon^2} /
\sigma_v$. -/
@[expose] def eqBeta (σv σu σε : ℝ) : ℝ :=
  √(σu ^ 2 + σε ^ 2) / σv

/-- Definitional unfolding lemma for `eqBeta`. -/
theorem eqBeta_def (σv σu σε : ℝ) :
    eqBeta σv σu σε = √(σu ^ 2 + σε ^ 2) / σv :=
  rfl

/-- Closed-form equilibrium expected profit of the informed trader
$\pi_I = \frac{1}{2} \sigma_v \sqrt{\sigma_u^2 + \sigma_\varepsilon^2}$. -/
@[expose] def eqInformedProfit (σv σu σε : ℝ) : ℝ :=
  (1 / 2) * σv * √(σu ^ 2 + σε ^ 2)

/-- Definitional unfolding lemma for `eqInformedProfit`. -/
theorem eqInformedProfit_def (σv σu σε : ℝ) :
    eqInformedProfit σv σu σε = (1 / 2) * σv * √(σu ^ 2 + σε ^ 2) :=
  rfl

/-- Closed-form equilibrium expected profit of the noise traders
$\pi_N = -\sigma_v \sigma_u^2 / (2 \sqrt{\sigma_u^2 + \sigma_\varepsilon^2})$. -/
@[expose] def eqNoiseProfit (σv σu σε : ℝ) : ℝ :=
  -(σv * σu ^ 2) / (2 * √(σu ^ 2 + σε ^ 2))

/-- Definitional unfolding lemma for `eqNoiseProfit`. -/
theorem eqNoiseProfit_def (σv σu σε : ℝ) :
    eqNoiseProfit σv σu σε = -(σv * σu ^ 2) / (2 * √(σu ^ 2 + σε ^ 2)) :=
  rfl

/-- Closed-form equilibrium expected profit of the market maker
$\pi_M = -\sigma_v \sigma_\varepsilon^2 / (2 \sqrt{\sigma_u^2 + \sigma_\varepsilon^2})$. -/
@[expose] def eqMMProfit (σv σu σε : ℝ) : ℝ :=
  -(σv * σε ^ 2) / (2 * √(σu ^ 2 + σε ^ 2))

/-- Definitional unfolding lemma for `eqMMProfit`. -/
theorem eqMMProfit_def (σv σu σε : ℝ) :
    eqMMProfit σv σu σε = -(σv * σε ^ 2) / (2 * √(σu ^ 2 + σε ^ 2)) :=
  rfl

/-- The privacy subsidy $|\pi_M| = \sigma_v \sigma_\varepsilon^2 /
(2 \sqrt{\sigma_u^2 + \sigma_\varepsilon^2})$. -/
@[expose] def privacySubsidy (σv σu σε : ℝ) : ℝ :=
  (σv * σε ^ 2) / (2 * √(σu ^ 2 + σε ^ 2))

/-- Definitional unfolding lemma for `privacySubsidy`. -/
theorem privacySubsidy_def (σv σu σε : ℝ) :
    privacySubsidy σv σu σε = (σv * σε ^ 2) / (2 * √(σu ^ 2 + σε ^ 2)) :=
  rfl

/-- Inflection threshold $\sigma_\varepsilon^\star = \sqrt{2}\, \sigma_u$ separating the convex
low-privacy regime from the concave high-privacy regime. -/
@[expose] def inflectionThreshold (σu : ℝ) : ℝ :=
  √2 * σu

/-- Definitional unfolding lemma for `inflectionThreshold`. -/
theorem inflectionThreshold_def (σu : ℝ) :
    inflectionThreshold σu = √2 * σu :=
  rfl

private lemma sq_add_sq_pos {σu : ℝ} (hσu : 0 < σu) (s : ℝ) : 0 < σu ^ 2 + s ^ 2 := by
  positivity

private lemma sqrt_sq_add_sq_pos {σu : ℝ} (hσu : 0 < σu) (s : ℝ) : 0 < √(σu ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (sq_add_sq_pos hσu s)

private lemma sq_sqrt_sq_add_sq (σu s : ℝ) : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Positivity of the equilibrium price-impact coefficient `eqLambda`. -/
theorem eqLambda_pos {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    0 < eqLambda σv σu σε := by
  rw [eqLambda_def]
  have hr := sqrt_sq_add_sq_pos hσu σε
  positivity

/-- Positivity of the equilibrium informed-trader coefficient `eqBeta`. -/
theorem eqBeta_pos {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    0 < eqBeta σv σu σε := by
  rw [eqBeta_def]
  have hr := sqrt_sq_add_sq_pos hσu σε
  positivity

/-- Half-revealing identity `eqLambda * eqBeta = 1 / 2` under `σu ^ 2 + σε ^ 2 ≠ 0`. -/
theorem eqLambda_mul_eqBeta_of_ne_zero {σv σu σε : ℝ} (hσv : σv ≠ 0)
    (hsum : σu ^ 2 + σε ^ 2 ≠ 0) :
    eqLambda σv σu σε * eqBeta σv σu σε = 1 / 2 := by
  rw [eqLambda_def, eqBeta_def]
  have hpos : 0 < σu ^ 2 + σε ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
  have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

/-- Half-revealing identity `eqLambda * eqBeta = 1 / 2` for `σv ≠ 0` and `0 < σu`. -/
theorem eqLambda_mul_eqBeta {σv σu σε : ℝ} (hσv : σv ≠ 0) (hσu : 0 < σu) :
    eqLambda σv σu σε * eqBeta σv σu σε = 1 / 2 :=
  eqLambda_mul_eqBeta_of_ne_zero hσv (sq_add_sq_pos hσu σε).ne'

/-- Classical Kyle limit of `eqLambda` at `σε = 0`. -/
theorem eqLambda_zero {σv σu : ℝ} (hσu : 0 < σu) :
    eqLambda σv σu 0 = σv / (2 * σu) := by
  rw [eqLambda_def]
  simp [Real.sqrt_sq hσu.le]

/-- Classical Kyle limit of `eqBeta` at `σε = 0`. -/
theorem eqBeta_zero {σv σu : ℝ} (hσu : 0 < σu) :
    eqBeta σv σu 0 = σu / σv := by
  rw [eqBeta_def]
  simp [Real.sqrt_sq hσu.le]

/-- Classical Kyle limit of `eqInformedProfit` at `σε = 0`. -/
theorem eqInformedProfit_zero {σv σu : ℝ} (hσu : 0 < σu) :
    eqInformedProfit σv σu 0 = (1 / 2) * σv * σu := by
  rw [eqInformedProfit_def]
  simp [Real.sqrt_sq hσu.le]

/-- Classical Kyle limit of `eqNoiseProfit` at `σε = 0`. -/
theorem eqNoiseProfit_zero {σv σu : ℝ} (hσu : 0 < σu) :
    eqNoiseProfit σv σu 0 = -(σv * σu) / 2 := by
  rw [eqNoiseProfit_def]
  have hσu0 : σu ≠ 0 := hσu.ne'
  simp [Real.sqrt_sq hσu.le]
  field_simp

/-- Classical Kyle zero-profit limit of `eqMMProfit` at `σε = 0`. -/
theorem eqMMProfit_zero (σv σu : ℝ) : eqMMProfit σv σu 0 = 0 := by
  simp [eqMMProfit_def]

/-- Vanishing of `privacySubsidy` at `σε = 0`. -/
theorem privacySubsidy_zero (σv σu : ℝ) : privacySubsidy σv σu 0 = 0 := by
  simp [privacySubsidy_def]

/-- Nonnegativity of `privacySubsidy` when `0 ≤ σv`. -/
theorem privacySubsidy_nonneg {σv : ℝ} (hσv : 0 ≤ σv) (σu σε : ℝ) :
    0 ≤ privacySubsidy σv σu σε := by
  rw [privacySubsidy_def]
  positivity

/-- Positivity of `privacySubsidy` when `0 < σv`, `0 < σu`, and `σε ≠ 0`. -/
theorem privacySubsidy_pos {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hσε : σε ≠ 0) :
    0 < privacySubsidy σv σu σε := by
  rw [privacySubsidy_def]
  have hr := sqrt_sq_add_sq_pos hσu σε
  positivity

/-- The privacy subsidy vanishes if and only if `σε = 0`, for positive `σv` and `σu`. -/
theorem privacySubsidy_eq_zero_iff {σv σu σε : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    privacySubsidy σv σu σε = 0 ↔ σε = 0 := by
  rw [privacySubsidy_def]
  have hr : 2 * √(σu ^ 2 + σε ^ 2) ≠ 0 := (mul_pos two_pos (sqrt_sq_add_sq_pos hσu σε)).ne'
  simp [div_eq_zero_iff, hr, hσv.ne']

/-- The market maker's expected profit is the negative of the privacy subsidy. -/
theorem eqMMProfit_eq_neg_privacySubsidy (σv σu σε : ℝ) :
    eqMMProfit σv σu σε = -privacySubsidy σv σu σε := by
  rw [eqMMProfit_def, privacySubsidy_def, neg_div]

/-- Absolute value of `eqMMProfit` equals `privacySubsidy` when `0 ≤ σv`. -/
theorem abs_eqMMProfit_eq_privacySubsidy {σv : ℝ} (hσv : 0 ≤ σv) (σu σε : ℝ) :
    |eqMMProfit σv σu σε| = privacySubsidy σv σu σε := by
  rw [eqMMProfit_eq_neg_privacySubsidy, abs_neg, abs_of_nonneg (privacySubsidy_nonneg hσv σu σε)]

/-- Zero-sum welfare identity across the informed trader, noise traders, and market maker. -/
theorem eqInformedProfit_add_eqNoiseProfit_add_eqMMProfit (σv σu σε : ℝ) :
    eqInformedProfit σv σu σε + eqNoiseProfit σv σu σε + eqMMProfit σv σu σε = 0 := by
  rw [eqInformedProfit_def, eqNoiseProfit_def, eqMMProfit_def]
  by_cases hsum : σu ^ 2 + σε ^ 2 = 0
  · have hσu : σu = 0 := by nlinarith [sq_nonneg σu, sq_nonneg σε]
    have hσε : σε = 0 := by nlinarith [sq_nonneg σu, sq_nonneg σε]
    simp [hσu, hσε]
  · have hpos : 0 < σu ^ 2 + σε ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hr2 : √(σu ^ 2 + σε ^ 2) ^ 2 = σu ^ 2 + σε ^ 2 := sq_sqrt_sq_add_sq σu σε
    field_simp
    rw [hr2]
    ring

/-- The sum of informed-trader and noise-trader profits equals the privacy subsidy. -/
theorem eqInformedProfit_add_eqNoiseProfit (σv σu σε : ℝ) :
    eqInformedProfit σv σu σε + eqNoiseProfit σv σu σε = privacySubsidy σv σu σε := by
  have h := eqInformedProfit_add_eqNoiseProfit_add_eqMMProfit σv σu σε
  rw [eqMMProfit_eq_neg_privacySubsidy] at h
  linarith

/-- Expressing the privacy subsidy in terms of `eqLambda`. -/
theorem privacySubsidy_eq_eqLambda_mul_sq (σv σu σε : ℝ) :
    privacySubsidy σv σu σε = eqLambda σv σu σε * σε ^ 2 := by
  rw [privacySubsidy_def, eqLambda_def]
  ring

/-- Expressing noise-trader expected profit in terms of `eqLambda`. -/
theorem eqNoiseProfit_eq_neg_eqLambda_mul_sq (σv σu σε : ℝ) :
    eqNoiseProfit σv σu σε = -eqLambda σv σu σε * σu ^ 2 := by
  rw [eqNoiseProfit_def, eqLambda_def]
  ring

/-- Expressing informed-trader expected profit in terms of `eqBeta` for `σv ≠ 0`. -/
theorem eqInformedProfit_eq_half_eqBeta_mul_sq {σv : ℝ} (hσv : σv ≠ 0) (σu σε : ℝ) :
    eqInformedProfit σv σu σε = (1 / 2) * eqBeta σv σu σε * σv ^ 2 := by
  rw [eqInformedProfit_def, eqBeta_def]
  field_simp

/-- Scaling homogeneity of `privacySubsidy` under positive rescaling of `(σu, σε)`. -/
theorem privacySubsidy_scale {c : ℝ} (hc : 0 < c) (σv σu σε : ℝ) :
    privacySubsidy σv (c * σu) (c * σε) = c * privacySubsidy σv σu σε := by
  rw [privacySubsidy_def, privacySubsidy_def]
  have hsq : (c * σu) ^ 2 + (c * σε) ^ 2 = c ^ 2 * (σu ^ 2 + σε ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

/-! ## Comparative statics -/

private lemma hasDerivAt_sq_add_sq (σu s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ σu ^ 2 + x ^ 2) (2 * s) s := by
  have h : HasDerivAt (fun x : ℝ ↦ σu ^ 2 + x ^ 2) ((2 : ℕ) * s ^ (2 - 1)) s :=
    (hasDerivAt_pow 2 s).const_add (σu ^ 2)
  convert h using 1
  norm_num

private lemma hasDerivAt_sqrt_sq_add_sq {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(σu ^ 2 + x ^ 2)) (s / √(σu ^ 2 + s ^ 2)) s := by
  have h := (hasDerivAt_sq_add_sq σu s).sqrt (sq_add_sq_pos hσu s).ne'
  convert h using 1
  field_simp

/-- Derivative of `eqLambda σv σu` with respect to privacy noise `σε`. -/
theorem hasDerivAt_eqLambda (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (eqLambda σv σu) (-(σv * s) / (2 * √(σu ^ 2 + s ^ 2) ^ 3)) s := by
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * √(σu ^ 2 + x ^ 2))
      (2 * (s / √(σu ^ 2 + s ^ 2))) s :=
    (hasDerivAt_sqrt_sq_add_sq hσu s).const_mul 2
  have hdiv : HasDerivAt (fun x : ℝ ↦ σv / (2 * √(σu ^ 2 + x ^ 2)))
      ((0 * (2 * √(σu ^ 2 + s ^ 2)) - σv * (2 * (s / √(σu ^ 2 + s ^ 2)))) /
        (2 * √(σu ^ 2 + s ^ 2)) ^ 2) s :=
    (hasDerivAt_const s σv).fun_div hden (mul_ne_zero two_ne_zero hr)
  convert hdiv using 1
  · ext x
    rw [eqLambda_def]
  · field_simp
    ring

/-- The derivative of `eqLambda σv σu` is strictly negative for `s > 0`. -/
theorem deriv_eqLambda_neg {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hs : 0 < s) :
    deriv (eqLambda σv σu) s < 0 := by
  rw [(hasDerivAt_eqLambda σv hσu s).deriv]
  have hr := sqrt_sq_add_sq_pos hσu s
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hσv hs)) (by positivity)

/-- `eqLambda σv σu` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_eqLambda {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictAntiOn (eqLambda σv σu) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_eqLambda σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv_eqLambda_neg hσv hσu hs

/-- Derivative of `eqBeta σv σu` with respect to privacy noise `σε`. -/
theorem hasDerivAt_eqBeta {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (eqBeta σv σu) (s / (σv * √(σu ^ 2 + s ^ 2))) s := by
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have h := (hasDerivAt_sqrt_sq_add_sq hσu s).div_const σv
  convert h using 1
  · ext x
    rw [eqBeta_def]
  · field_simp

/-- The derivative of `eqBeta σv σu` is strictly positive for `s > 0`. -/
theorem deriv_eqBeta_pos {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hs : 0 < s) :
    0 < deriv (eqBeta σv σu) s := by
  rw [(hasDerivAt_eqBeta hσv hσu s).deriv]
  have hr := sqrt_sq_add_sq_pos hσu s
  positivity

/-- `eqBeta σv σu` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_eqBeta {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn (eqBeta σv σu) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_eqBeta hσv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv_eqBeta_pos hσv hσu hs

/-! ## Subsidy asymptotics and shape -/

private lemma privacySubsidy_sub_quad_eq (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2 =
      -(σv * s ^ 4) / (2 * σu * √(σu ^ 2 + s ^ 2) * (σu + √(σu ^ 2 + s ^ 2))) := by
  rw [privacySubsidy_def]
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have hle : σu ≤ √(σu ^ 2 + s ^ 2) := by
    calc σu = √(σu ^ 2) := (Real.sqrt_sq hσu.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hsum : σu + √(σu ^ 2 + s ^ 2) ≠ 0 := by linarith
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  have hσu0 : σu ≠ 0 := hσu.ne'
  field_simp
  calc σv * s ^ 2 * (σu - √(σu ^ 2 + s ^ 2)) * (σu + √(σu ^ 2 + s ^ 2))
      = σv * s ^ 2 * (σu ^ 2 - √(σu ^ 2 + s ^ 2) ^ 2) := by ring
    _ = σv * s ^ 2 * (σu ^ 2 - (σu ^ 2 + s ^ 2)) := by rw [hr2]
    _ = -(σv * s ^ 4) := by ring

/-- Low-privacy asymptotic expansion of `privacySubsidy` around `0`. -/
theorem privacySubsidy_isBigO_zero (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2) =O[𝓝 0] (fun s ↦ s ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (|σv| / (4 * σu ^ 3)) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [privacySubsidy_sub_quad_eq σv hσu s, Real.norm_eq_abs, Real.norm_eq_abs]
  have hle : σu ≤ √(σu ^ 2 + s ^ 2) := by
    calc σu = √(σu ^ 2) := (Real.sqrt_sq hσu.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hden_pos : 0 < 2 * σu * √(σu ^ 2 + s ^ 2) * (σu + √(σu ^ 2 + s ^ 2)) := by
    have hr := sqrt_sq_add_sq_pos hσu s
    positivity
  have hden_lb : 4 * σu ^ 3 ≤ 2 * σu * √(σu ^ 2 + s ^ 2) * (σu + √(σu ^ 2 + s ^ 2)) := by
    have h1 : 2 * σu ≤ σu + √(σu ^ 2 + s ^ 2) := by linarith
    have h2 : 2 * σu * σu ≤ 2 * σu * √(σu ^ 2 + s ^ 2) := by gcongr
    calc 4 * σu ^ 3 = (2 * σu * σu) * (2 * σu) := by ring
      _ ≤ (2 * σu * √(σu ^ 2 + s ^ 2)) * (σu + √(σu ^ 2 + s ^ 2)) := by gcongr
      _ = 2 * σu * √(σu ^ 2 + s ^ 2) * (σu + √(σu ^ 2 + s ^ 2)) := by ring
  rw [abs_div, abs_neg, abs_mul, abs_of_pos hden_pos]
  calc |σv| * |s ^ 4| / (2 * σu * √(σu ^ 2 + s ^ 2) * (σu + √(σu ^ 2 + s ^ 2)))
      ≤ |σv| * |s ^ 4| / (4 * σu ^ 3) := by gcongr
    _ = |σv| / (4 * σu ^ 3) * |s ^ 4| := by ring

/-- One-sided low-privacy asymptotic expansion of `privacySubsidy` as `σε ↓ 0`. -/
theorem privacySubsidy_isBigO_nhdsWithin (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2) =O[𝓝[≥] 0] (fun s ↦ s ^ 4) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.1 (privacySubsidy_isBigO_zero σv hσu)
  exact Asymptotics.IsBigO.of_bound c (hc.filter_mono nhdsWithin_le_nhds)

private lemma privacySubsidy_sub_lin_eq {σv σu s : ℝ} (hσu : 0 < σu) (hs : 0 < s) :
    privacySubsidy σv σu s - (1 / 2) * σv * s =
      -(σv * σu ^ 2 * s) / (2 * √(σu ^ 2 + s ^ 2) * (s + √(σu ^ 2 + s ^ 2))) := by
  rw [privacySubsidy_def]
  have hr : 0 < √(σu ^ 2 + s ^ 2) := sqrt_sq_add_sq_pos hσu s
  have hsum : s + √(σu ^ 2 + s ^ 2) ≠ 0 := by linarith
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  field_simp
  calc σv * (s - √(σu ^ 2 + s ^ 2)) * (s + √(σu ^ 2 + s ^ 2))
      = σv * (s ^ 2 - √(σu ^ 2 + s ^ 2) ^ 2) := by ring
    _ = σv * (s ^ 2 - (σu ^ 2 + s ^ 2)) := by rw [hr2]
    _ = -(σv * σu ^ 2) := by ring

/-- High-privacy asymptotic expansion of `privacySubsidy` as `σε → ∞`. -/
theorem privacySubsidy_isBigO_atTop (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ privacySubsidy σv σu s - (1 / 2) * σv * s) =O[Filter.atTop] (fun s ↦ s⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (|σv| * σu ^ 2 / 4) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [privacySubsidy_sub_lin_eq hσu hs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hle : s ≤ √(σu ^ 2 + s ^ 2) := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σu])
  have hr : 0 < √(σu ^ 2 + s ^ 2) := sqrt_sq_add_sq_pos hσu s
  have hden_pos : 0 < 2 * √(σu ^ 2 + s ^ 2) * (s + √(σu ^ 2 + s ^ 2)) := by positivity
  have hden_lb : 4 * s ^ 2 ≤ 2 * √(σu ^ 2 + s ^ 2) * (s + √(σu ^ 2 + s ^ 2)) := by
    have h1 : 2 * s ≤ s + √(σu ^ 2 + s ^ 2) := by linarith
    have h2 : 2 * s ≤ 2 * √(σu ^ 2 + s ^ 2) := by linarith
    calc 4 * s ^ 2 = (2 * s) * (2 * s) := by ring
      _ ≤ (2 * √(σu ^ 2 + s ^ 2)) * (s + √(σu ^ 2 + s ^ 2)) := by gcongr
      _ = 2 * √(σu ^ 2 + s ^ 2) * (s + √(σu ^ 2 + s ^ 2)) := by ring
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hσu), abs_of_pos hs,
    abs_of_pos hden_pos, abs_of_pos (inv_pos.2 hs)]
  calc |σv| * σu ^ 2 * s / (2 * √(σu ^ 2 + s ^ 2) * (s + √(σu ^ 2 + s ^ 2)))
      ≤ |σv| * σu ^ 2 * s / (4 * s ^ 2) := by gcongr
    _ = |σv| * σu ^ 2 / 4 * s⁻¹ := by
      have hs0 : s ≠ 0 := hs.ne'
      field_simp

/-- First derivative of `privacySubsidy σv σu` with respect to `σε`. -/
theorem hasDerivAt_privacySubsidy (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (privacySubsidy σv σu)
      (σv * s * (2 * σu ^ 2 + s ^ 2) / (2 * √(σu ^ 2 + s ^ 2) ^ 3)) s := by
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  have hnum : HasDerivAt (fun x : ℝ ↦ σv * x ^ 2) (σv * (2 * s)) s := by
    have h := (hasDerivAt_pow 2 s).const_mul σv
    convert h using 1
    norm_num
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * √(σu ^ 2 + x ^ 2))
      (2 * (s / √(σu ^ 2 + s ^ 2))) s :=
    (hasDerivAt_sqrt_sq_add_sq hσu s).const_mul 2
  have hdiv := hnum.fun_div hden (mul_ne_zero two_ne_zero hr)
  convert hdiv using 1
  · ext x
    rw [privacySubsidy_def]
  · field_simp
    calc σv * s * (2 * σu ^ 2 + s ^ 2)
        = σv * s * (2 * (σu ^ 2 + s ^ 2) - s ^ 2) := by ring
      _ = σv * s * (2 * √(σu ^ 2 + s ^ 2) ^ 2 - s ^ 2) := by rw [hr2]

/-- The first derivative of `privacySubsidy σv σu` is strictly positive for `s > 0`. -/
theorem deriv_privacySubsidy_pos {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hs : 0 < s) :
    0 < deriv (privacySubsidy σv σu) s := by
  rw [(hasDerivAt_privacySubsidy σv hσu s).deriv]
  have hr := sqrt_sq_add_sq_pos hσu s
  positivity

/-- `privacySubsidy σv σu` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_privacySubsidy {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn (privacySubsidy σv σu) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_privacySubsidy σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv_privacySubsidy_pos hσv hσu hs

/-- Second derivative of `privacySubsidy σv σu` expressed via `HasDerivAt` of its first
derivative. -/
theorem hasDerivAt_deriv_privacySubsidy (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (deriv (privacySubsidy σv σu))
      (σv * σu ^ 2 * (2 * σu ^ 2 - s ^ 2) / (2 * √(σu ^ 2 + s ^ 2) ^ 5)) s := by
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  have hnum : HasDerivAt (fun x : ℝ ↦ σv * x * (2 * σu ^ 2 + x ^ 2))
      (σv * (2 * σu ^ 2 + s ^ 2) + σv * s * (2 * s)) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ σv * x) (σv * 1) s := (hasDerivAt_id s).const_mul σv
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * σu ^ 2 + x ^ 2) (2 * s) s := by
      have h2' := (hasDerivAt_pow 2 s).const_add (2 * σu ^ 2)
      convert h2' using 1
      norm_num
    convert h1.fun_mul h2 using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * √(σu ^ 2 + x ^ 2) ^ 3)
      (2 * (3 * √(σu ^ 2 + s ^ 2) ^ 2 * (s / √(σu ^ 2 + s ^ 2)))) s :=
    ((hasDerivAt_sqrt_sq_add_sq hσu s).pow 3).const_mul 2
  have hdiv := hnum.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr))
  convert hdiv using 1
  · ext x
    exact (hasDerivAt_privacySubsidy σv hσu x).deriv
  · field_simp
    calc σv * σu ^ 2 * (σu ^ 2 * 2 - s ^ 2)
        = σv * ((σu ^ 2 + s ^ 2) * (2 * σu ^ 2 + 3 * s ^ 2) -
            3 * s ^ 2 * (2 * σu ^ 2 + s ^ 2)) := by ring
      _ = σv * (√(σu ^ 2 + s ^ 2) ^ 2 * (2 * σu ^ 2 + 3 * s ^ 2) -
            3 * s ^ 2 * (2 * σu ^ 2 + s ^ 2)) := by rw [hr2]
      _ = σv * (√(σu ^ 2 + s ^ 2) ^ 2 * (σu ^ 2 * 2 + s ^ 2 + 2 * s ^ 2) -
            s ^ 2 * (σu ^ 2 * 2 + s ^ 2) * 3) := by ring

/-- Closed-form formula for the second derivative `deriv^[2] (privacySubsidy σv σu) s`. -/
theorem deriv2_privacySubsidy_eq (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    deriv^[2] (privacySubsidy σv σu) s =
      σv * σu ^ 2 * (2 * σu ^ 2 - s ^ 2) / (2 * √(σu ^ 2 + s ^ 2) ^ 5) := by
  change deriv (deriv (privacySubsidy σv σu)) s = _
  exact (hasDerivAt_deriv_privacySubsidy σv hσu s).deriv

/-- On `[0, inflectionThreshold σu)`, the second derivative of `privacySubsidy` is strictly
positive. -/
theorem deriv2_privacySubsidy_pos_of_lt {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs₀ : 0 ≤ s) (hs : s < inflectionThreshold σu) :
    0 < deriv^[2] (privacySubsidy σv σu) s := by
  rw [deriv2_privacySubsidy_eq σv hσu s]
  have hinf : 0 < √2 * σu := by positivity
  have hsq : s ^ 2 < 2 * σu ^ 2 := by
    have hlt : s ^ 2 < (√2 * σu) ^ 2 := sq_lt_sq' (by linarith) hs
    have hrt : (√2 * σu) ^ 2 = 2 * σu ^ 2 := by
      calc (√2 * σu) ^ 2 = √2 ^ 2 * σu ^ 2 := by ring
        _ = 2 * σu ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    linarith
  have hr := sqrt_sq_add_sq_pos hσu s
  have hnum : 0 < σv * σu ^ 2 * (2 * σu ^ 2 - s ^ 2) := by
    have hdiff : 0 < 2 * σu ^ 2 - s ^ 2 := by linarith
    positivity
  exact div_pos hnum (by positivity)

/-- For `0 ≤ s`, the second derivative of `privacySubsidy` vanishes if and only if
`s = inflectionThreshold σu`. -/
theorem deriv2_privacySubsidy_eq_zero_iff {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 ≤ s) :
    deriv^[2] (privacySubsidy σv σu) s = 0 ↔ s = inflectionThreshold σu := by
  rw [deriv2_privacySubsidy_eq σv hσu s]
  have hden : 2 * √(σu ^ 2 + s ^ 2) ^ 5 ≠ 0 :=
    (mul_pos two_pos (pow_pos (sqrt_sq_add_sq_pos hσu s) 5)).ne'
  rw [div_eq_zero_iff, or_iff_left hden]
  have hcoeff : σv * σu ^ 2 ≠ 0 := (mul_pos hσv (sq_pos_of_pos hσu)).ne'
  rw [mul_eq_zero, or_iff_right hcoeff, sub_eq_zero, inflectionThreshold_def]
  have hrt : (√2 * σu) ^ 2 = 2 * σu ^ 2 := by
    calc (√2 * σu) ^ 2 = √2 ^ 2 * σu ^ 2 := by ring
      _ = 2 * σu ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  constructor
  · intro h
    have hsq : s ^ 2 = (√2 * σu) ^ 2 := by linarith
    have hnonneg : 0 ≤ √2 * σu := by positivity
    nlinarith
  · intro h
    subst h
    linarith

/-- For `inflectionThreshold σu < s`, the second derivative of `privacySubsidy` is strictly
negative. -/
theorem deriv2_privacySubsidy_neg_of_gt {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : inflectionThreshold σu < s) :
    deriv^[2] (privacySubsidy σv σu) s < 0 := by
  rw [deriv2_privacySubsidy_eq σv hσu s]
  have hinf : 0 ≤ √2 * σu := by positivity
  have hsq : 2 * σu ^ 2 < s ^ 2 := by
    have hlt : (√2 * σu) ^ 2 < s ^ 2 := by
      rw [inflectionThreshold_def] at hs
      exact sq_lt_sq' (by linarith) hs
    have hrt : (√2 * σu) ^ 2 = 2 * σu ^ 2 := by
      calc (√2 * σu) ^ 2 = √2 ^ 2 * σu ^ 2 := by ring
        _ = 2 * σu ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    linarith
  have hr := sqrt_sq_add_sq_pos hσu s
  have hnum : σv * σu ^ 2 * (2 * σu ^ 2 - s ^ 2) < 0 := by
    have hdiff : 2 * σu ^ 2 - s ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos hσv (sq_pos_of_pos hσu)) hdiff
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- `privacySubsidy σv σu` is strictly convex on `[0, inflectionThreshold σu]`. -/
theorem strictConvexOn_privacySubsidy {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictConvexOn ℝ (Set.Icc 0 (inflectionThreshold σu)) (privacySubsidy σv σu) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (inflectionThreshold σu)) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_privacySubsidy σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Icc] at hs
    exact deriv2_privacySubsidy_pos_of_lt hσv hσu hs.1.le hs.2

/-- `privacySubsidy σv σu` is strictly concave on `[inflectionThreshold σu, ∞)`. -/
theorem strictConcaveOn_privacySubsidy {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictConcaveOn ℝ (Set.Ici (inflectionThreshold σu)) (privacySubsidy σv σu) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (inflectionThreshold σu)) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_privacySubsidy σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv2_privacySubsidy_neg_of_gt hσv hσu hs

/-! ## Welfare incidence calculus and asymptotics -/

/-- Derivative of noise-trader expected profit `eqNoiseProfit σv σu` with respect to `σε`. -/
theorem hasDerivAt_eqNoiseProfit (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (eqNoiseProfit σv σu)
      (σv * σu ^ 2 * s / (2 * √(σu ^ 2 + s ^ 2) ^ 3)) s := by
  have h := (hasDerivAt_eqLambda σv hσu s).const_mul (-(σu ^ 2))
  convert h using 1
  · ext x
    rw [eqNoiseProfit_eq_neg_eqLambda_mul_sq]
    ring
  · ring

/-- The derivative of `eqNoiseProfit σv σu` is strictly positive for `s > 0`. -/
theorem deriv_eqNoiseProfit_pos {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hs : 0 < s) :
    0 < deriv (eqNoiseProfit σv σu) s := by
  rw [(hasDerivAt_eqNoiseProfit σv hσu s).deriv]
  have hr := sqrt_sq_add_sq_pos hσu s
  positivity

/-- Noise-trader expected profit `eqNoiseProfit σv σu` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_eqNoiseProfit {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn (eqNoiseProfit σv σu) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_eqNoiseProfit σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv_eqNoiseProfit_pos hσv hσu hs

/-- Derivative of informed-trader expected profit `eqInformedProfit σv σu` with respect to
`σε`. -/
theorem hasDerivAt_eqInformedProfit (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    HasDerivAt (eqInformedProfit σv σu) (σv * s / (2 * √(σu ^ 2 + s ^ 2))) s := by
  have h := (hasDerivAt_sqrt_sq_add_sq hσu s).const_mul ((1 / 2) * σv)
  convert h using 1
  · ext x
    rw [eqInformedProfit_def]
  · ring

/-- The derivative of `eqInformedProfit σv σu` is strictly positive for `s > 0`. -/
theorem deriv_eqInformedProfit_pos {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) (hs : 0 < s) :
    0 < deriv (eqInformedProfit σv σu) s := by
  rw [(hasDerivAt_eqInformedProfit σv hσu s).deriv]
  have hr := sqrt_sq_add_sq_pos hσu s
  positivity

/-- Informed-trader expected profit `eqInformedProfit σv σu` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_eqInformedProfit {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn (eqInformedProfit σv σu) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_eqInformedProfit σv hσu s).continuousAt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact deriv_eqInformedProfit_pos hσv hσu hs

/-- Marginal privacy subsidy equals the sum of marginal informed-trader and noise-trader gains. -/
theorem deriv_privacySubsidy_eq_add (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    deriv (privacySubsidy σv σu) s =
      deriv (eqInformedProfit σv σu) s + deriv (eqNoiseProfit σv σu) s := by
  rw [(hasDerivAt_privacySubsidy σv hσu s).deriv, (hasDerivAt_eqInformedProfit σv hσu s).deriv,
    (hasDerivAt_eqNoiseProfit σv hσu s).deriv]
  have hr : √(σu ^ 2 + s ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hσu s).ne'
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  field_simp
  calc σv * s * (2 * σu ^ 2 + s ^ 2)
      = σv * s * ((σu ^ 2 + s ^ 2) + σu ^ 2) := by ring
    _ = σv * s * (√(σu ^ 2 + s ^ 2) ^ 2 + σu ^ 2) := by rw [hr2]

private lemma eqInformedProfit_sub_zero_quad_eq (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) (s : ℝ) :
    eqInformedProfit σv σu s - eqInformedProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2 =
      -(σv * s ^ 4) / (4 * σu * (√(σu ^ 2 + s ^ 2) + σu) ^ 2) := by
  rw [eqInformedProfit_def, eqInformedProfit_zero hσu]
  have hle : σu ≤ √(σu ^ 2 + s ^ 2) := by
    calc σu = √(σu ^ 2) := (Real.sqrt_sq hσu.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hsum : √(σu ^ 2 + s ^ 2) + σu ≠ 0 := by linarith
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  have hσu0 : σu ≠ 0 := hσu.ne'
  field_simp
  calc σv * (σu * (√(σu ^ 2 + s ^ 2) - σu) * 4 - 2 * s ^ 2) * (√(σu ^ 2 + s ^ 2) + σu) ^ 2
      = σv * (4 * σu * (√(σu ^ 2 + s ^ 2) ^ 2 - σu ^ 2) * (√(σu ^ 2 + s ^ 2) + σu) -
          2 * s ^ 2 * (√(σu ^ 2 + s ^ 2) + σu) ^ 2) := by ring
    _ = σv * (4 * σu * (σu ^ 2 + s ^ 2 - σu ^ 2) * (√(σu ^ 2 + s ^ 2) + σu) -
          2 * s ^ 2 * (√(σu ^ 2 + s ^ 2) + σu) ^ 2) := by rw [hr2]
    _ = -2 * σv * s ^ 2 * (√(σu ^ 2 + s ^ 2) ^ 2 - σu ^ 2) := by ring
    _ = -2 * σv * s ^ 2 * (σu ^ 2 + s ^ 2 - σu ^ 2) := by rw [hr2]
    _ = -(2 * σv * s ^ 4) := by ring

/-- Leading-order quadratic expansion of the informed trader's incremental privacy gain near `0`. -/
theorem eqInformedProfit_sub_zero_isBigO_zero (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ eqInformedProfit σv σu s - eqInformedProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2)
      =O[𝓝 0] (fun s ↦ s ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (|σv| / (16 * σu ^ 3)) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [eqInformedProfit_sub_zero_quad_eq σv hσu s, Real.norm_eq_abs, Real.norm_eq_abs]
  have hle : σu ≤ √(σu ^ 2 + s ^ 2) := by
    calc σu = √(σu ^ 2) := (Real.sqrt_sq hσu.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hsum_lb : 2 * σu ≤ √(σu ^ 2 + s ^ 2) + σu := by linarith
  have hden_pos : 0 < 4 * σu * (√(σu ^ 2 + s ^ 2) + σu) ^ 2 := by positivity
  have hden_lb : 16 * σu ^ 3 ≤ 4 * σu * (√(σu ^ 2 + s ^ 2) + σu) ^ 2 := by
    have hsq : (2 * σu) ^ 2 ≤ (√(σu ^ 2 + s ^ 2) + σu) ^ 2 := by gcongr
    calc 16 * σu ^ 3 = (4 * σu) * (2 * σu) ^ 2 := by ring
      _ ≤ (4 * σu) * (√(σu ^ 2 + s ^ 2) + σu) ^ 2 := by gcongr
      _ = 4 * σu * (√(σu ^ 2 + s ^ 2) + σu) ^ 2 := by ring
  rw [abs_div, abs_neg, abs_mul, abs_of_pos hden_pos]
  calc |σv| * |s ^ 4| / (4 * σu * (√(σu ^ 2 + s ^ 2) + σu) ^ 2)
      ≤ |σv| * |s ^ 4| / (16 * σu ^ 3) := by gcongr
    _ = |σv| / (16 * σu ^ 3) * |s ^ 4| := by ring

/-- Leading-order quadratic expansion of the noise traders' incremental privacy gain near `0`. -/
theorem eqNoiseProfit_sub_zero_isBigO_zero (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ eqNoiseProfit σv σu s - eqNoiseProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2)
      =O[𝓝 0] (fun s ↦ s ^ 4) := by
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.1 (privacySubsidy_isBigO_zero σv hσu)
  obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.1 (eqInformedProfit_sub_zero_isBigO_zero σv hσu)
  refine Asymptotics.IsBigO.of_bound (c₁ + c₂) ?_
  filter_upwards [hc₁, hc₂] with s hs₁ hs₂
  have hsplit : eqNoiseProfit σv σu s - eqNoiseProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2 =
      (privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2) -
        (eqInformedProfit σv σu s - eqInformedProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2) := by
    have hsum := eqInformedProfit_add_eqNoiseProfit σv σu s
    have hsum0 := eqInformedProfit_add_eqNoiseProfit σv σu 0
    rw [privacySubsidy_zero] at hsum0
    have heq : eqNoiseProfit σv σu s - eqNoiseProfit σv σu 0 =
        privacySubsidy σv σu s - (eqInformedProfit σv σu s - eqInformedProfit σv σu 0) := by
      linarith
    rw [heq]
    have hσu0 : σu ≠ 0 := hσu.ne'
    field_simp
    ring
  rw [hsplit]
  calc ‖(privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2) -
          (eqInformedProfit σv σu s - eqInformedProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2)‖
      ≤ ‖privacySubsidy σv σu s - (σv / (2 * σu)) * s ^ 2‖ +
          ‖eqInformedProfit σv σu s - eqInformedProfit σv σu 0 - (σv / (4 * σu)) * s ^ 2‖ :=
        norm_sub_le _ _
    _ ≤ c₁ * ‖s ^ 4‖ + c₂ * ‖s ^ 4‖ := add_le_add hs₁ hs₂
    _ = (c₁ + c₂) * ‖s ^ 4‖ := by ring

private lemma eqInformedProfit_sub_lin_eq {σv σu s : ℝ} (hσu : 0 < σu) (hs : 0 < s) :
    eqInformedProfit σv σu s - (1 / 2) * σv * s =
      σv * σu ^ 2 / (2 * (√(σu ^ 2 + s ^ 2) + s)) := by
  rw [eqInformedProfit_def]
  have hr : 0 < √(σu ^ 2 + s ^ 2) := sqrt_sq_add_sq_pos hσu s
  have hsum : √(σu ^ 2 + s ^ 2) + s ≠ 0 := by linarith
  have hr2 : √(σu ^ 2 + s ^ 2) ^ 2 = σu ^ 2 + s ^ 2 := sq_sqrt_sq_add_sq σu s
  field_simp
  calc σv * (√(σu ^ 2 + s ^ 2) - s) * (√(σu ^ 2 + s ^ 2) + s)
      = σv * (√(σu ^ 2 + s ^ 2) ^ 2 - s ^ 2) := by ring
    _ = σv * (σu ^ 2 + s ^ 2 - s ^ 2) := by rw [hr2]
    _ = σv * σu ^ 2 := by ring

/-- High-privacy asymptotic expansion of `eqInformedProfit` as `σε → ∞`. -/
theorem eqInformedProfit_isBigO_atTop (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    (fun s ↦ eqInformedProfit σv σu s - (1 / 2) * σv * s) =O[Filter.atTop] (fun s ↦ s⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (|σv| * σu ^ 2 / 4) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [eqInformedProfit_sub_lin_eq hσu hs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hle : s ≤ √(σu ^ 2 + s ^ 2) := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σu])
  have hden_pos : 0 < 2 * (√(σu ^ 2 + s ^ 2) + s) := by linarith
  have hden_lb : 4 * s ≤ 2 * (√(σu ^ 2 + s ^ 2) + s) := by linarith
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσu), abs_of_pos hden_pos,
    abs_of_pos (inv_pos.2 hs)]
  calc |σv| * σu ^ 2 / (2 * (√(σu ^ 2 + s ^ 2) + s))
      ≤ |σv| * σu ^ 2 / (4 * s) := by gcongr
    _ = |σv| * σu ^ 2 / 4 * s⁻¹ := by
      have hs0 : s ≠ 0 := hs.ne'
      field_simp

/-- Ratio equivalence `eqInformedProfit σv σu s / ((1 / 2) * σv * s) → 1` as `σε → ∞`. -/
theorem tendsto_eqInformedProfit_div_atTop {σv σu : ℝ} (hσv : σv ≠ 0) (hσu : 0 < σu) :
    Filter.Tendsto (fun s ↦ eqInformedProfit σv σu s / ((1 / 2) * σv * s))
      Filter.atTop (𝓝 1) := by
  have hinv2 : Filter.Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * s⁻¹) Filter.atTop (𝓝 ((0 : ℝ) * 0)) :=
      tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr (fun s ↦ ?_)
    ring
  have h_err : Filter.Tendsto (fun s ↦ (eqInformedProfit σv σu s - (1 / 2) * σv * s) /
      ((1 / 2) * σv * s)) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun s : ℝ ↦ σu ^ 2 / 2 * (s ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
      have hmul : Filter.Tendsto (fun s : ℝ ↦ σu ^ 2 / 2 * (s ^ 2)⁻¹) Filter.atTop
          (𝓝 (σu ^ 2 / 2 * 0)) :=
        tendsto_const_nhds.mul hinv2
      rwa [mul_zero] at hmul
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    have hle : s ≤ √(σu ^ 2 + s ^ 2) := by
      calc s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
        _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σu])
    have hden_pos : 0 < √(σu ^ 2 + s ^ 2) + s := by linarith
    have hfrac : (eqInformedProfit σv σu s - (1 / 2) * σv * s) / ((1 / 2) * σv * s) =
        σu ^ 2 / (s * (√(σu ^ 2 + s ^ 2) + s)) := by
      rw [eqInformedProfit_sub_lin_eq hσu hs]
      field_simp
    rw [hfrac, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hσu),
      abs_of_pos (mul_pos hs hden_pos)]
    have hlb : 2 * s ^ 2 ≤ s * (√(σu ^ 2 + s ^ 2) + s) := by
      calc 2 * s ^ 2 = s * (s + s) := by ring
        _ ≤ s * (√(σu ^ 2 + s ^ 2) + s) := by gcongr
    calc σu ^ 2 / (s * (√(σu ^ 2 + s ^ 2) + s))
        ≤ σu ^ 2 / (2 * s ^ 2) := by gcongr
      _ = σu ^ 2 / 2 * (s ^ 2)⁻¹ := by ring
  have h1 := h_err.const_add (1 : ℝ)
  simp only [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  have hden0 : (1 / 2) * σv * s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hσv) hs.ne'
  field_simp
  ring

/-- In the high-privacy limit `σε → ∞`, the noise traders' expected loss vanishes. -/
theorem tendsto_eqNoiseProfit_atTop (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    Filter.Tendsto (eqNoiseProfit σv σu) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun s : ℝ ↦ |σv| * σu ^ 2 / 2 * s⁻¹) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun s : ℝ ↦ |σv| * σu ^ 2 / 2 * s⁻¹) Filter.atTop
        (𝓝 (|σv| * σu ^ 2 / 2 * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rwa [mul_zero] at hmul
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [eqNoiseProfit_def, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_pos (sq_pos_of_pos hσu), abs_of_pos (mul_pos two_pos (sqrt_sq_add_sq_pos hσu s))]
  have hle : s ≤ √(σu ^ 2 + s ^ 2) := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ √(σu ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σu])
  calc |σv| * σu ^ 2 / (2 * √(σu ^ 2 + s ^ 2))
      ≤ |σv| * σu ^ 2 / (2 * s) := by gcongr
    _ = |σv| * σu ^ 2 / 2 * s⁻¹ := by ring

/-- In the high-privacy limit `σε → ∞`, the noise traders' incremental gain over the no-privacy
baseline converges to `σv * σu / 2`. -/
theorem tendsto_eqNoiseProfit_sub_zero_atTop (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) :
    Filter.Tendsto (fun s ↦ eqNoiseProfit σv σu s - eqNoiseProfit σv σu 0)
      Filter.atTop (𝓝 (σv * σu / 2)) := by
  have h := (tendsto_eqNoiseProfit_atTop σv hσu).sub_const (eqNoiseProfit σv σu 0)
  have hlim : 0 - eqNoiseProfit σv σu 0 = σv * σu / 2 := by
    rw [eqNoiseProfit_zero hσu]
    ring
  rwa [hlim] at h

/-! ## Numerical appendix evaluations -/

private lemma abs_mul_sqrt_sub_lt {q n a eps : ℝ} (hq : 0 < q) (hlo : 0 ≤ a - eps)
    (heps : 0 < eps) (h1 : (a - eps) ^ 2 < q ^ 2 * n) (h2 : q ^ 2 * n < (a + eps) ^ 2) :
    |q * √n - a| < eps := by
  rw [abs_sub_lt_iff]
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hhi : 0 < a + eps := by linarith
  constructor
  · have hlt : √n < (a + eps) / q := by
      refine (Real.sqrt_lt' (by positivity)).2 ?_
      rw [div_pow, lt_div_iff₀ hq2]
      linarith
    have := (lt_div_iff₀' hq).1 hlt
    linarith
  · have hlt : (a - eps) / q < √n := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [div_pow, div_lt_iff₀ hq2]
      linarith
    have := (div_lt_iff₀' hq).1 hlt
    linarith

private lemma dimensionless_row_half :
    eqLambda 1 1 (1 / 2) = √5 / 5 ∧
    eqBeta 1 1 (1 / 2) = √5 / 2 ∧
    privacySubsidy 1 1 (1 / 2) = √5 / 20 ∧
    |eqLambda 1 1 (1 / 2) - 0.447| < 5 / 10000 ∧
    |eqBeta 1 1 (1 / 2) - 1.118| < 5 / 10000 ∧
    |privacySubsidy 1 1 (1 / 2) - 0.112| < 5 / 10000 := by
  have hsqrt : √((1 : ℝ) ^ 2 + (1 / 2) ^ 2) = √5 / 2 := by
    have h : (1 : ℝ) ^ 2 + (1 / 2) ^ 2 = 5 / 2 ^ 2 := by norm_num
    rw [h, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hl : eqLambda 1 1 (1 / 2) = (1 / 5) * √5 := by
    rw [eqLambda_def, hsqrt]
    have h5 : √(5 : ℝ) ≠ 0 := by positivity
    have h5sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h5sq]
  have hb : eqBeta 1 1 (1 / 2) = (1 / 2) * √5 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 (1 / 2) = (1 / 20) * √5 := by
    rw [privacySubsidy_def, hsqrt]
    have h5 : √(5 : ℝ) ≠ 0 := by positivity
    have h5sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h5sq]
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma dimensionless_row_one :
    eqLambda 1 1 1 = √2 / 4 ∧
    eqBeta 1 1 1 = √2 ∧
    privacySubsidy 1 1 1 = √2 / 4 ∧
    |eqLambda 1 1 1 - 0.354| < 5 / 10000 ∧
    |eqBeta 1 1 1 - 1.414| < 5 / 10000 ∧
    |privacySubsidy 1 1 1 - 0.354| < 5 / 10000 := by
  have hsqrt : √((1 : ℝ) ^ 2 + 1 ^ 2) = √2 := by norm_num
  have hl : eqLambda 1 1 1 = (1 / 4) * √2 := by
    rw [eqLambda_def, hsqrt]
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2sq]
    ring
  have hb : eqBeta 1 1 1 = 1 * √2 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 1 = (1 / 4) * √2 := by
    rw [privacySubsidy_def, hsqrt]
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2sq]
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma dimensionless_row_sqrt2 :
    eqLambda 1 1 √2 = √3 / 6 ∧
    eqBeta 1 1 √2 = √3 ∧
    privacySubsidy 1 1 √2 = √3 / 3 ∧
    |eqLambda 1 1 √2 - 0.289| < 5 / 10000 ∧
    |eqBeta 1 1 √2 - 1.732| < 5 / 10000 ∧
    |privacySubsidy 1 1 √2 - 0.577| < 5 / 10000 := by
  have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : √((1 : ℝ) ^ 2 + √2 ^ 2) = √3 := by
    rw [h2sq]
    norm_num
  have hl : eqLambda 1 1 √2 = (1 / 6) * √3 := by
    rw [eqLambda_def, hsqrt]
    have h3 : √(3 : ℝ) ≠ 0 := by positivity
    have h3sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h3sq]
    ring
  have hb : eqBeta 1 1 √2 = 1 * √3 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 √2 = (1 / 3) * √3 := by
    rw [privacySubsidy_def, hsqrt, h2sq]
    have h3 : √(3 : ℝ) ≠ 0 := by positivity
    have h3sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h3sq]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma dimensionless_row_two :
    eqLambda 1 1 2 = √5 / 10 ∧
    eqBeta 1 1 2 = √5 ∧
    privacySubsidy 1 1 2 = 2 * √5 / 5 ∧
    |eqLambda 1 1 2 - 0.224| < 5 / 10000 ∧
    |eqBeta 1 1 2 - 2.236| < 5 / 10000 ∧
    |privacySubsidy 1 1 2 - 0.894| < 5 / 10000 := by
  have hsqrt : √((1 : ℝ) ^ 2 + 2 ^ 2) = √5 := by norm_num
  have hl : eqLambda 1 1 2 = (1 / 10) * √5 := by
    rw [eqLambda_def, hsqrt]
    have h5 : √(5 : ℝ) ≠ 0 := by positivity
    have h5sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h5sq]
    ring
  have hb : eqBeta 1 1 2 = 1 * √5 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 2 = (2 / 5) * √5 := by
    rw [privacySubsidy_def, hsqrt]
    have h5 : √(5 : ℝ) ≠ 0 := by positivity
    have h5sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h5sq]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma dimensionless_row_three :
    eqLambda 1 1 3 = √10 / 20 ∧
    eqBeta 1 1 3 = √10 ∧
    privacySubsidy 1 1 3 = 9 * √10 / 20 ∧
    |eqLambda 1 1 3 - 0.158| < 5 / 10000 ∧
    |eqBeta 1 1 3 - 3.162| < 5 / 10000 ∧
    |privacySubsidy 1 1 3 - 1.423| < 5 / 10000 := by
  have hsqrt : √((1 : ℝ) ^ 2 + 3 ^ 2) = √10 := by norm_num
  have hl : eqLambda 1 1 3 = (1 / 20) * √10 := by
    rw [eqLambda_def, hsqrt]
    have h10 : √(10 : ℝ) ≠ 0 := by positivity
    have h10sq : √(10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h10sq]
    ring
  have hb : eqBeta 1 1 3 = 1 * √10 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 3 = (9 / 20) * √10 := by
    rw [privacySubsidy_def, hsqrt]
    have h10 : √(10 : ℝ) ≠ 0 := by positivity
    have h10sq : √(10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h10sq]
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma dimensionless_row_five :
    eqLambda 1 1 5 = √26 / 52 ∧
    eqBeta 1 1 5 = √26 ∧
    privacySubsidy 1 1 5 = 25 * √26 / 52 ∧
    |eqLambda 1 1 5 - 0.098| < 5 / 10000 ∧
    |eqBeta 1 1 5 - 5.099| < 5 / 10000 ∧
    |privacySubsidy 1 1 5 - 2.451| < 5 / 10000 := by
  have hsqrt : √((1 : ℝ) ^ 2 + 5 ^ 2) = √26 := by norm_num
  have hl : eqLambda 1 1 5 = (1 / 52) * √26 := by
    rw [eqLambda_def, hsqrt]
    have h26 : √(26 : ℝ) ≠ 0 := by positivity
    have h26sq : √(26 : ℝ) ^ 2 = 26 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h26sq]
    ring
  have hb : eqBeta 1 1 5 = 1 * √26 := by
    rw [eqBeta_def, hsqrt]
    ring
  have hp : privacySubsidy 1 1 5 = (25 / 52) * √26 := by
    rw [privacySubsidy_def, hsqrt]
    have h26 : √(26 : ℝ) ≠ 0 := by positivity
    have h26sq : √(26 : ℝ) ^ 2 = 26 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h26sq]
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hl]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hb]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hp]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact closed forms and three-decimal numerical bounds for all seven rows of the dimensionless
appendix table (`σv = 1`, `σu = 1`), together with the inflection-point bounds. -/
theorem dimensionless_table_rows :
    (eqLambda 1 1 0 = 1 / 2 ∧ eqBeta 1 1 0 = 1 ∧ privacySubsidy 1 1 0 = 0) ∧
    (eqLambda 1 1 (1 / 2) = √5 / 5 ∧ eqBeta 1 1 (1 / 2) = √5 / 2 ∧
      privacySubsidy 1 1 (1 / 2) = √5 / 20 ∧
      |eqLambda 1 1 (1 / 2) - 0.447| < 5 / 10000 ∧
      |eqBeta 1 1 (1 / 2) - 1.118| < 5 / 10000 ∧
      |privacySubsidy 1 1 (1 / 2) - 0.112| < 5 / 10000) ∧
    (eqLambda 1 1 1 = √2 / 4 ∧ eqBeta 1 1 1 = √2 ∧
      privacySubsidy 1 1 1 = √2 / 4 ∧
      |eqLambda 1 1 1 - 0.354| < 5 / 10000 ∧
      |eqBeta 1 1 1 - 1.414| < 5 / 10000 ∧
      |privacySubsidy 1 1 1 - 0.354| < 5 / 10000) ∧
    (eqLambda 1 1 √2 = √3 / 6 ∧ eqBeta 1 1 √2 = √3 ∧
      privacySubsidy 1 1 √2 = √3 / 3 ∧
      |eqLambda 1 1 √2 - 0.289| < 5 / 10000 ∧
      |eqBeta 1 1 √2 - 1.732| < 5 / 10000 ∧
      |privacySubsidy 1 1 √2 - 0.577| < 5 / 10000) ∧
    (eqLambda 1 1 2 = √5 / 10 ∧ eqBeta 1 1 2 = √5 ∧
      privacySubsidy 1 1 2 = 2 * √5 / 5 ∧
      |eqLambda 1 1 2 - 0.224| < 5 / 10000 ∧
      |eqBeta 1 1 2 - 2.236| < 5 / 10000 ∧
      |privacySubsidy 1 1 2 - 0.894| < 5 / 10000) ∧
    (eqLambda 1 1 3 = √10 / 20 ∧ eqBeta 1 1 3 = √10 ∧
      privacySubsidy 1 1 3 = 9 * √10 / 20 ∧
      |eqLambda 1 1 3 - 0.158| < 5 / 10000 ∧
      |eqBeta 1 1 3 - 3.162| < 5 / 10000 ∧
      |privacySubsidy 1 1 3 - 1.423| < 5 / 10000) ∧
    (eqLambda 1 1 5 = √26 / 52 ∧ eqBeta 1 1 5 = √26 ∧
      privacySubsidy 1 1 5 = 25 * √26 / 52 ∧
      |eqLambda 1 1 5 - 0.098| < 5 / 10000 ∧
      |eqBeta 1 1 5 - 5.099| < 5 / 10000 ∧
      |privacySubsidy 1 1 5 - 2.451| < 5 / 10000) ∧
    (1.414 < inflectionThreshold 1 ∧ inflectionThreshold 1 < 1.415) ∧
    (0.577 < privacySubsidy 1 1 (inflectionThreshold 1) ∧
      privacySubsidy 1 1 (inflectionThreshold 1) < 0.578) := by
  refine ⟨⟨?_, ?_, ?_⟩, dimensionless_row_half, dimensionless_row_one,
    dimensionless_row_sqrt2, dimensionless_row_two, dimensionless_row_three,
    dimensionless_row_five, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [eqLambda_zero zero_lt_one]
  · simp [eqBeta_zero zero_lt_one]
  · exact privacySubsidy_zero 1 1
  · rw [inflectionThreshold_def, mul_one]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [inflectionThreshold_def, mul_one]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · rw [inflectionThreshold_def, mul_one, dimensionless_row_sqrt2.2.2.1]
    have h := Real.lt_sqrt_of_sq_lt (x := (3 : ℝ) * 0.577) (y := 3) (by norm_num)
    linarith
  · rw [inflectionThreshold_def, mul_one, dimensionless_row_sqrt2.2.2.1]
    have h := (Real.sqrt_lt' (x := 3) (y := (3 : ℝ) * 0.578) (by norm_num)).2 (by norm_num)
    linarith

/-- Exact closed forms and calibrated USD/day and normalized-fraction bounds for the BTC/USDT
appendix table (`σv = 3000`, `σu = 1000`), including the `$1,000,000` break-even comparison at
`σε = σu`. -/
theorem btc_calibration_table_rows :
    (privacySubsidy 3000 1000 100 = 150000 * √101 / 101 ∧
      |privacySubsidy 3000 1000 100 - 15000| < 500 ∧
      |privacySubsidy 3000 1000 100 / (3000 * 1000) - 0.005| < 5 / 100000) ∧
    (privacySubsidy 3000 1000 500 = 150000 * √5 ∧
      |privacySubsidy 3000 1000 500 - 335000| < 500 ∧
      |privacySubsidy 3000 1000 500 / (3000 * 1000) - 0.112| < 5 / 10000) ∧
    (privacySubsidy 3000 1000 1000 = 750000 * √2 ∧
      |privacySubsidy 3000 1000 1000 - 1060000| < 5000 ∧
      |privacySubsidy 3000 1000 1000 / (3000 * 1000) - 0.354| < 5 / 10000 ∧
      1000000 < privacySubsidy 3000 1000 1000) ∧
    (privacySubsidy 3000 1000 (√2 * 1000) = 1000000 * √3 ∧
      |privacySubsidy 3000 1000 (√2 * 1000) - 1730000| < 5000 ∧
      |privacySubsidy 3000 1000 (√2 * 1000) / (3000 * 1000) - 0.577| < 5 / 10000) ∧
    (privacySubsidy 3000 1000 2000 = 1200000 * √5 ∧
      |privacySubsidy 3000 1000 2000 - 2680000| < 5000 ∧
      |privacySubsidy 3000 1000 2000 / (3000 * 1000) - 0.894| < 5 / 10000) := by
  have hscale : ∀ k : ℝ, privacySubsidy 3000 1000 (k * 1000) = 3000000 * privacySubsidy 1 1 k := by
    intro k
    have h1 : privacySubsidy 3000 1000 (k * 1000) = 1000 * privacySubsidy 3000 1 k := by
      simpa [mul_comm] using privacySubsidy_scale (by norm_num : (0 : ℝ) < 1000) 3000 1 k
    rw [h1, privacySubsidy_def, privacySubsidy_def]
    ring
  have h100 : privacySubsidy 3000 1000 100 = (150000 / 101) * √101 := by
    rw [privacySubsidy_def]
    have hsq : √((1000 : ℝ) ^ 2 + 100 ^ 2) = 100 * √101 := by
      have h : (1000 : ℝ) ^ 2 + 100 ^ 2 = 100 ^ 2 * 101 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have h101 : √(101 : ℝ) ≠ 0 := by positivity
    have h101sq : √(101 : ℝ) ^ 2 = 101 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h101sq]
    ring
  have h500 : privacySubsidy 3000 1000 500 = 150000 * √5 := by
    have h := hscale (1 / 2)
    norm_num at h
    rw [h, dimensionless_row_half.2.2.1]
    ring
  have h1000 : privacySubsidy 3000 1000 1000 = 750000 * √2 := by
    have h := hscale 1
    norm_num at h
    rw [h, dimensionless_row_one.2.2.1]
    ring
  have hsqrt2 : privacySubsidy 3000 1000 (√2 * 1000) = 1000000 * √3 := by
    rw [hscale √2, dimensionless_row_sqrt2.2.2.1]
    ring
  have h2000 : privacySubsidy 3000 1000 2000 = 1200000 * √5 := by
    have h := hscale 2
    norm_num at h
    rw [h, dimensionless_row_two.2.2.1]
    ring
  refine ⟨⟨by linarith, ?_, ?_⟩, ⟨h500, ?_, ?_⟩, ⟨h1000, ?_, ?_, ?_⟩,
    ⟨hsqrt2, ?_, ?_⟩, ⟨h2000, ?_, ?_⟩⟩
  · rw [h100]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h100]
    have hfrac : (150000 / 101) * √101 / (3000 * 1000) = (1 / 2020) * √101 := by ring
    rw [hfrac]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h500]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h500]
    have hfrac : 150000 * √5 / (3000 * 1000) = (1 / 20) * √5 := by ring
    rw [hfrac]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h1000]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h1000]
    have hfrac : 750000 * √2 / (3000 * 1000) = (1 / 4) * √2 := by ring
    rw [hfrac]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h1000]
    have h := Real.lt_sqrt_of_sq_lt (x := (4 : ℝ) / 3) (y := 2) (by norm_num)
    linarith
  · rw [hsqrt2]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hsqrt2]
    have hfrac : 1000000 * √3 / (3000 * 1000) = (1 / 3) * √3 := by ring
    rw [hfrac]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h2000]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [h2000]
    have hfrac : 1200000 * √5 / (3000 * 1000) = (2 / 5) * √5 := by ring
    rw [hfrac]
    exact abs_mul_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2605_15746

end
