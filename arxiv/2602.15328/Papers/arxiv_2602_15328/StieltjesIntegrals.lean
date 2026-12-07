module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Papers.arxiv_2602_15328.GaussianConvolution

/-!
# Generalized Stieltjes Integrals for Exponential and Beta-Prime Mixtures

Defines the order-`1/2` generalized Stieltjes transform `genStieltjesHalf F r = ∫ w > 0,
(√(r + w))⁻¹ dF(w)`, proves its complete monotonicity on `[0, ∞)` after any positive shift `r ↦
a + r` (`a > 0`), and evaluates its closed forms for the exponential and scaled Beta-prime
`(1/2, 1/2)` mixing measures.

## Main declarations

* `genStieltjesHalf`, `genStieltjesHalf_def`, `integrable_genStieltjesHalf`,
  `isContinuousCompletelyMonotoneOnIoi_genStieltjesHalf_add`: order-`1/2` generalized Stieltjes
  transform and its Laplace-representation complete monotonicity on `[0, ∞)`.
* `integrableOn_Ioi_inv_sqrt_add_mul_exp`, `integral_Ioi_inv_sqrt_add_mul_exp`:
  exponential-mixture Stieltjes integral in terms of `TauCeti.Real.erfc`.
* `hypergHalfAnalytic`, `hypergHalfAnalytic_def`, `integrableOn_hypergHalfAnalytic`,
  `hypergHalfAnalytic_zero`, `hypergHalfAnalytic_eq_ordinaryHypergeometric`: Euler-integral
  analytic continuation of `₂F₁(1, 1/2; 3/2; ·)` to `(-∞, 1)`.
* `integrableOn_Ioi_sqrt_div_pi_mul_inv_add`, `integral_Ioi_sqrt_div_pi_mul_inv_add_eq_one`,
  `betaPrimePDFReal_one_half_scaled`, `integrableOn_Ioi_inv_sqrt_add_mul_betaPrime`,
  `integral_Ioi_inv_sqrt_add_mul_betaPrime`, `integral_inv_sqrt_add_betaPrimeMeasure`:
  scaled Beta-prime `(1/2, 1/2)` probability measure normalization and Stieltjes integral.

## Source correspondence

Section 3.2 (`\label{stieltjes}`, lines 356–402) of Alfredo
Alegría, *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

See `README.md#formalization-notes` for the missing `d_R(s, t)` denominator factor in the
printed closed-form expressions of Examples 2–3 and the domain extension `z ≤ -1` of `₂F₁`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-- The exponential-mixture Stieltjes integrand is integrable on `(0, ∞)` for `η > 0`, `r > 0`. -/
theorem integrableOn_Ioi_inv_sqrt_add_mul_exp {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    IntegrableOn (fun w : ℝ ↦ (Real.sqrt (r + w))⁻¹ * (η⁻¹ * Real.exp (-w / η))) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun w : ℝ ↦ (Real.sqrt r)⁻¹ * (η⁻¹ * Real.exp (-(η⁻¹ * w))))
      (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun w : ℝ ↦ (Real.sqrt r)⁻¹ * (η⁻¹ * Real.exp (-η⁻¹ * w)))
        (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -η⁻¹) (by simp [hη]) 0).const_mul η⁻¹).const_mul _
    exact IntegrableOn.congr_fun h0 (fun w _ ↦ by rw [neg_mul]) measurableSet_Ioi
  refine hexp.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  rw [Real.norm_of_nonneg (by positivity), show -w / η = -(η⁻¹ * w) by ring]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (by linarith))) (by positivity)

/-- Exponential-mixture Stieltjes integral: for `η > 0` and `r > 0`,
`∫ w in (0, ∞), (√(r + w))⁻¹ * (η⁻¹ * exp (-w / η)) = √(π / η) * exp (r / η) * erfc (√(r / η))`. -/
theorem integral_Ioi_inv_sqrt_add_mul_exp {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∫ w in Set.Ioi (0 : ℝ), (Real.sqrt (r + w))⁻¹ * (η⁻¹ * Real.exp (-w / η)) =
      Real.sqrt (Real.pi / η) * Real.exp (r / η) * TauCeti.Real.erfc (Real.sqrt (r / η)) := by
  let a : ℝ := Real.sqrt (r / η)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hr hη)
  let φ : ℝ → ℝ := fun t ↦ η * t ^ 2 - r
  have himg : φ '' Set.Ioi a = Set.Ioi (0 : ℝ) := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hsq : r / η < t ^ 2 := by
        simpa [a, Real.sq_sqrt (div_pos hr hη).le] using sq_lt_sq' (by linarith) ht
      have := mul_lt_mul_of_pos_left hsq hη; rw [mul_div_cancel₀ _ hη.ne'] at this; linarith
    · intro hw
      refine ⟨Real.sqrt ((r + w) / η),
        Real.sqrt_lt_sqrt (div_nonneg hr.le hη.le) (div_lt_div_of_pos_right (by linarith) hη), ?_⟩
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hη.ne']; ring
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivWithinAt φ (2 * η * t) (Set.Ioi a) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).const_mul η).sub_const r).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Set.Ioi a) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have ht1 : 0 < t₁ := ha.trans ht₁; have ht2 : 0 < t₂ := ha.trans ht₂
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ hη.ne' (by dsimp [φ] at heq; linarith)
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hfun : ∀ t ∈ Set.Ioi a,
      |2 * η * t| • ((Real.sqrt (r + φ t))⁻¹ * (η⁻¹ * Real.exp (-φ t / η))) =
        (2 / Real.sqrt η * Real.exp (r / η)) * Real.exp (-t ^ 2) := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans ht
    have hadd : r + φ t = η * t ^ 2 := by dsimp [φ]; ring
    have hsqrt : Real.sqrt (η * t ^ 2) = Real.sqrt η * t := by
      rw [Real.sqrt_mul hη.le, Real.sqrt_sq ht0.le]
    have hexp : -φ t / η = r / η - t ^ 2 := by dsimp [φ]; field_simp [hη.ne']; ring
    rw [smul_eq_mul, abs_of_pos (by positivity), hadd, hsqrt, hexp, Real.exp_sub]
    have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hcancel : Real.exp (t ^ 2) * Real.exp (-t ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hη.ne', hsη, ht0.ne']; exact hcancel.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    TauCeti.Real.integral_Ioi_exp_neg_sq a, Real.sqrt_div Real.pi_pos.le]
  have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  dsimp only [a]; field_simp [hsη]

/-- Analytic continuation of `₂F₁(1, 1/2; 3/2; z)` to `(-∞, 1)` via Euler's integral
representation `(1 / 2) * ∫ t in (0, 1), (1 - t) ^ (-1 / 2) * (1 - z * t) ^ (-1 / 2)`. -/
def hypergHalfAnalytic (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 2 : ℝ))

/-- Defining integral formula for `hypergHalfAnalytic`. -/
theorem hypergHalfAnalytic_def (z : ℝ) :
    hypergHalfAnalytic z =
      (1 / 2 : ℝ) *
        ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Integrability of the Euler kernel `(1 - t) ^ (-1 / 2) * (1 - z * t) ^ (-1 / 2)` on `(0, 1)`
for every `z < 1`. -/
theorem integrableOn_hypergHalfAnalytic {z : ℝ} (hz : z < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo 0 1) := by
  have hbeta : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow one_pos one_half_pos
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - z * t) ^ (-(1 / 2 : ℝ))) (uIcc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    rw [uIcc_of_le zero_le_one] at ht
    rcases le_or_gt z 0 with hz0 | hz0 <;> nlinarith [ht.1, ht.2]
  have hprod := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hbeta.mul_continuousOn hcont)
  refine hprod.congr_fun (fun t (_ : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]

/-- Value of `hypergHalfAnalytic` at `z = 0`. -/
@[simp, grind =]
theorem hypergHalfAnalytic_zero : hypergHalfAnalytic 0 = 1 := by
  rw [hypergHalfAnalytic_def]
  have hfun : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - (0 : ℝ) * t) ^ (-(1 / 2 : ℝ)) =
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := fun t _ ↦ by
    rw [zero_mul, sub_zero, Real.one_rpow, mul_one, sub_self, Real.rpow_zero, one_mul]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo hfun, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow one_pos one_half_pos,
    ProbabilityTheory.beta_one_left one_half_pos]
  norm_num

/-- Positivity of `hypergHalfAnalytic z` for every `z < 1`. -/
theorem hypergHalfAnalytic_pos {z : ℝ} (hz : z < 1) : 0 < hypergHalfAnalytic z := by
  rw [hypergHalfAnalytic_def]
  have hint := integrableOn_hypergHalfAnalytic hz
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 2 : ℝ)) := fun t ⟨ht0, ht1⟩ ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hzt : 0 < 1 - z * t := by rcases le_or_gt z 0 with hz0 | hz0 <;> nlinarith
    exact mul_pos (Real.rpow_pos_of_pos h1t _) (Real.rpow_pos_of_pos hzt _)
  have hlt : 0 < ∫ t in Set.Ioo (0 : ℝ) 1,
      (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 2 : ℝ)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ (hpos t ht).le)) hint]
    refine lt_of_lt_of_le (by simp) (measure_mono fun t ht ↦ ⟨(hpos t ht).ne', ht⟩)
  linarith

/-- On `|z| < 1`, `hypergHalfAnalytic z` agrees with `₂F₁(1, 1/2; 3/2; z)`. -/
theorem hypergHalfAnalytic_eq_ordinaryHypergeometric {z : ℝ} (hz : |z| < 1) :
    hypergHalfAnalytic z = ordinaryHypergeometric (1 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) z := by
  rw [Real.ordinaryHypergeometric_eq_euler_integral (1 / 2 : ℝ) one_pos (by norm_num) hz,
    hypergHalfAnalytic_def]
  have hgamma : Real.Gamma (3 / 2 : ℝ) / (Real.Gamma 1 * Real.Gamma (3 / 2 - 1)) = 1 / 2 := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one, one_mul]
    have hg : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos one_half_pos).ne'
    field_simp [hg]
  rw [hgamma, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul, show (3 / 2 : ℝ) - 1 - 1 = -(1 / 2 : ℝ) by norm_num]

/-- Integrability of the scaled Beta-prime `(1/2, 1/2)` density on `(0, ∞)` for `η > 0`. -/
theorem integrableOn_Ioi_sqrt_div_pi_mul_inv_add {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun w : ℝ ↦ Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹)
      (Set.Ioi 0) := by
  have hint : IntegrableOn (fun w : ℝ ↦ Real.sqrt η / Real.pi * (w ^ ((1 / 2 : ℝ) - 1) / (w + η)))
      (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_div_add (1 / 2) η (by norm_num) (by norm_num) hη).const_mul _
  refine IntegrableOn.congr_fun hint (fun w _ ↦ ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, div_eq_mul_inv, add_comm w η]; ring

/-- Probability measure normalization of the scaled Beta-prime `(1/2, 1/2)` density on `(0, ∞)`. -/
theorem integral_Ioi_sqrt_div_pi_mul_inv_add_eq_one {η : ℝ} (hη : 0 < η) :
    ∫ w in Set.Ioi (0 : ℝ), Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹ = 1 := by
  have hfun : (fun w : ℝ ↦ Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹) =
      fun w : ℝ ↦ (Real.sqrt η / Real.pi) * (w ^ ((1 / 2 : ℝ) - 1) / (w + η)) := by
    ext w; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, div_eq_mul_inv, add_comm w η]; ring
  rw [hfun, integral_const_mul, TauCeti.integral_rpow_div_add (1 / 2) η (by norm_num)
      (by norm_num) hη, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    div_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hη.le,
    ← Real.sqrt_eq_rpow]
  have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  field_simp [hsη, Real.pi_ne_zero]

/-- Identification of `√η / π * w ^ (-1 / 2) * (η + w)⁻¹` as the scaled `Beta'(1/2, 1/2)`
probability density. -/
theorem betaPrimePDFReal_one_half_scaled {η w : ℝ} (hη : 0 < η) (hw : 0 < w) :
    η⁻¹ * TauCeti.Probability.betaPrimePDFReal (1 / 2) (1 / 2) (w / η) =
      Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹ := by
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    norm_num [ProbabilityTheory.beta, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos (by norm_num) (by norm_num) (div_pos hw hη),
    hbeta, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one, Real.div_rpow hw.le hη.le,
    Real.rpow_neg hw.le, Real.rpow_neg hη.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [show 1 + w / η = (η + w) / η by field_simp [hη.ne'], inv_div]
  have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hηw : η + w ≠ 0 := (add_pos hη hw).ne'
  field_simp [hη.ne', hsη, hsw, hηw, Real.pi_ne_zero]

/-- Integrability of the scaled Beta-prime Stieltjes integrand on `(0, ∞)` for `η > 0`, `r > 0`. -/
theorem integrableOn_Ioi_inv_sqrt_add_mul_betaPrime {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    IntegrableOn
      (fun w : ℝ ↦
        (Real.sqrt (r + w))⁻¹ * (Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹))
      (Set.Ioi 0) := by
  refine ((integrableOn_Ioi_sqrt_div_pi_mul_inv_add hη).const_mul (Real.sqrt r)⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (by linarith))) (by positivity)

/-- Beta-prime Stieltjes integral: for `η > 0` and `r > 0`,
`∫ w in (0, ∞), (√(r + w))⁻¹ * (√η / π * w ^ (-1/2) * (η + w)⁻¹)` equals
`(2 / (π * √η)) * hypergHalfAnalytic (1 - r / η)`. -/
theorem integral_Ioi_inv_sqrt_add_mul_betaPrime {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∫ w in Set.Ioi (0 : ℝ),
        (Real.sqrt (r + w))⁻¹ * (Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹) =
      (2 / (Real.pi * Real.sqrt η)) * hypergHalfAnalytic (1 - r / η) := by
  let ψ : ℝ → ℝ := fun t ↦ η * (1 - t) / t
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext w; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, ψ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact div_pos (mul_pos hη (sub_pos.mpr ht1)) ht0
    · intro hw
      refine ⟨η / (η + w), ⟨div_pos hη (add_pos hη hw),
        (div_lt_one (add_pos hη hw)).mpr (by linarith)⟩, ?_⟩
      field_simp [hη.ne', (add_pos hη hw).ne']; ring
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (-η / t ^ 2) (Set.Ioo 0 1) t := fun t ht ↦ by
    have hψ : EqOn ψ (fun s ↦ η * s⁻¹ - η) (Set.Ioo 0 1) := fun s hs ↦ by
      dsimp [ψ]; field_simp [hs.1.ne']
    exact ((((hasDerivAt_inv ht.1.ne').const_mul η).sub_const η).congr_deriv
      (by ring)).hasDerivWithinAt.congr hψ (hψ ht)
  have hinj : InjOn ψ (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h := congrArg (fun x ↦ x * t₁ * t₂ / η) heq
    dsimp [ψ] at h; field_simp [hη.ne', ht₁.1.ne', ht₂.1.ne'] at h; linarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hfun : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |-η / t ^ 2| • ((Real.sqrt (r + ψ t))⁻¹ *
          (Real.sqrt η / Real.pi * (ψ t) ^ (-(1 / 2 : ℝ)) * (η + ψ t)⁻¹)) =
        (Real.pi * Real.sqrt η)⁻¹ *
          ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 - (1 - r / η) * t) ^ (-(1 / 2 : ℝ))) := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hzt : 0 < 1 - (1 - r / η) * t := by nlinarith [div_pos hr hη]
    have hadd : r + ψ t = η * (1 - (1 - r / η) * t) / t := by
      dsimp [ψ]; field_simp [hη.ne', ht0.ne']; ring
    have hηw : η + ψ t = η / t := by dsimp [ψ]; field_simp [ht0.ne']; ring
    have habs : |-η / t ^ 2| = η / t ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hη, abs_of_pos (sq_pos_of_pos ht0)]
    have hsqrt_rw : Real.sqrt (r + ψ t) =
        Real.sqrt η * Real.sqrt (1 - (1 - r / η) * t) / Real.sqrt t := by
      rw [hadd, Real.sqrt_div (mul_nonneg hη.le hzt.le), Real.sqrt_mul hη.le]
    have hpow_w : (ψ t) ^ (-(1 / 2 : ℝ)) = Real.sqrt t / (Real.sqrt η * Real.sqrt (1 - t)) := by
      dsimp [ψ]
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (mul_nonneg hη.le h1t.le), Real.sqrt_mul hη.le, inv_div]
    rw [smul_eq_mul, habs, hsqrt_rw, hηw, hpow_w,
      show (1 - t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t))⁻¹ by
        rw [Real.rpow_neg h1t.le, Real.sqrt_eq_rpow],
      show (1 - (1 - r / η) * t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - (1 - r / η) * t))⁻¹ by
        rw [Real.rpow_neg hzt.le, Real.sqrt_eq_rpow]]
    have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hs1t : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hszt : Real.sqrt (1 - (1 - r / η) * t) ≠ 0 := (Real.sqrt_pos.mpr hzt).ne'
    field_simp [hη.ne', ht0.ne', hsη, hst, hs1t, hszt, Real.pi_ne_zero]; rw [Real.sq_sqrt ht0.le]
  rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_const_mul, hypergHalfAnalytic_def]
  ring

/-- Scaled `Beta'(1/2, 1/2)` probability-measure form of the Beta-prime Stieltjes integral. -/
theorem integral_inv_sqrt_add_betaPrimeMeasure {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∫ w : ℝ, (Real.sqrt (r + w))⁻¹
        ∂((TauCeti.Probability.betaPrimeMeasure (1 / 2) (1 / 2)).map (η * ·)) =
      (2 / (Real.pi * Real.sqrt η)) * hypergHalfAnalytic (1 - r / η) := by
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul₀
      (TauCeti.Probability.measurable_betaPrimePDF _ _).aemeasurable
      (ae_of_all _ fun _ ↦ by
        rw [TauCeti.Probability.betaPrimePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
  simp_rw [TauCeti.Probability.toReal_betaPrimePDF, smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x (hx : x ∉ Set.Ioi (0 : ℝ)) ↦ by
    rw [TauCeti.Probability.betaPrimePDFReal_of_nonpos (not_lt.mp hx), zero_mul]]
  have hcomp := integral_comp_mul_left_Ioi (fun w : ℝ ↦
    (Real.sqrt (r + w))⁻¹ * (η⁻¹ * TauCeti.Probability.betaPrimePDFReal (1 / 2) (1 / 2) (w / η)))
    0 hη
  rw [mul_zero] at hcomp
  have hset : ∫ x in Set.Ioi (0 : ℝ),
      TauCeti.Probability.betaPrimePDFReal (1 / 2) (1 / 2) x * (Real.sqrt (r + η * x))⁻¹ =
      η * ∫ x in Set.Ioi (0 : ℝ), (Real.sqrt (r + η * x))⁻¹ *
        (η⁻¹ * TauCeti.Probability.betaPrimePDFReal (1 / 2) (1 / 2) (η * x / η)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [mul_div_cancel_left₀ _ hη.ne']; field_simp [hη.ne']
  rw [hset, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul,
    ← integral_Ioi_inv_sqrt_add_mul_betaPrime hη hr]
  exact setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ by
    rw [betaPrimePDFReal_one_half_scaled hη hw]

/-! ### Generalized Stieltjes Transform of Order `1/2` (`\eqref{stieltjes}`) -/

/-- Generalized Stieltjes function of order `1/2` (`\eqref{stieltjes}`, line 358):
`ψ(r) = ∫ w : (0, ∞), (√(r + w))⁻¹ dF(w)`. -/
def genStieltjesHalf (F : Measure (Set.Ioi (0 : ℝ))) (r : ℝ) : ℝ :=
  ∫ w : Set.Ioi (0 : ℝ), (Real.sqrt (r + w.1))⁻¹ ∂F

/-- Definitional integral formula for `genStieltjesHalf`. -/
theorem genStieltjesHalf_def (F : Measure (Set.Ioi (0 : ℝ))) (r : ℝ) :
    genStieltjesHalf F r = ∫ w : Set.Ioi (0 : ℝ), (Real.sqrt (r + w.1))⁻¹ ∂F :=
  rfl

/-- Nonnegativity of `genStieltjesHalf F r`. -/
theorem genStieltjesHalf_nonneg (F : Measure (Set.Ioi (0 : ℝ))) (r : ℝ) :
    0 ≤ genStieltjesHalf F r :=
  integral_nonneg fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- For any finite measure `F` on `(0, ∞)` and `r > 0`, `w ↦ (√(r + w))⁻¹` is `F`-integrable. -/
theorem integrable_genStieltjesHalf (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F]
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun w : Set.Ioi (0 : ℝ) ↦ (Real.sqrt (r + w.1))⁻¹) F := by
  refine (integrable_const ((Real.sqrt r)⁻¹)).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hw : 0 < w.1 := w.2
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (by linarith))

/-- **Complete monotonicity of shifted order-`1/2` generalized Stieltjes transforms**
(Section 3.2, line 360): for any finite measure `F` on `(0, ∞)` and `a > 0`,
`d ↦ genStieltjesHalf F (a + d)` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`
(`TauCeti.IsContinuousCompletelyMonotoneOnIoi`). -/
theorem isContinuousCompletelyMonotoneOnIoi_genStieltjesHalf_add
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] {a : ℝ} (ha : 0 < a) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun d : ℝ ↦ genStieltjesHalf F (a + d)) := by
  let P : Measure (Set.Ioi (0 : ℝ) × ℝ) := F.prod (gaussianReal 0 1)
  let ρ : Set.Ioi (0 : ℝ) × ℝ → ℝ := fun p ↦
    (Real.sqrt a)⁻¹ * Real.exp (-(p.1.1 * p.2 ^ 2 / (2 * a)))
  let gR : Set.Ioi (0 : ℝ) × ℝ → ℝ := fun p ↦ p.2 ^ 2 / (2 * a)
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p ↦ by dsimp [ρ]; positivity
  have hg_nn : ∀ p, 0 ≤ gR p := fun p ↦ div_nonneg (sq_nonneg _) (by positivity)
  let g : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0 := fun p ↦ ⟨gR p, hg_nn p⟩
  have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (ρ p)) := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  let ν : Measure (Set.Ioi (0 : ℝ) × ℝ) := P.withDensity (fun p ↦ ENNReal.ofReal (ρ p))
  have hν_lt_top : ν Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∀ p : Set.Ioi (0 : ℝ) × ℝ,
        ENNReal.ofReal (ρ p) ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) := fun p ↦
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (div_nonneg (mul_nonneg p.1.2.le (sq_nonneg _)) (by positivity)))))
    exact (lintegral_mono hle).trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top])
  have : IsFiniteMeasure ν := ⟨hν_lt_top⟩
  let μ : Measure ℝ≥0 := ν.map g
  have hrep : TauCeti.RepresentsLaplace μ (fun d : ℝ ↦ genStieltjesHalf F (a + d)) := by
    rw [TauCeti.representsLaplace_iff]
    refine ⟨inferInstance, fun d hd ↦ ?_⟩
    rw [TauCeti.laplaceTransform_apply,
      integral_map hg_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun : (fun p : Set.Ioi (0 : ℝ) × ℝ ↦
        (ENNReal.ofReal (ρ p)).toReal • Real.exp (-(d * (g p : ℝ)))) =
        fun p ↦ ρ p * Real.exp (-(d * gR p)) := by
      ext p; rw [ENNReal.toReal_ofReal (hρ_nn p), smul_eq_mul]; rfl
    rw [hfun]
    have hprod_int : Integrable (fun p : Set.Ioi (0 : ℝ) × ℝ ↦
        ρ p * Real.exp (-(d * gR p))) P := by
      refine (integrable_const ((Real.sqrt a)⁻¹)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
      have hnn : 0 ≤ ρ p * Real.exp (-(d * gR p)) := mul_nonneg (hρ_nn p) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      dsimp only [ρ]
      rw [mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have h1 : 0 ≤ p.1.1 * p.2 ^ 2 / (2 * a) :=
        div_nonneg (mul_nonneg p.1.2.le (sq_nonneg _)) (by positivity)
      have h2 : 0 ≤ d * gR p := mul_nonneg hd (hg_nn p)
      linarith
    rw [integral_prod _ hprod_int, genStieltjesHalf_def]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hw : 0 < w.1 := w.2
    have hinner : (fun y : ℝ ↦ ρ (w, y) * Real.exp (-(d * gR (w, y)))) =
        fun y : ℝ ↦ (Real.sqrt a)⁻¹ *
          Real.exp (-(((w.1 + d) / a) * y ^ 2 / 2)) := by
      ext y; dsimp only [ρ, gR]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hinner, integral_const_mul,
      integral_exp_neg_mul_sq_gaussianReal (div_nonneg (add_nonneg hw.le hd) ha.le),
      ← mul_inv, ← Real.sqrt_mul ha.le]
    congr 2; field_simp; ring
  exact hrep.isContinuousCompletelyMonotoneOnIoi

/-- **Complete monotonicity of the isotropic constant-parameter covariance profile**
(Section 3.2, line 360): for any finite measure `F` on `(0, ∞)` and `a > 0`, `b > 0`, the radial
profile `d ↦ ∫ w : (0, ∞), b / √(a + d * w) dF(w)` is continuous on `[0, ∞)` and completely
monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_integral_inv_sqrt_add_mul
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun d : ℝ ↦ ∫ w : Set.Ioi (0 : ℝ), b / Real.sqrt (a + d * w.1) ∂F) := by
  let P : Measure (Set.Ioi (0 : ℝ) × ℝ) := F.prod (gaussianReal 0 1)
  let ρ : Set.Ioi (0 : ℝ) × ℝ → ℝ := fun p ↦ b * (Real.sqrt a)⁻¹
  let gR : Set.Ioi (0 : ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * p.2 ^ 2 / (2 * a)
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun _ ↦ by dsimp [ρ]; positivity
  have hg_nn : ∀ p, 0 ≤ gR p := fun p ↦
    div_nonneg (mul_nonneg p.1.2.le (sq_nonneg _)) (by positivity)
  let g : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0 := fun p ↦ ⟨gR p, hg_nn p⟩
  have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (ρ p)) := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  let ν : Measure (Set.Ioi (0 : ℝ) × ℝ) := P.withDensity (fun p ↦ ENNReal.ofReal (ρ p))
  have hν_lt_top : ν Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp [ρ, lintegral_const, ENNReal.mul_lt_top]
  have : IsFiniteMeasure ν := ⟨hν_lt_top⟩
  let μ : Measure ℝ≥0 := ν.map g
  have hrep : TauCeti.RepresentsLaplace μ
      (fun d : ℝ ↦ ∫ w : Set.Ioi (0 : ℝ), b / Real.sqrt (a + d * w.1) ∂F) := by
    rw [TauCeti.representsLaplace_iff]
    refine ⟨inferInstance, fun d hd ↦ ?_⟩
    rw [TauCeti.laplaceTransform_apply,
      integral_map hg_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun : (fun p : Set.Ioi (0 : ℝ) × ℝ ↦
        (ENNReal.ofReal (ρ p)).toReal • Real.exp (-(d * (g p : ℝ)))) =
        fun p ↦ ρ p * Real.exp (-(d * gR p)) := by
      ext p; rw [ENNReal.toReal_ofReal (hρ_nn p), smul_eq_mul]; rfl
    rw [hfun]
    have hprod_int : Integrable (fun p : Set.Ioi (0 : ℝ) × ℝ ↦
        ρ p * Real.exp (-(d * gR p))) P := by
      refine (integrable_const (b * (Real.sqrt a)⁻¹)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
      have hnn : 0 ≤ ρ p * Real.exp (-(d * gR p)) := mul_nonneg (hρ_nn p) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (hρ_nn p)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd (hg_nn p))))
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hw : 0 < w.1 := w.2
    have hinner : (fun y : ℝ ↦ ρ (w, y) * Real.exp (-(d * gR (w, y)))) =
        fun y : ℝ ↦ (b * (Real.sqrt a)⁻¹) * Real.exp (-(w.1 * d * y ^ 2 / (2 * a))) := by
      ext y; dsimp only [ρ, gR]; congr 2; ring
    rw [hinner, integral_const_mul, mul_assoc,
      ← inv_sqrt_add_eq_integral_gaussianReal ha hd hw, div_eq_mul_inv]
  exact hrep.isContinuousCompletelyMonotoneOnIoi

end Papers.arxiv_2602_15328

end
