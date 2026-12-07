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

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Density Convolution and Quadratic Expectation Bridges

This module develops Gaussian exponential quadratic moments, convolution of real normal densities,
and Fubini-type expectation bridges used to establish positive semidefiniteness of non-stationary
covariance kernels on linear networks.

## Main declarations

* `integrable_exp_neg_mul_sq_gaussianReal`, `integral_exp_neg_mul_sq_gaussianReal`,
  `integral_exp_neg_mul_sq_gaussianReal_var`, `integral_exp_neg_mul_sq_of_hasLaw`,
  `inv_sqrt_add_eq_integral_gaussianReal`: exponential quadratic moments of centered real Gaussian
  distributions.
* `integrable_gaussianPDFReal_mul`, `integral_gaussianPDFReal_mul`,
  `integral_gaussianPDFReal_half_div_four_mul`: integrability and closed-form convolution of two
  real Gaussian densities.
* `expectation_integral_gaussianPDFReal_half_div_four_mul`, `integrable_gaussianPDFReal_mul_Ioi`,
  `integrable_gaussianPDFReal_mul_prod`, `integrable_gaussianPDFReal_sq_prod`,
  `integrable_gaussianPDFReal_mul_triple`, `kernel_integral_eq_expectation_double`,
  `sum_mul_expectation_double_eq`, `sum_mul_expectation_double_nonneg`,
  `lintegral_ofReal_sum_sq_gaussianPDFReal`: expectation-Fubini bridge and nonnegative
  quadratic-form identities.

## Source correspondence

* Appendix A, `\eqref{eq_aux0}` (lines 677–682):
  `integral_exp_neg_mul_sq_gaussianReal`, `inv_sqrt_add_eq_integral_gaussianReal`.
* Appendix A, `\eqref{convolution}` (lines 690–694):
  `integral_gaussianPDFReal_mul`, `integral_gaussianPDFReal_half_div_four_mul`.
* Appendix A, `\eqref{expectation}`, `\eqref{eq4}` (lines 696–710), Appendix C (lines 740–766):
  `expectation_integral_gaussianPDFReal_half_div_four_mul`, `integrable_gaussianPDFReal_sq_prod`,
  `kernel_integral_eq_expectation_double`, `sum_mul_expectation_double_eq`,
  `sum_mul_expectation_double_nonneg`, `lintegral_ofReal_sum_sq_gaussianPDFReal`.
* From Alfredo Alegría, *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
  (`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Gaussian exponential quadratic moments -/

section GaussianQuadraticMoment

/-- For `u ≥ 0`, `x ↦ exp (-(u * x ^ 2 / 2))` is integrable under any real Gaussian measure. -/
theorem integrable_exp_neg_mul_sq_gaussianReal {μ : ℝ} {v : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x : ℝ ↦ Real.exp (-(u * x ^ 2 / 2))) (gaussianReal μ v) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg hu (sq_nonneg x)) two_pos.le)

/-- For `c ≥ 0`, the standard Gaussian exponential quadratic moment equals `(√(1 + c))⁻¹`. -/
theorem integral_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ y : ℝ, Real.exp (-(c * y ^ 2 / 2)) ∂gaussianReal 0 1 = (Real.sqrt (1 + c))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hfun : (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) * Real.exp (-(c * y ^ 2 / 2))) =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + c) / 2) * y ^ 2) := by
    ext y; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hc1 : 0 < 1 + c := by linarith
  have hdiv : Real.pi / ((1 + c) / 2) = 2 * Real.pi / (1 + c) := by field_simp
  rw [hfun, integral_const_mul, integral_gaussian ((1 + c) / 2), hdiv,
    Real.sqrt_div (by positivity), div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- Scaling a standard Gaussian random variable to variance `v ≥ 0` preserves the exponential
quadratic moment formula. -/
theorem integral_exp_neg_mul_sq_gaussianReal_var {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ x : ℝ, Real.exp (-(u * x ^ 2 / 2)) ∂gaussianReal 0 ⟨v, hv⟩ =
      (Real.sqrt (1 + u * v))⁻¹ := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (Real.sqrt v * ·) = gaussianReal 0 ⟨v, hv⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt hv))
  rw [← hmap, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  have hfun : (fun y : ℝ ↦ Real.exp (-(u * (Real.sqrt v * y) ^ 2 / 2))) =
      fun y : ℝ ↦ Real.exp (-((u * v) * y ^ 2 / 2)) := by
    ext y; rw [mul_pow, Real.sq_sqrt hv]; ring_nf
  rw [hfun, integral_exp_neg_mul_sq_gaussianReal (mul_nonneg hu hv)]

/-- A random variable with centered Gaussian law `gaussianReal 0 ⟨v, hv⟩` satisfies the same
exponential quadratic moment formula under the ambient probability measure. -/
theorem integral_exp_neg_mul_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : HasLaw X (gaussianReal 0 ⟨v, hv⟩) P) :
    ∫ ω, Real.exp (-(u * X ω ^ 2 / 2)) ∂P = (Real.sqrt (1 + u * v))⁻¹ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(u * x ^ 2 / 2)))
      (gaussianReal 0 ⟨v, hv⟩) := Continuous.aestronglyMeasurable (by fun_prop)
  have hmap := integral_map (φ := X) hX.aemeasurable (hX.map_eq ▸ hmeas)
  rw [hX.map_eq, integral_exp_neg_mul_sq_gaussianReal_var hu hv] at hmap
  exact hmap.symm

/-- Representation of `(√(α + d * w))⁻¹` as a rescaled standard Gaussian exponential quadratic
moment, for `α > 0`, `d ≥ 0`, and `w > 0`. -/
theorem inv_sqrt_add_eq_integral_gaussianReal {α d w : ℝ} (hα : 0 < α) (hd : 0 ≤ d)
    (hw : 0 < w) :
    (Real.sqrt (α + d * w))⁻¹ =
      (Real.sqrt α)⁻¹ *
        ∫ y : ℝ, Real.exp (-(w * d * y ^ 2 / (2 * α))) ∂gaussianReal 0 1 := by
  have hfun : (fun y : ℝ ↦ Real.exp (-(w * d * y ^ 2 / (2 * α)))) =
      fun y : ℝ ↦ Real.exp (-((w * d / α) * y ^ 2 / 2)) := by ext y; congr 2; ring
  rw [hfun, integral_exp_neg_mul_sq_gaussianReal (by positivity), ← mul_inv,
    ← Real.sqrt_mul hα.le]
  congr 2; field_simp

end GaussianQuadraticMoment

/-! ### Convolution of two normal densities -/

section GaussianDensityConvolution

private lemma gaussianPDFReal_mul_gaussianPDFReal_eq {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (z : ℝ) :
    gaussianPDFReal μ₁ v₁ z * gaussianPDFReal μ₂ v₂ z =
      gaussianPDFReal (μ₁ - μ₂) (v₁ + v₂) 0 *
        gaussianPDFReal (((v₂ : ℝ) * μ₁ + (v₁ : ℝ) * μ₂) / ((v₁ : ℝ) + v₂))
          (NNReal.mk ((v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂)) (by positivity)) z := by
  have hv₁' : (0 : ℝ) < v₁ := hv₁
  have hv₂' : (0 : ℝ) < v₂ := hv₂
  have hvsum : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos hv₁' hv₂'
  set v : ℝ := (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂)
  set m : ℝ := ((v₂ : ℝ) * μ₁ + (v₁ : ℝ) * μ₂) / ((v₁ : ℝ) + v₂)
  simp only [gaussianPDFReal_def, NNReal.coe_add, zero_sub]
  have hsqrt : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
      (Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; simp only [v]; field_simp [hvsum.ne']
  have hexp : -(z - μ₁) ^ 2 / (2 * v₁) + -(z - μ₂) ^ 2 / (2 * v₂) =
      -(μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)) + -(z - m) ^ 2 / (2 * v) := by
    simp only [v, m]; field_simp [hv₁'.ne', hv₂'.ne', hvsum.ne']; ring
  calc ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(z - μ₁) ^ 2 / (2 * v₁))) *
        ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(z - μ₂) ^ 2 / (2 * v₂)))
      = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
          (Real.exp (-(z - μ₁) ^ 2 / (2 * v₁)) * Real.exp (-(z - μ₂) ^ 2 / (2 * v₂))) := by ring
    _ = ((Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (Real.exp (-(μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) *
            Real.exp (-(z - m) ^ 2 / (2 * v))) := by
        rw [hsqrt, ← Real.exp_add, hexp, Real.exp_add]
    _ = ((Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ *
            Real.exp (-(-(μ₁ - μ₂)) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) *
          ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * v))) := by
        rw [neg_sq]; ring

/-- The product of two real Gaussian densities is Lebesgue integrable. -/
theorem integrable_gaussianPDFReal_mul (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    Integrable (fun z : ℝ ↦ gaussianPDFReal μ₁ v₁ z * gaussianPDFReal μ₂ v₂ z) := by
  by_cases hv₁ : v₁ = 0; · simp [hv₁]
  by_cases hv₂ : v₂ = 0; · simp [hv₂]
  rw [funext (gaussianPDFReal_mul_gaussianPDFReal_eq (pos_iff_ne_zero.mpr hv₁)
    (pos_iff_ne_zero.mpr hv₂))]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- Convolution of two positive-variance real Gaussian densities evaluates to the convolved normal
density at `0`. -/
theorem integral_gaussianPDFReal_mul {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ z : ℝ, gaussianPDFReal μ₁ v₁ z * gaussianPDFReal μ₂ v₂ z =
      gaussianPDFReal (μ₁ - μ₂) (v₁ + v₂) 0 := by
  have hv : NNReal.mk ((v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂)) (by positivity) ≠ 0 := by
    refine NNReal.coe_ne_zero.mp ?_
    change (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) ≠ 0
    have hv₁' : (0 : ℝ) < v₁ := hv₁; have hv₂' : (0 : ℝ) < v₂ := hv₂; positivity
  rw [funext (gaussianPDFReal_mul_gaussianPDFReal_eq hv₁ hv₂), integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Specialized convolution of two normal densities with means `x₁ / √2`, `x₂ / √2` and variances
`a₁ / (4 * w)`, `a₂ / (4 * w)`. -/
theorem integral_gaussianPDFReal_half_div_four_mul (x₁ x₂ : ℝ) {a₁ a₂ w : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hw : 0 < w) :
    ∫ z : ℝ,
        gaussianPDFReal (x₁ / Real.sqrt 2) (NNReal.mk (a₁ / (4 * w)) (by positivity)) z *
          gaussianPDFReal (x₂ / Real.sqrt 2) (NNReal.mk (a₂ / (4 * w)) (by positivity)) z =
      (Real.sqrt w / Real.sqrt (Real.pi * ((a₁ + a₂) / 2))) *
        Real.exp (-(w * (x₁ - x₂) ^ 2 / (2 * ((a₁ + a₂) / 2)))) := by
  let v₁ : ℝ≥0 := NNReal.mk (a₁ / (4 * w)) (by positivity)
  let v₂ : ℝ≥0 := NNReal.mk (a₂ / (4 * w)) (by positivity)
  have hv₁ : 0 < v₁ := by change (0 : ℝ) < a₁ / (4 * w); positivity
  have hv₂ : 0 < v₂ := by change (0 : ℝ) < a₂ / (4 * w); positivity
  change ∫ z : ℝ, gaussianPDFReal (x₁ / Real.sqrt 2) v₁ z *
      gaussianPDFReal (x₂ / Real.sqrt 2) v₂ z = _
  rw [integral_gaussianPDFReal_mul hv₁ hv₂, gaussianPDFReal_def]
  simp only [NNReal.coe_add, zero_sub, neg_sq]
  have hvsum : (v₁ : ℝ) + v₂ = ((a₁ + a₂) / 2) / (2 * w) := by
    change a₁ / (4 * w) + a₂ / (4 * w) = ((a₁ + a₂) / 2) / (2 * w); ring
  have hα : 0 < (a₁ + a₂) / 2 := by positivity
  have hsqrt : (Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ =
      Real.sqrt w / Real.sqrt (Real.pi * ((a₁ + a₂) / 2)) := by
    rw [hvsum, show 2 * Real.pi * (((a₁ + a₂) / 2) / (2 * w)) =
        Real.pi * ((a₁ + a₂) / 2) / w by ring, Real.sqrt_div (by positivity), inv_div]
  have hexp : -((x₁ / Real.sqrt 2 - x₂ / Real.sqrt 2) ^ 2) / (2 * ((v₁ : ℝ) + v₂)) =
      -(w * (x₁ - x₂) ^ 2 / (2 * ((a₁ + a₂) / 2))) := by
    rw [← sub_div, div_pow, Real.sq_sqrt zero_le_two, hvsum]; field_simp [hw.ne', hα.ne']
  rw [hsqrt, hexp]

end GaussianDensityConvolution

/-! ### Expectation and Fubini bridge -/

section ExpectationFubini

private lemma measurable_mk_nnreal_div_pos {a : ℝ} (ha : 0 < a) :
    Measurable (fun w : Set.Ioi (0 : ℝ) ↦
      NNReal.mk (a / (4 * w.1))
        (div_nonneg ha.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) :=
  Measurable.subtype_mk (measurable_const.div (measurable_const.mul measurable_subtype_coe))

private lemma measurable_gaussianPDFReal_div_four {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    (hY : Measurable Y) {a : ℝ} (ha : 0 < a) :
    Measurable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦
      gaussianPDFReal (Y p.1 / Real.sqrt 2)
        (NNReal.mk (a / (4 * p.2.1.1))
          (div_nonneg ha.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le))) p.2.2) := by
  have hm : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦
      (Y p.1 / Real.sqrt 2,
        (NNReal.mk (a / (4 * p.2.1.1))
          (div_nonneg ha.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le)), p.2.2))) :=
    ((hY.comp measurable_fst).div_const _).prodMk
      (((measurable_mk_nnreal_div_pos ha).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact measurable_uncurry_gaussianPDFReal.comp hm

private lemma integral_gaussianPDFReal_half_div_four_mul_rpow (x₁ x₂ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (w : Set.Ioi (0 : ℝ)) :
    (∫ z : ℝ,
      gaussianPDFReal (x₁ / Real.sqrt 2) (NNReal.mk (a₁ / (4 * w.1))
        (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
        gaussianPDFReal (x₂ / Real.sqrt 2) (NNReal.mk (a₂ / (4 * w.1))
          (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
      (w.1) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹ *
        Real.exp (-(w.1 * (x₁ - x₂) ^ 2 / (2 * ((a₁ + a₂) / 2)))) := by
  have hw : 0 < w.1 := Set.mem_Ioi.mp w.2
  rw [integral_gaussianPDFReal_half_div_four_mul x₁ x₂ ha₁ ha₂ hw,
    show (w.1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt w.1)⁻¹ by rw [Real.rpow_neg hw.le, Real.sqrt_eq_rpow]]
  have hsw : Real.sqrt w.1 ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  field_simp [hsw]

private lemma gaussianPDFReal_half_div_four_bound (x₁ x₂ : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (w : Set.Ioi (0 : ℝ)) :
    (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹ *
        Real.exp (-(w.1 * (x₁ - x₂) ^ 2 / (2 * ((a₁ + a₂) / 2)))) ≤
      (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹ := by
  have hw : 0 < w.1 := Set.mem_Ioi.mp w.2
  have hα : 0 < (a₁ + a₂) / 2 := by positivity
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- Expectation of the convolved normal densities when `Y₁ - Y₂ ~ gaussianReal 0 ⟨d, hd⟩`. -/
theorem expectation_integral_gaussianPDFReal_half_div_four_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → ℝ} {a₁ a₂ d w : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hd : 0 ≤ d) (hw : 0 < w)
    (hdiff : HasLaw (fun ω ↦ Y₁ ω - Y₂ ω) (gaussianReal 0 ⟨d, hd⟩) P) :
    ∫ ω, (∫ z : ℝ,
        gaussianPDFReal (Y₁ ω / Real.sqrt 2) (NNReal.mk (a₁ / (4 * w)) (by positivity)) z *
          gaussianPDFReal (Y₂ ω / Real.sqrt 2) (NNReal.mk (a₂ / (4 * w)) (by positivity)) z) ∂P =
      (Real.sqrt w / Real.sqrt (Real.pi * ((a₁ + a₂) / 2))) *
        (Real.sqrt (1 + w * d / ((a₁ + a₂) / 2)))⁻¹ := by
  have hα : 0 < (a₁ + a₂) / 2 := by positivity
  have hfun : (fun ω ↦ ∫ z : ℝ,
      gaussianPDFReal (Y₁ ω / Real.sqrt 2) (NNReal.mk (a₁ / (4 * w)) (by positivity)) z *
        gaussianPDFReal (Y₂ ω / Real.sqrt 2) (NNReal.mk (a₂ / (4 * w)) (by positivity)) z) =
      fun ω ↦ (Real.sqrt w / Real.sqrt (Real.pi * ((a₁ + a₂) / 2))) *
        Real.exp (-((w / ((a₁ + a₂) / 2)) * (Y₁ ω - Y₂ ω) ^ 2 / 2)) := by
    ext ω
    rw [integral_gaussianPDFReal_half_div_four_mul (Y₁ ω) (Y₂ ω) ha₁ ha₂ hw]
    congr 2; field_simp [hα.ne']
  rw [hfun, integral_const_mul,
    integral_exp_neg_mul_sq_of_hasLaw (u := w / ((a₁ + a₂) / 2)) (v := d) (by positivity) hd hdiff]
  congr 3; ring

/-- For fixed `x₁, x₂ : ℝ`, the `z`-convolved Gaussian density weighted by `w ^ (-1 / 2)` is
integrable on `Set.Ioi (0 : ℝ)` with respect to any finite measure `F`. -/
theorem integrable_gaussianPDFReal_mul_Ioi {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (x₁ x₂ : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Integrable (fun w : Set.Ioi (0 : ℝ) ↦
      (∫ z : ℝ,
        gaussianPDFReal (x₁ / Real.sqrt 2)
          (NNReal.mk (a₁ / (4 * w.1))
            (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
          gaussianPDFReal (x₂ / Real.sqrt 2)
            (NNReal.mk (a₂ / (4 * w.1))
              (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
        (w.1) ^ (-(1 / 2 : ℝ))) F := by
  simp_rw [integral_gaussianPDFReal_half_div_four_mul_rpow x₁ x₂ ha₁ ha₂]
  refine (integrable_const (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹).mono' (by fun_prop)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  exact gaussianPDFReal_half_div_four_bound x₁ x₂ ha₁ ha₂ w

/-- Product-measure integrability on `Ω × Set.Ioi (0 : ℝ)` of the `z`-convolved normal densities
weighted by `w ^ (-1 / 2)`. -/
theorem integrable_gaussianPDFReal_mul_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Integrable (fun p : Ω × Set.Ioi (0 : ℝ) ↦
      (∫ z : ℝ,
        gaussianPDFReal (Y₁ p.1 / Real.sqrt 2)
          (NNReal.mk (a₁ / (4 * p.2.1))
            (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.2).le))) z *
          gaussianPDFReal (Y₂ p.1 / Real.sqrt 2)
            (NNReal.mk (a₂ / (4 * p.2.1))
              (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.2).le))) z) *
        (p.2.1) ^ (-(1 / 2 : ℝ))) (P.prod F) := by
  simp_rw [integral_gaussianPDFReal_half_div_four_mul_rpow _ _ ha₁ ha₂]
  have hm : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) ↦
      (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹ *
        Real.exp (-(p.2.1 * (Y₁ p.1 - Y₂ p.1) ^ 2 / (2 * ((a₁ + a₂) / 2))))) := by
    have hY₁' : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) ↦ Y₁ p.1) := hY₁.comp measurable_fst
    have hY₂' : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) ↦ Y₂ p.1) := hY₂.comp measurable_fst
    have hw' : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) ↦ p.2.1) :=
      measurable_subtype_coe.comp measurable_snd
    fun_prop
  refine (integrable_const (Real.sqrt (Real.pi * ((a₁ + a₂) / 2)))⁻¹).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  exact gaussianPDFReal_half_div_four_bound (Y₁ p.1) (Y₂ p.1) ha₁ ha₂ p.2

/-- The outer `Ω`-integrand obtained after integrating over `w : Set.Ioi (0 : ℝ)` and `z : ℝ` is
integrable on `Ω`. -/
theorem integrable_gaussianPDFReal_sq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Integrable (fun ω ↦ ∫ w : Set.Ioi (0 : ℝ),
      (∫ z : ℝ,
        gaussianPDFReal (Y₁ ω / Real.sqrt 2)
          (NNReal.mk (a₁ / (4 * w.1))
            (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
          gaussianPDFReal (Y₂ ω / Real.sqrt 2)
            (NNReal.mk (a₂ / (4 * w.1))
              (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
        (w.1) ^ (-(1 / 2 : ℝ)) ∂F) P :=
  (integrable_gaussianPDFReal_mul_prod hY₁ hY₂ ha₁ ha₂).integral_prod_left

private lemma integrable_triple_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (f : Ω → Set.Ioi (0 : ℝ) → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hnn : ∀ ω w z, 0 ≤ f ω w z)
    (hintz : ∀ ω w, Integrable (fun z : ℝ ↦ f ω w z))
    {C : ℝ} (hC : ∀ ω w, ∫ z : ℝ, f ω w z ≤ C) :
    Integrable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
      (P.prod (F.prod volume)) := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ ENNReal.ofReal ‖f p.1 p.2.1 p.2.2‖) =
      fun p ↦ ENNReal.ofReal (f p.1 p.2.1 p.2.2) :=
    funext fun p ↦ congrArg ENNReal.ofReal (Real.norm_of_nonneg (hnn p.1 p.2.1 p.2.2))
  rw [hnorm, lintegral_prod
    (f := fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ ENNReal.ofReal (f p.1 p.2.1 p.2.2))
    (ENNReal.measurable_ofReal.comp hm).aemeasurable]
  have hinner : ∀ ω, ∫⁻ q : Set.Ioi (0 : ℝ) × ℝ,
      ENNReal.ofReal (f ω q.1 q.2) ∂(F.prod volume) ≤ ENNReal.ofReal C * F Set.univ := by
    intro ω
    rw [lintegral_prod (f := fun q : Set.Ioi (0 : ℝ) × ℝ ↦ ENNReal.ofReal (f ω q.1 q.2))
      ((ENNReal.measurable_ofReal.comp hm).comp
        (measurable_const.prodMk measurable_id)).aemeasurable]
    calc ∫⁻ w : Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (f ω w z) ∂volume ∂F
        = ∫⁻ w : Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ z : ℝ, f ω w z) ∂F :=
          lintegral_congr fun w ↦
            (ofReal_integral_eq_lintegral_ofReal (hintz ω w) (ae_of_all _ (hnn ω w))).symm
      _ ≤ ∫⁻ _w : Set.Ioi (0 : ℝ), ENNReal.ofReal C ∂F :=
          lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hC ω w)
      _ = ENNReal.ofReal C * F Set.univ := lintegral_const _
  calc ∫⁻ ω, ∫⁻ q : Set.Ioi (0 : ℝ) × ℝ, ENNReal.ofReal (f ω q.1 q.2) ∂(F.prod volume) ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal C * F Set.univ ∂P := lintegral_mono hinner
    _ = ENNReal.ofReal C * F Set.univ * P Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top F Set.univ))
        (measure_lt_top P Set.univ)

/-- Triple-product integrability on `Ω × Set.Ioi (0 : ℝ) × ℝ` of each cross-term
`φ₁(ω, w, z) * φ₂(ω, w, z) * w ^ (-1 / 2)`. -/
theorem integrable_gaussianPDFReal_mul_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Integrable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦
      gaussianPDFReal (Y₁ p.1 / Real.sqrt 2)
        (NNReal.mk (a₁ / (4 * p.2.1.1))
          (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le))) p.2.2 *
        gaussianPDFReal (Y₂ p.1 / Real.sqrt 2)
          (NNReal.mk (a₂ / (4 * p.2.1.1))
            (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le))) p.2.2 *
        (p.2.1.1) ^ (-(1 / 2 : ℝ))) (P.prod (F.prod volume)) := by
  refine integrable_triple_of_bound (fun ω w z ↦
      gaussianPDFReal (Y₁ ω / Real.sqrt 2) (NNReal.mk (a₁ / (4 * w.1))
        (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
      gaussianPDFReal (Y₂ ω / Real.sqrt 2) (NNReal.mk (a₂ / (4 * w.1))
        (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
      (w.1) ^ (-(1 / 2 : ℝ)))
    (((measurable_gaussianPDFReal_div_four hY₁ ha₁).mul
      (measurable_gaussianPDFReal_div_four hY₂ ha₂)).mul
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).pow_const _))
    (fun _ w _ ↦ mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)) (Real.rpow_nonneg (Set.mem_Ioi.mp w.2).le _))
    (fun _ _ ↦ (integrable_gaussianPDFReal_mul _ _ _ _).mul_const _)
    (fun ω w ↦ by
      rw [integral_mul_const, integral_gaussianPDFReal_half_div_four_mul_rpow _ _ ha₁ ha₂ w]
      exact gaussianPDFReal_half_div_four_bound (Y₁ ω) (Y₂ ω) ha₁ ha₂ w)

/-- Expectation-Fubini bridge: for any finite measure `F` on `(0, ∞)` and `Y₁ - Y₂` distributed
as `gaussianReal 0 ⟨d, hd⟩`, the kernel integral `∫ w, (√(α + d * w))⁻¹ ∂F` equals `√π` times
the double expectation-`F` integral of the convolved Gaussian densities weighted by `w ^ (-1/2)`. -/
theorem kernel_integral_eq_expectation_double {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {a₁ a₂ d : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hd : 0 ≤ d)
    (hdiff : HasLaw (fun ω ↦ Y₁ ω - Y₂ ω) (gaussianReal 0 ⟨d, hd⟩) P) :
    ∫ w : Set.Ioi (0 : ℝ), (Real.sqrt ((a₁ + a₂) / 2 + d * w.1))⁻¹ ∂F =
      Real.sqrt Real.pi *
        ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
          (∫ z : ℝ,
            gaussianPDFReal (Y₁ ω / Real.sqrt 2)
              (NNReal.mk (a₁ / (4 * w.1))
                (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
              gaussianPDFReal (Y₂ ω / Real.sqrt 2)
                (NNReal.mk (a₂ / (4 * w.1))
                  (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
            (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂P := by
  let _ : IsProbabilityMeasure (gaussianReal 0 (⟨d, hd⟩ : ℝ≥0)) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨d, hd⟩
  let _ : IsProbabilityMeasure P := hdiff.isProbabilityMeasure
  rw [integral_integral_swap
    (integrable_gaussianPDFReal_mul_prod hY₁ hY₂ ha₁ ha₂ (P := P) (F := F))]
  have hα : 0 < (a₁ + a₂) / 2 := by positivity
  have hinner : (fun w : Set.Ioi (0 : ℝ) ↦
      ∫ ω, (∫ z : ℝ,
        gaussianPDFReal (Y₁ ω / Real.sqrt 2)
          (NNReal.mk (a₁ / (4 * w.1))
            (div_nonneg ha₁.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
          gaussianPDFReal (Y₂ ω / Real.sqrt 2)
            (NNReal.mk (a₂ / (4 * w.1))
              (div_nonneg ha₂.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
        (w.1) ^ (-(1 / 2 : ℝ)) ∂P) =
      fun w : Set.Ioi (0 : ℝ) ↦
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt ((a₁ + a₂) / 2 + d * w.1))⁻¹ := by
    ext w
    have hw : 0 < w.1 := Set.mem_Ioi.mp w.2
    rw [integral_mul_const,
      expectation_integral_gaussianPDFReal_half_div_four_mul ha₁ ha₂ hd hw hdiff,
      show (w.1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt w.1)⁻¹ by
        rw [Real.rpow_neg hw.le, Real.sqrt_eq_rpow]]
    have hsw : Real.sqrt w.1 ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    have hpi : Real.sqrt (Real.pi * ((a₁ + a₂) / 2)) =
        Real.sqrt Real.pi * Real.sqrt ((a₁ + a₂) / 2) :=
      Real.sqrt_mul Real.pi_pos.le ((a₁ + a₂) / 2)
    have hadd : Real.sqrt ((a₁ + a₂) / 2) * Real.sqrt (1 + w.1 * d / ((a₁ + a₂) / 2)) =
        Real.sqrt ((a₁ + a₂) / 2 + d * w.1) := by
      rw [← Real.sqrt_mul hα.le]; congr 1; field_simp [hα.ne']
    rw [hpi, show (Real.sqrt w.1 / (Real.sqrt Real.pi * Real.sqrt ((a₁ + a₂) / 2)) *
        (Real.sqrt (1 + w.1 * d / ((a₁ + a₂) / 2)))⁻¹) * (Real.sqrt w.1)⁻¹ =
        (Real.sqrt Real.pi)⁻¹ *
          (Real.sqrt ((a₁ + a₂) / 2) * Real.sqrt (1 + w.1 * d / ((a₁ + a₂) / 2)))⁻¹ by
      field_simp [hsw], hadd]
  rw [hinner, integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]

private lemma gaussianPDFReal_sum_sq_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ) (μ : ι → ℝ)
    (v : ι → ℝ≥0) (r z : ℝ) :
    (∑ k ∈ s, c k * gaussianPDFReal (μ k) (v k) z) ^ 2 * r =
      ∑ k ∈ s, ∑ l ∈ s, (c k * c l * r) *
        (gaussianPDFReal (μ k) (v k) z * gaussianPDFReal (μ l) (v l) z) := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma integrable_gaussianPDFReal_sum_sq_z {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (μ : ι → ℝ) (v : ι → ℝ≥0) (r : ℝ) :
    Integrable (fun z : ℝ ↦ (∑ k ∈ s, c k * gaussianPDFReal (μ k) (v k) z) ^ 2 * r) := by
  simp_rw [gaussianPDFReal_sum_sq_eq s c μ v r]
  exact integrable_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦
    (integrable_gaussianPDFReal_mul _ _ _ _).const_mul _

private lemma integral_gaussianPDFReal_sum_sq_z {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (μ : ι → ℝ) (v : ι → ℝ≥0) (r : ℝ) :
    ∫ z : ℝ, (∑ k ∈ s, c k * gaussianPDFReal (μ k) (v k) z) ^ 2 * r =
      ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ((∫ z : ℝ, gaussianPDFReal (μ k) (v k) z * gaussianPDFReal (μ l) (v l) z) * r) := by
  simp_rw [gaussianPDFReal_sum_sq_eq s c μ v r]
  rw [integral_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦
    (integrable_gaussianPDFReal_mul _ _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum s fun l _ ↦ (integrable_gaussianPDFReal_mul _ _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul]; ring

private lemma integrable_gaussianPDFReal_sum_sq_w {ι : Type*} {F : Measure (Set.Ioi (0 : ℝ))}
    [IsFiniteMeasure F] (s : Finset ι) (c a x : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (fun w : Set.Ioi (0 : ℝ) ↦
      ∫ z : ℝ,
        (∑ k ∈ s, c k * gaussianPDFReal (x k / Real.sqrt 2)
          (NNReal.mk (a k / (4 * w.1))
            (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
          (w.1) ^ (-(1 / 2 : ℝ))) F := by
  simp_rw [integral_gaussianPDFReal_sum_sq_z]
  exact integrable_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦
    (integrable_gaussianPDFReal_mul_Ioi (x k) (x l) (ha k) (ha l)).const_mul _

private lemma integral_gaussianPDFReal_sum_sq_w {ι : Type*} {F : Measure (Set.Ioi (0 : ℝ))}
    [IsFiniteMeasure F] (s : Finset ι) (c a x : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∫ w : Set.Ioi (0 : ℝ),
        (∫ z : ℝ,
          (∑ k ∈ s, c k * gaussianPDFReal (x k / Real.sqrt 2)
            (NNReal.mk (a k / (4 * w.1))
              (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
            (w.1) ^ (-(1 / 2 : ℝ))) ∂F =
      ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ∫ w : Set.Ioi (0 : ℝ),
          (∫ z : ℝ,
            gaussianPDFReal (x k / Real.sqrt 2)
              (NNReal.mk (a k / (4 * w.1))
                (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
              gaussianPDFReal (x l / Real.sqrt 2)
                (NNReal.mk (a l / (4 * w.1))
                  (div_nonneg (ha l).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
            (w.1) ^ (-(1 / 2 : ℝ)) ∂F := by
  simp_rw [integral_gaussianPDFReal_sum_sq_z]
  rw [integral_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦
    (integrable_gaussianPDFReal_mul_Ioi (x k) (x l) (ha k) (ha l)).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum s fun l _ ↦
    (integrable_gaussianPDFReal_mul_Ioi (x k) (x l) (ha k) (ha l)).const_mul _]
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

/-- Pulling a finite quadratic sum of cross-terms inside the triple integral over `P`, `F`, and
Lebesgue measure. -/
theorem sum_mul_expectation_double_eq {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (s : Finset ι) (c : ι → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) :
    ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
          (∫ z : ℝ,
            gaussianPDFReal (Y k ω / Real.sqrt 2)
              (NNReal.mk (a k / (4 * w.1))
                (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
              gaussianPDFReal (Y l ω / Real.sqrt 2)
                (NNReal.mk (a l / (4 * w.1))
                  (div_nonneg (ha l).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
            (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂P =
      ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
        (∫ z : ℝ,
          (∑ k ∈ s, c k * gaussianPDFReal (Y k ω / Real.sqrt 2)
            (NNReal.mk (a k / (4 * w.1))
              (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
            (w.1) ^ (-(1 / 2 : ℝ))) ∂F) ∂P := by
  let Iω : ι → ι → Ω → ℝ := fun k l ω ↦
    ∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ,
      gaussianPDFReal (Y k ω / Real.sqrt 2)
        (NNReal.mk (a k / (4 * w.1))
          (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
        gaussianPDFReal (Y l ω / Real.sqrt 2)
          (NNReal.mk (a l / (4 * w.1))
            (div_nonneg (ha l).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
      (w.1) ^ (-(1 / 2 : ℝ)) ∂F
  have hint : ∀ k l, Integrable (fun ω ↦ c k * c l * Iω k l ω) P := fun k l ↦
    (integrable_gaussianPDFReal_sq_prod (hY k) (hY l) (ha k) (ha l)).const_mul _
  have h1 : ∀ k ∈ s, ∑ l ∈ s, c k * c l * ∫ ω, Iω k l ω ∂P =
      ∫ ω, ∑ l ∈ s, c k * c l * Iω k l ω ∂P := fun k _ ↦ by
    rw [Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).symm]
    exact (integral_finsetSum s fun l _ ↦ hint k l).symm
  change ∑ k ∈ s, ∑ l ∈ s, c k * c l * ∫ ω, Iω k l ω ∂P = _
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum s fun k _ ↦
    integrable_finsetSum s fun l _ ↦ hint k l]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Iω]; exact (integral_gaussianPDFReal_sum_sq_w s c a (fun k ↦ Y k ω) ha).symm

/-- Nonnegativity of the quadratic form induced by the expectation-`F` double integral of
convolved Gaussian densities. -/
theorem sum_mul_expectation_double_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (s : Finset ι) (c : ι → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
          (∫ z : ℝ,
            gaussianPDFReal (Y k ω / Real.sqrt 2)
              (NNReal.mk (a k / (4 * w.1))
                (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
              gaussianPDFReal (Y l ω / Real.sqrt 2)
                (NNReal.mk (a l / (4 * w.1))
                  (div_nonneg (ha l).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
            (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂P := by
  rw [sum_mul_expectation_double_eq s c a ha Y hY]
  exact integral_nonneg fun ω ↦ integral_nonneg fun w ↦ integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Set.mem_Ioi.mp w.2).le _)

private lemma lintegral_ofReal_triple_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (Q : Ω → Set.Ioi (0 : ℝ) → ℝ → ℝ)
    (hQ_meas : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ Q p.1 p.2.1 p.2.2))
    (hQ_nn : ∀ ω w z, 0 ≤ Q ω w z)
    (hQ_z : ∀ ω w, Integrable (fun z : ℝ ↦ Q ω w z))
    (hQ_w : ∀ ω, Integrable (fun w : Set.Ioi (0 : ℝ) ↦ ∫ z : ℝ, Q ω w z) F)
    (hQ_ω : Integrable (fun ω : Ω ↦ ∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ, Q ω w z) ∂F) P) :
    ENNReal.ofReal (∫ ω : Ω, (∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ, Q ω w z) ∂F) ∂P) =
      ∫⁻ p : Ω × Set.Ioi (0 : ℝ) × ℝ, ENNReal.ofReal (Q p.1 p.2.1 p.2.2)
        ∂(P.prod (F.prod volume)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hQ_ω
    (ae_of_all _ fun ω ↦ integral_nonneg fun w ↦ integral_nonneg fun z ↦ hQ_nn ω w z)]
  have h1 : (fun ω : Ω ↦ ENNReal.ofReal (∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ, Q ω w z) ∂F)) =
      fun ω ↦ ∫⁻ w : Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (Q ω w z) ∂volume ∂F := by
    ext ω
    rw [ofReal_integral_eq_lintegral_ofReal (hQ_w ω)
      (ae_of_all _ fun w ↦ integral_nonneg fun z ↦ hQ_nn ω w z)]
    exact lintegral_congr fun w ↦
      ofReal_integral_eq_lintegral_ofReal (hQ_z ω w) (ae_of_all _ fun z ↦ hQ_nn ω w z)
  rw [h1]
  have h2 : ∀ ω, ∫⁻ w : Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (Q ω w z) ∂volume ∂F =
      ∫⁻ q : Set.Ioi (0 : ℝ) × ℝ, ENNReal.ofReal (Q ω q.1 q.2) ∂(F.prod volume) := fun ω ↦
    (lintegral_prod (f := fun q : Set.Ioi (0 : ℝ) × ℝ ↦ ENNReal.ofReal (Q ω q.1 q.2))
      ((ENNReal.measurable_ofReal.comp hQ_meas).comp
        (measurable_const.prodMk measurable_id)).aemeasurable).symm
  simp_rw [h2]
  exact (lintegral_prod (f := fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦ ENNReal.ofReal (Q p.1 p.2.1 p.2.2))
    (ENNReal.measurable_ofReal.comp hQ_meas).aemeasurable).symm

/-- Tonelli / `lintegral` representation of the quadratic sum of convolved normal densities:
for any finite measures `P` on `Ω` and `F` on `(0, ∞)`, `ENNReal.ofReal` of the quadratic
cross-term sum equals the joint product-space Lebesgue integral of the nonnegative squared
linear combination. -/
theorem lintegral_ofReal_sum_sq_gaussianPDFReal {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Measure (Set.Ioi (0 : ℝ))} [IsFiniteMeasure F]
    (s : Finset ι) (c : ι → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) :
    ENNReal.ofReal
        (∑ k ∈ s, ∑ l ∈ s, c k * c l *
          ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
            (∫ z : ℝ,
              gaussianPDFReal (Y k ω / Real.sqrt 2)
                (NNReal.mk (a k / (4 * w.1))
                  (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
                gaussianPDFReal (Y l ω / Real.sqrt 2)
                  (NNReal.mk (a l / (4 * w.1))
                    (div_nonneg (ha l).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
              (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂P) =
      ∫⁻ p : Ω × Set.Ioi (0 : ℝ) × ℝ, ENNReal.ofReal
        ((∑ k ∈ s, c k * gaussianPDFReal (Y k p.1 / Real.sqrt 2)
          (NNReal.mk (a k / (4 * p.2.1.1))
            (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le)))
          p.2.2) ^ 2 * (p.2.1.1) ^ (-(1 / 2 : ℝ))) ∂(P.prod (F.prod volume)) := by
  have hQ_meas : Measurable (fun p : Ω × Set.Ioi (0 : ℝ) × ℝ ↦
      (∑ k ∈ s, c k * gaussianPDFReal (Y k p.1 / Real.sqrt 2)
        (NNReal.mk (a k / (4 * p.2.1.1))
          (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le)))
        p.2.2) ^ 2 * (p.2.1.1) ^ (-(1 / 2 : ℝ))) :=
    ((Finset.measurable_sum s fun k _ ↦
      measurable_const.mul (measurable_gaussianPDFReal_div_four (hY k) (ha k))).pow_const 2).mul
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).pow_const _)
  have hQ_int_ω : Integrable (fun ω ↦ ∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ,
      (∑ k ∈ s, c k * gaussianPDFReal (Y k ω / Real.sqrt 2)
        (NNReal.mk (a k / (4 * w.1))
          (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
        (w.1) ^ (-(1 / 2 : ℝ))) ∂F) P := by
    simp_rw [integral_gaussianPDFReal_sum_sq_w s c a _ ha]
    exact integrable_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦
      (integrable_gaussianPDFReal_sq_prod (hY k) (hY l) (ha k) (ha l)).const_mul _
  rw [sum_mul_expectation_double_eq s c a ha Y hY]
  exact lintegral_ofReal_triple_eq
    (fun ω w z ↦ (∑ k ∈ s, c k * gaussianPDFReal (Y k ω / Real.sqrt 2)
      (NNReal.mk (a k / (4 * w.1))
        (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
      (w.1) ^ (-(1 / 2 : ℝ)))
    hQ_meas
    (fun _ w _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Set.mem_Ioi.mp w.2).le _))
    (fun ω w ↦ integrable_gaussianPDFReal_sum_sq_z s c (fun k ↦ Y k ω / Real.sqrt 2)
      (fun k ↦ NNReal.mk (a k / (4 * w.1))
        (div_nonneg (ha k).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le)))
      ((w.1) ^ (-(1 / 2 : ℝ))))
    (fun ω ↦ integrable_gaussianPDFReal_sum_sq_w s c a (fun k ↦ Y k ω) ha)
    hQ_int_ω

end ExpectationFubini

end Papers.arxiv_2602_15328

end
