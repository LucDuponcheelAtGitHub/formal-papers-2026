module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.SymmetricCase

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Bivariate and Lateral Laplace Transforms of the Explicit Symmetric Stationary Density

This module completes Proposition 3.7 (`arXiv:2604.27951v2`,
Equations (17) and (18)) by directly computing
the bivariate Laplace transform of `symmetricStationaryMeasure` ($\pi(u, v)\,du\,dv$) and the
lateral Laplace transforms of `symmetricLateralMeasurePos` and `symmetricLateralMeasureNeg`
($\pi_\pm(u)\,du$), and proving that they match `symmetricClosedFormLaplace` and satisfy the
kernel functional equation.

## Main declarations

* `symmetricLateralMeasurePos`, `symmetricLateralMeasureNeg`: explicit finite boundary measures on
  $\mathbb{R}_+$ and $\mathbb{R}_-$ with density `symmetricLateralDensity`.
* `symmetricLateralMeasurePos_laplace`, `symmetricLateralMeasureNeg_laplace`: exact evaluation
  $\phi_\pm(x) = \frac{1}{2\sqrt{1 \mp x}}$ of the lateral Laplace transforms.
* `symmetricStationaryMeasure_bivariateLaplace`: exact evaluation
  $$\iint_{\mathbb{H}_+} e^{it u + y v} \pi(u, v)\,du\,dv
  = \left(\frac{1}{\sqrt{1 - it}} + \frac{1}{\sqrt{1 + it}}\right)
    \frac{1}{1 + \sqrt{1 + t^2} - y}$$
  for all $t \in \mathbb{R}$ and $\mathrm{Re}(y) \le 0$ via polar-coordinate Gamma reduction,
  arctan rationalizing substitution, and analytic continuation.
* `symmetricStationaryMeasure_satisfies_kernel_fe`: verification that the explicit density triple
  `(symmetricStationaryMeasure, symmetricLateralMeasurePos, symmetricLateralMeasureNeg)` satisfies
  the kernel functional equation.
* `symmetric_bar_measure_unique`: Proposition 3.7 uniqueness showing that any stationary BAR
  probability triple for $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ coincides with
  `(symmetricStationaryMeasure, symmetricLateralMeasurePos, symmetricLateralMeasureNeg)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Common Measurability, Gamma Scaling, and Analytic Continuation Helpers -/

section Helpers

private lemma measurable_symmetricDensity :
    Measurable (fun p : ℝ × ℝ ↦ symmetricDensity p.1 p.2) := by
  simp_rw [symmetricDensity_def]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private lemma measurable_symmetricLateralDensity :
    Measurable symmetricLateralDensity := by
  rw [funext symmetricLateralDensity_def]
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  fun_prop

private lemma integrableOn_rpow_mul_exp_neg {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * Real.exp (-c * r)) (Ioi (0 : ℝ)) := by
  have hgam_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ ((α + 1) - 1)) (Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent (by linarith)
  have h_img : (fun r : ℝ ↦ c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hs; refine ⟨s / c, div_pos hs hc, mul_div_cancel₀ s hc.ne'⟩
  have h_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ c * r) c (Ioi 0) r := by
    intro r _
    have hd : HasDerivAt (fun r : ℝ ↦ c * r) c r := by simpa using (hasDerivAt_id r).const_mul c
    exact hd.hasDerivWithinAt
  have h_inj : InjOn (fun r : ℝ ↦ c * r) (Ioi (0 : ℝ)) :=
    fun a _ b _ h ↦ mul_left_cancel₀ hc.ne' h
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi h_deriv h_inj
    (fun s : ℝ ↦ Real.exp (-s) * s ^ ((α + 1) - 1))).mp (h_img.symm ▸ hgam_int)
  have hc_ne : c * c ^ α ≠ 0 := mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hc α).ne'
  refine IntegrableOn.congr_fun (hpull.const_mul (c * c ^ α)⁻¹)
    (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos hc, add_sub_cancel_right, Real.mul_rpow hc.le hr.le]
  field_simp [hc_ne]

private lemma eqOn_of_preconnected_of_real_Ioo' {U : Set ℂ} (hU : IsPreconnected U)
    (hU_open : IsOpen U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : (x₀ : ℂ) ∈ U)
    (hreal : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), f x = g x) :
    EqOn f g U := by
  refine (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU_open) hU hx₀ ?_
  let step : ℕ → ℝ := fun n ↦ (δ / 2) / ((n : ℝ) + 1)
  let seq : ℕ → ℂ := fun n ↦ ((x₀ + step n : ℝ) : ℂ)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by dsimp [step]; positivity
  have hseq_ne : ∀ n : ℕ, seq n ≠ (x₀ : ℂ) := by
    intro n h0
    have hre := congrArg Complex.re h0
    simp only [seq, Complex.ofReal_re] at hre
    linarith [hstep_pos n]
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_
      (Eventually.of_forall hseq_ne)
    have h0 : Tendsto step atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun n : ℕ ↦ x₀ + step n) atTop (𝓝 (x₀ + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at hsum
    exact (Complex.continuous_ofReal.tendsto x₀).comp hsum
  have hev : ∀ᶠ n : ℕ in atTop, f (seq n) = g (seq n) := by
    refine Eventually.of_forall fun n ↦ hreal (x₀ + step n) ⟨?_, ?_⟩
    · linarith [hstep_pos n]
    · have h1 : step n ≤ δ / 2 := by
        dsimp [step]
        exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  exact hseq_tend.frequently hev.frequently

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.ofReal_re,
    Complex.ofReal_im, le_rfl, ↓reduceIte, sub_self, Real.sqrt_zero, Complex.ofReal_zero,
    zero_div, one_mul, zero_mul, add_zero, add_self_div_two]

private lemma complex_sqrt_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.sqrt z ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.sqrt_eq_real_add_ite] at hre
  have hpos : 0 < Real.sqrt (‖z‖ + z.re) :=
    Real.sqrt_pos.mpr (by have := norm_nonneg z; linarith)
  split_ifs at hre <;> simp at hre <;> linarith

end Helpers

/-! ### 2. Explicit Lateral Measures and Their Laplace Transforms -/

section SymmetricLateralMeasures

/-- Lateral boundary measure $\boldsymbol{\pi}_+(du) = \pi_+(u)\mathbf{1}_{[0, \infty)}(u)\,du$
for $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ (`main.tex`, line 465). -/
def symmetricLateralMeasurePos : Measure ℝ :=
  (volume.restrict posAxis).withDensity (fun u ↦ ENNReal.ofReal (symmetricLateralDensity u))

/-- Lateral boundary measure $\boldsymbol{\pi}_-(du) = \pi_-(u)\mathbf{1}_{(-\infty, 0]}(u)\,du$
for $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ (`main.tex`, line 465). -/
def symmetricLateralMeasureNeg : Measure ℝ :=
  (volume.restrict negAxis).withDensity (fun u ↦ ENNReal.ofReal (symmetricLateralDensity u))

lemma symmetricLateralMeasurePos_def :
    symmetricLateralMeasurePos =
      (volume.restrict posAxis).withDensity
        (fun u ↦ ENNReal.ofReal (symmetricLateralDensity u)) := by rfl

lemma symmetricLateralMeasureNeg_def :
    symmetricLateralMeasureNeg =
      (volume.restrict negAxis).withDensity
        (fun u ↦ ENNReal.ofReal (symmetricLateralDensity u)) := by rfl

private lemma symmetricLateralDensity_nonneg (u : ℝ) : 0 ≤ symmetricLateralDensity u := by
  rw [symmetricLateralDensity_def]
  split_ifs
  · exact le_rfl
  · positivity

private lemma integrableOn_symmetricLateralDensity_pos :
    IntegrableOn symmetricLateralDensity posAxis := by
  rw [posAxis_def, IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have h1 := (integrableOn_rpow_mul_exp_neg (α := -(1 / 2 : ℝ)) (c := 1) (by norm_num)
    zero_lt_one).const_mul (2 * Real.sqrt Real.pi)⁻¹
  refine IntegrableOn.congr_fun h1 (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [symmetricLateralDensity_def, ite_eq_right hu.ne', abs_of_pos hu,
    Real.rpow_neg hu.le, Real.sqrt_eq_rpow u]
  norm_num
  ring

private lemma integrableOn_symmetricLateralDensity_neg :
    IntegrableOn symmetricLateralDensity negAxis := by
  rw [negAxis_def, IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    measurableEmbedding_neg (s := Ioi (0 : ℝ)) (f := symmetricLateralDensity)
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
  rw [hpre] at hmp
  have heq : symmetricLateralDensity = symmetricLateralDensity ∘ Neg.neg := by
    ext u; simp [symmetricLateralDensity_def]
  rw [heq]
  refine hmp.mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact integrableOn_symmetricLateralDensity_pos

instance instIsFiniteMeasureSymmetricLateralMeasurePos :
    IsFiniteMeasure symmetricLateralMeasurePos where
  measure_univ_lt_top := by
    rw [symmetricLateralMeasurePos, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrableOn_symmetricLateralDensity_pos
        (Eventually.of_forall fun u ↦ symmetricLateralDensity_nonneg u)]
    exact ENNReal.ofReal_lt_top

instance instIsFiniteMeasureSymmetricLateralMeasureNeg :
    IsFiniteMeasure symmetricLateralMeasureNeg where
  measure_univ_lt_top := by
    rw [symmetricLateralMeasureNeg, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrableOn_symmetricLateralDensity_neg
        (Eventually.of_forall fun u ↦ symmetricLateralDensity_nonneg u)]
    exact ENNReal.ofReal_lt_top

/-- Exact lateral Laplace transform $\phi_+(x) = \frac{1}{2\sqrt{1 - x}}$ of
`symmetricLateralMeasurePos` for $\mathrm{Re}(x) < 1$
(`arXiv:2604.27951v2`, Equation (17)). -/
theorem symmetricLateralMeasurePos_laplace {x : ℂ} (hx : x.re < 1) :
    lateralLaplacePos symmetricLateralMeasurePos x = 1 / (2 * Complex.sqrt (1 - x)) := by
  let U : Set ℂ := {z : ℂ | z.re < 1}
  have hU_open : IsOpen U := isOpen_Iio.preimage Complex.continuous_re
  have hU_conv : Convex ℝ U := (convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hmeas_w : Measurable (fun u : ℝ ↦ ENNReal.ofReal (symmetricLateralDensity u)) :=
    Measurable.ennreal_ofReal measurable_symmetricLateralDensity
  have hlhs_eq : ∀ z : ℂ, lateralLaplacePos symmetricLateralMeasurePos z =
      ∫ u in Ioi (0 : ℝ),
        (symmetricLateralDensity u : ℂ) * Complex.exp (z * (u : ℂ)) := by
    intro z
    rw [lateralLaplacePos_def, symmetricLateralMeasurePos,
      integral_withDensity_eq_integral_toReal_smul hmeas_w
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      posAxis_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [ENNReal.toReal_ofReal (symmetricLateralDensity_nonneg u), Complex.real_smul]
  have hlhs_diff : DifferentiableOn ℂ (lateralLaplacePos symmetricLateralMeasurePos) U := by
    intro x₀ (hx₀ : x₀.re < 1)
    set r : ℝ := (x₀.re + 1) / 2
    have hr_gt : x₀.re < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    set δ : ℝ := (r - x₀.re) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr_gt)
    rw [funext hlhs_eq]
    let bound : ℝ → ℝ := fun u ↦ |u| * Real.exp (r * u) * symmetricLateralDensity u
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
      have h1 := (integrableOn_rpow_mul_exp_neg (α := (1 / 2 : ℝ)) (c := 1 - r) (by norm_num)
        (by linarith)).const_mul (2 * Real.sqrt Real.pi)⁻¹
      refine IntegrableOn.congr_fun h1 (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp [bound]
      rw [symmetricLateralDensity_def, ite_eq_right hu.ne', abs_of_pos hu, ← Real.sqrt_eq_rpow]
      have hexp : Real.exp (-(1 - r) * u) = Real.exp (r * u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hsqr_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      field_simp [hsqr_ne]
      rw [Real.sq_sqrt hu.le]
    have hm_lat : AEStronglyMeasurable
        (fun u : ℝ ↦ (symmetricLateralDensity u : ℂ)) (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.measurable.comp
        measurable_symmetricLateralDensity).aestronglyMeasurable
    have h_meas_z : ∀ z : ℂ, AEStronglyMeasurable
        (fun u : ℝ ↦ (symmetricLateralDensity u : ℂ) * Complex.exp (z * (u : ℂ)))
        (volume.restrict (Ioi 0)) := fun z ↦
      hm_lat.mul
        (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (z * (u : ℂ))).aestronglyMeasurable
    have h_meas_d : AEStronglyMeasurable
        (fun u : ℝ ↦ (symmetricLateralDensity u : ℂ) * (Complex.exp (x₀ * (u : ℂ)) * (u : ℂ)))
        (volume.restrict (Ioi 0)) :=
      hm_lat.mul
        ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (x₀ * (u : ℂ))).aestronglyMeasurable.mul
          (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ)).aestronglyMeasurable)
    have h_hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x₀ hδ_pos)
      (Eventually.of_forall h_meas_z)
      (by
        have hdom : IntegrableOn (fun u : ℝ ↦ bound u + Real.exp 1 * symmetricLateralDensity u)
            (Ioi (0 : ℝ)) :=
          hbound_int.add
            ((integrableOn_symmetricLateralDensity_pos.mono_set Ioi_subset_Ici_self).const_mul
              (Real.exp 1))
        refine hdom.mono' (h_meas_z x₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        have hden0 := symmetricLateralDensity_nonneg u
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hden0, Complex.norm_exp]
        have hre : (x₀ * (u : ℂ)).re = x₀.re * u := by simp
        rw [hre]
        dsimp [bound]
        by_cases hu1 : 1 ≤ u
        · have habs1 : 1 ≤ |u| := by rwa [abs_of_pos hu]
          have hexp_le : Real.exp (x₀.re * u) ≤ Real.exp (r * u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hmul : symmetricLateralDensity u * Real.exp (x₀.re * u) ≤
              |u| * (symmetricLateralDensity u * Real.exp (r * u)) := by
            have h1 : 1 * (symmetricLateralDensity u * Real.exp (x₀.re * u)) ≤
                |u| * (symmetricLateralDensity u * Real.exp (r * u)) :=
              mul_le_mul habs1 (mul_le_mul_of_nonneg_left hexp_le hden0)
                (by positivity) (by positivity)
            linarith
          linarith [show 0 ≤ Real.exp 1 * symmetricLateralDensity u by positivity]
        · have hlt1 : u < 1 := lt_of_not_ge hu1
          have hexp_le : Real.exp (x₀.re * u) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hmul : symmetricLateralDensity u * Real.exp (x₀.re * u) ≤
              Real.exp 1 * symmetricLateralDensity u := by
            have := mul_le_mul_of_nonneg_left hexp_le hden0
            linarith
          linarith [show 0 ≤ |u| * Real.exp (r * u) * symmetricLateralDensity u by positivity])
      h_meas_d
      (?_)
      hbound_int
      (Eventually.of_forall fun u z _ ↦ by
        have hd1 : HasDerivAt (fun w : ℂ ↦ w * (u : ℂ)) (u : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (u : ℂ)
        convert ((Complex.hasDerivAt_exp _).comp z hd1).const_mul (symmetricLateralDensity u : ℂ)
          using 1
        ext w; dsimp [Function.comp])
    · exact h_hd.2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre_diff : z.re - x₀.re ≤ ‖z - x₀‖ := by
        simpa [Complex.sub_re] using (le_abs_self _).trans (Complex.abs_re_le_norm (z - x₀))
      have hz_le : z.re ≤ r := by dsimp [δ] at hz; linarith
      dsimp only [bound]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (symmetricLateralDensity_nonneg u),
        Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (z * (u : ℂ)).re = z.re * u := by simp
      rw [hre]
      calc symmetricLateralDensity u * (Real.exp (z.re * u) * |u|)
        _ ≤ symmetricLateralDensity u * (Real.exp (r * u) * |u|) := by
            gcongr
            exact symmetricLateralDensity_nonneg u
        _ = |u| * Real.exp (r * u) * symmetricLateralDensity u := by ring
  have hrhs_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (2 * Complex.sqrt (1 - z))) U := by
    intro z (hz : z.re < 1)
    have h1mz_re : 0 < (1 - z).re := by simp; linarith
    have h1mz_slit : 1 - z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl h1mz_re)
    have hsq_ne : Complex.sqrt (1 - z) ≠ 0 := complex_sqrt_ne_zero_of_re_pos h1mz_re
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
      (differentiableAt_const 1).sub differentiableAt_id
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (1 - w)) z :=
      (Complex.hasDerivAt_sqrt h1mz_slit).differentiableAt.comp z hd1
    exact ((differentiableAt_const (1 : ℂ)).div (hd2.const_mul 2)
      (mul_ne_zero (by norm_num) hsq_ne)).differentiableWithinAt
  have h_real : ∀ u ∈ Ioo (-1 : ℝ) 1,
      lateralLaplacePos symmetricLateralMeasurePos u = 1 / (2 * Complex.sqrt (1 - (u : ℂ))) := by
    intro u hu
    rw [hlhs_eq]
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have hint_fn : (fun s : ℝ ↦ (symmetricLateralDensity s : ℂ) * Complex.exp ((u : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ ((symmetricLateralDensity s * Real.exp (u * s) : ℝ) : ℂ) := by
      ext s; simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    have h_int_eq : (∫ s in Ioi (0 : ℝ),
        (symmetricLateralDensity s : ℂ) * Complex.exp ((u : ℂ) * (s : ℂ))) =
        ((∫ s in Ioi (0 : ℝ), symmetricLateralDensity s * Real.exp (u * s) : ℝ) : ℂ) := by
      rw [hint_fn]
      exact integral_ofReal (𝕜 := ℂ)
    rw [h_int_eq, symmetricLateralDensity_laplace_pos hu.2]
    push_cast
    rw [← complex_sqrt_ofReal_nonneg h1mu_pos.le, Complex.ofReal_sub, Complex.ofReal_one]
  exact eqOn_of_preconnected_of_real_Ioo' hU_conv.isPreconnected hU_open hlhs_diff hrhs_diff
    zero_lt_one (x₀ := 0) (by dsimp [U]; norm_num)
    (fun u hu ↦ h_real u (by simpa using hu)) hx

/-- Exact lateral Laplace transform $\phi_-(x) = \frac{1}{2\sqrt{1 + x}}$ of
`symmetricLateralMeasureNeg` for $\mathrm{Re}(x) > -1$
(`arXiv:2604.27951v2`, Equation (17)). -/
theorem symmetricLateralMeasureNeg_laplace {x : ℂ} (hx : -1 < x.re) :
    lateralLaplaceNeg symmetricLateralMeasureNeg x = 1 / (2 * Complex.sqrt (1 + x)) := by
  have hmeas_w : Measurable (fun u : ℝ ↦ ENNReal.ofReal (symmetricLateralDensity u)) :=
    Measurable.ennreal_ofReal measurable_symmetricLateralDensity
  have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    measurableEmbedding_neg
    (fun u : ℝ ↦ (symmetricLateralDensity u : ℂ) * Complex.exp ((-x) * (u : ℂ))) (Ioi (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
  rw [hpre] at hmp
  rw [lateralLaplaceNeg_def, symmetricLateralMeasureNeg,
    integral_withDensity_eq_integral_toReal_smul hmeas_w
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    negAxis_def, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  have heq : (∫ u in Iio (0 : ℝ),
      (ENNReal.ofReal (symmetricLateralDensity u)).toReal • Complex.exp (x * (u : ℂ))) =
      ∫ u in Iio (0 : ℝ),
        (symmetricLateralDensity (-u) : ℂ) * Complex.exp ((-x) * ((-u : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Iio fun u _ ↦ ?_
    rw [ENNReal.toReal_ofReal (symmetricLateralDensity_nonneg u), Complex.real_smul]
    have hsym : symmetricLateralDensity (-u) = symmetricLateralDensity u := by
      simp [symmetricLateralDensity_def]
    rw [hsym]
    congr 2; push_cast; ring
  rw [heq, hmp]
  have hpos := symmetricLateralMeasurePos_laplace (x := -x) (by simp; linarith)
  rw [lateralLaplacePos_def, symmetricLateralMeasurePos,
    integral_withDensity_eq_integral_toReal_smul hmeas_w
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    posAxis_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at hpos
  have hpos' : (∫ u in Ioi (0 : ℝ),
      (symmetricLateralDensity u : ℂ) * Complex.exp ((-x) * (u : ℂ))) =
      1 / (2 * Complex.sqrt (1 + x)) := by
    have h1 : (∫ u in Ioi (0 : ℝ),
        (ENNReal.ofReal (symmetricLateralDensity u)).toReal • Complex.exp ((-x) * (u : ℂ))) =
        ∫ u in Ioi (0 : ℝ), (symmetricLateralDensity u : ℂ) * Complex.exp ((-x) * (u : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [ENNReal.toReal_ofReal (symmetricLateralDensity_nonneg u), Complex.real_smul]
    rw [← h1, hpos, sub_neg_eq_add]
  exact hpos'

end SymmetricLateralMeasures

/-! ### 3. Real Bivariate Laplace Integral via Polar Coordinates and Arctan Substitution -/

section RealBivariateLaplace

private lemma gamma_three_halves_scaled {w : ℝ} (hw : 0 < w) :
    ∫ r in Ioi (0 : ℝ), Real.sqrt r * Real.exp (-w * r) =
      Real.sqrt Real.pi / (2 * w ^ ((3 : ℝ) / 2)) := by
  have hgam : Real.Gamma (3 / 2) = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ ((3 / 2 : ℝ) - 1) :=
    Real.Gamma_eq_integral (by norm_num)
  have hgam_val : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hgam_val] at hgam
  have h_img : (fun r : ℝ ↦ w * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hw hr
    · intro hs; refine ⟨s / w, div_pos hs hw, mul_div_cancel₀ s hw.ne'⟩
  have h_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ w * r) w (Ioi 0) r := by
    intro r _
    have hd : HasDerivAt (fun r : ℝ ↦ w * r) w r := by simpa using (hasDerivAt_id r).const_mul w
    exact hd.hasDerivWithinAt
  have h_inj : InjOn (fun r : ℝ ↦ w * r) (Ioi (0 : ℝ)) := fun a _ b _ h ↦ mul_left_cancel₀ hw.ne' h
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj
    (fun s : ℝ ↦ Real.exp (-s) * s ^ ((3 / 2 : ℝ) - 1))
  rw [h_img, ← hgam] at hcv
  have h_integrand : ∫ r in Ioi (0 : ℝ),
      |w| • (Real.exp (-(w * r)) * (w * r) ^ ((3 / 2 : ℝ) - 1)) =
      (w * w ^ ((1 / 2 : ℝ))) * ∫ r in Ioi (0 : ℝ), Real.sqrt r * Real.exp (-w * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [smul_eq_mul, abs_of_pos hw, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      Real.mul_rpow hw.le hr.le, Real.sqrt_eq_rpow r]
    norm_num
    ring
  rw [h_integrand] at hcv
  have hw_pow : w * w ^ ((1 / 2 : ℝ)) = w ^ ((3 : ℝ) / 2) := by
    conv_rhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one]
  rw [hw_pow] at hcv
  have hw32_ne : w ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  rw [eq_div_iff (mul_ne_zero (by norm_num) hw32_ne)]
  linarith

private lemma angular_arctan_reduction {x y : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (hy : y < 0) :
    (1 / Real.sqrt 2) *
      ∫ θ in Ioo (0 : ℝ) Real.pi,
        Real.cos (θ / 2 - Real.pi / 4) /
          (1 + Real.sin θ - x * Real.cos θ - y * Real.sin θ) ^ ((3 : ℝ) / 2) =
      ∫ t in (-1 : ℝ)..1,
        Real.sqrt 2 / ((2 - y) + 2 * x * t + y * t ^ 2) ^ ((3 : ℝ) / 2) := by
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t + Real.pi / 2
  let φ' : ℝ → ℝ := fun t ↦ 2 * (1 + t ^ 2)⁻¹
  have hφ_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Ioo (-1) 1) t := by
    intro t _
    have hd : HasDerivAt φ (φ' t) t := by
      convert ((Real.hasDerivAt_arctan t).const_mul 2).add_const (Real.pi / 2) using 1
      dsimp [φ']; ring
    exact hd.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (-1 : ℝ) 1) := by
    intro a _ b _ hab
    dsimp [φ] at hab
    exact Real.arctan_injective (by linarith)
  have hφ_img : φ '' Ioo (-1 : ℝ) 1 = Ioo (0 : ℝ) Real.pi := by
    ext θ; simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ha1 : -(Real.pi / 4) < Real.arctan t := by
        rw [← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_lt_arctan_iff.mpr ht1
      have ha2 : Real.arctan t < Real.pi / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_lt_arctan_iff.mpr ht2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hθ1, hθ2⟩
      set ψ : ℝ := (θ - Real.pi / 2) / 2
      have hψ1 : -(Real.pi / 2) < ψ := by dsimp [ψ]; linarith
      have hψ2 : ψ < Real.pi / 2 := by dsimp [ψ]; linarith
      have htan_lt : -1 < Real.tan ψ ∧ Real.tan ψ < 1 := by
        rcases le_or_gt 0 ψ with hψ0 | hψ0
        · have h1 : Real.tan ψ < 1 := by
            rw [← Real.tan_pi_div_four]
            exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hψ0 (by linarith [Real.pi_pos])
              (by dsimp [ψ]; linarith)
          have h2 : 0 ≤ Real.tan ψ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ0 (by linarith)
          exact ⟨by linarith, h1⟩
        · have h1 : -1 < Real.tan ψ := by
            have hneg_pos : 0 < -ψ := neg_pos.mpr hψ0
            have hlt : Real.tan (-ψ) < 1 := by
              rw [← Real.tan_pi_div_four]
              exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hneg_pos.le
                (by linarith [Real.pi_pos]) (by dsimp [ψ]; linarith)
            rw [Real.tan_neg] at hlt
            linarith
          have h2 : Real.tan ψ ≤ 0 := by
            have hnonneg : 0 ≤ Real.tan (-ψ) :=
              Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
            rw [Real.tan_neg] at hnonneg
            linarith
          exact ⟨h1, by linarith⟩
      refine ⟨Real.tan ψ, htan_lt, ?_⟩
      rw [Real.arctan_tan hψ1 hψ2]; dsimp [ψ]; ring
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj,
    ← integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t (ht : t ∈ Ioo (-1 : ℝ) 1) ↦ ?_
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have hsq1t2_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t2_pos
  have hφ'_pos : 0 < φ' t := by dsimp [φ']; positivity
  have hhalf : φ t / 2 - Real.pi / 4 = Real.arctan t := by dsimp [φ]; ring
  have hcos_half : Real.cos (φ t / 2 - Real.pi / 4) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [hhalf, Real.cos_arctan, one_div]
  have hcos_φ : Real.cos (φ t) = -2 * t / (1 + t ^ 2) := by
    dsimp [φ]
    rw [Real.cos_add_pi_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t2_pos.le
    field_simp [hsq1t2_pos.ne']
    rw [hsq]
  have hsin_φ : Real.sin (φ t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    dsimp [φ]
    rw [Real.sin_add_pi_div_two, Real.cos_two_mul, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t2_pos.le
    field_simp [hsq1t2_pos.ne']
    rw [hsq]; ring
  have hw_eq : 1 + Real.sin (φ t) - x * Real.cos (φ t) - y * Real.sin (φ t) =
      ((2 - y) + 2 * x * t + y * t ^ 2) / (1 + t ^ 2) := by
    rw [hcos_φ, hsin_φ]
    field_simp [h1t2_pos.ne']
    ring
  have hQ_pos : 0 < (2 - y) + 2 * x * t + y * t ^ 2 := by
    have h1 : (2 - y) + 2 * x * t + y * t ^ 2 =
        (1 - y) * (1 - t ^ 2) + ((1 + x * t) ^ 2 + (1 - x ^ 2) * t ^ 2) := by ring
    have hlt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith
    rw [h1]
    nlinarith [sq_nonneg (1 + x * t), sq_nonneg t]
  rw [smul_eq_mul, abs_of_pos hφ'_pos, hcos_half, hw_eq,
    Real.div_rpow hQ_pos.le h1t2_pos.le]
  have hpow1t2 : (1 + t ^ 2) ^ ((3 : ℝ) / 2) = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h1t2_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow1t2]
  dsimp [φ']
  have hden_ne : ((2 - y) + 2 * x * t + y * t ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hQ_pos _).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsq2_ne, h1t2_pos.ne', hsq1t2_pos.ne', hden_ne]
  rw [Real.sq_sqrt (by norm_num)]

private lemma angular_rational_integral {x y : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (hy : y < 0) :
    ∫ t in (-1 : ℝ)..1,
      Real.sqrt 2 / ((2 - y) + 2 * x * t + y * t ^ 2) ^ ((3 : ℝ) / 2) =
      (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 + x)) /
        (1 + Real.sqrt (1 - x ^ 2) - y) := by
  let Q : ℝ → ℝ := fun t ↦ (2 - y) + 2 * x * t + y * t ^ 2
  have hQ_pos : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < Q t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    dsimp [Q]
    have h1 : (2 - y) + 2 * x * t + y * t ^ 2 =
        (1 - y) * (1 - t ^ 2) + ((1 + x * t) ^ 2 + (1 - x ^ 2) * t ^ 2) := by ring
    have hle : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith
    rw [h1]
    nlinarith [sq_nonneg (1 + x * t), sq_nonneg t]
  let D : ℝ := (1 - x ^ 2) - (1 - y) ^ 2
  have hD_neg : D < 0 := by
    dsimp [D]
    have h1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have h2 : 1 < (1 - y) ^ 2 := by nlinarith
    linarith
  let F : ℝ → ℝ := fun t ↦ Real.sqrt 2 * (y * t + x) / (D * Real.sqrt (Q t))
  have hF_deriv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.sqrt 2 / (Q t) ^ ((3 : ℝ) / 2)) t := by
    intro t ht
    have hQt := hQ_pos t ht
    have hQ_deriv : HasDerivAt Q (2 * (y * t + x)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 - y) + 2 * x * s + y * s ^ 2)
          (0 + 2 * x * 1 + y * (2 * t ^ 1)) t :=
        ((hasDerivAt_const t (2 - y)).add ((hasDerivAt_id t).const_mul (2 * x))).add
          ((hasDerivAt_pow 2 t).const_mul y)
      convert h1 using 1
      ring
    have hsq_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (Q s))
        ((2 * (y * t + x)) / (2 * Real.sqrt (Q t))) t := by
      refine ((Real.hasDerivAt_sqrt hQt.ne').comp t hQ_deriv).congr_deriv ?_
      rw [div_eq_mul_inv]; ring
    have hnum_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * (y * s + x)) (Real.sqrt 2 * y) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * (y * s + x))
          (Real.sqrt 2 * (y * 1 + 0)) t :=
        (((hasDerivAt_id t).const_mul y).add (hasDerivAt_const t x)).const_mul (Real.sqrt 2)
      convert h1 using 1; ring
    have hden_ne : D * Real.sqrt (Q t) ≠ 0 :=
      mul_ne_zero hD_neg.ne (Real.sqrt_pos.mpr hQt).ne'
    have hq := hnum_deriv.div (hsq_deriv.const_mul D) hden_ne
    refine hq.congr_deriv ?_
    have hsq_sq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt hQt.le
    have hQ_pow : (Q t) ^ ((3 : ℝ) / 2) = Q t * Real.sqrt (Q t) := by
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hQt,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hQ_pow]
    have hsq_ne : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr hQt).ne'
    field_simp [hD_neg.ne, hQt.ne', hsq_ne]
    rw [hsq_sq]
    dsimp [D, Q]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv ?_]
  swap
  · refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div ?_ (fun t ht ↦ (Real.rpow_pos_of_pos (hQ_pos t ht) _).ne')
    exact (Continuous.rpow_const (by dsimp [Q]; fun_prop)
      (fun _ ↦ Or.inr (by norm_num))).continuousOn
  have hQ1 : Q 1 = 2 * (1 + x) := by dsimp [Q]; ring
  have hQm1 : Q (-1) = 2 * (1 - x) := by dsimp [Q]; ring
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have h1mx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hsq1 : Real.sqrt (Q 1) = Real.sqrt 2 * Real.sqrt (1 + x) := by
    rw [hQ1, Real.sqrt_mul (by norm_num)]
  have hsqm1 : Real.sqrt (Q (-1)) = Real.sqrt 2 * Real.sqrt (1 - x) := by
    rw [hQm1, Real.sqrt_mul (by norm_num)]
  have hD_fact : D = (Real.sqrt (1 - x ^ 2) - (1 - y)) * (Real.sqrt (1 - x ^ 2) + (1 - y)) := by
    have h1 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2_pos.le
    dsimp [D]
    linear_combination -h1
  have hfac1 : Real.sqrt (1 - x ^ 2) - (1 - y) ≠ 0 := by
    have h1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
    linarith
  have hfac2 : 1 + Real.sqrt (1 - x ^ 2) - y ≠ 0 := by
    have := Real.sqrt_nonneg (1 - x ^ 2); linarith
  have hprod_sqrt : Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - x) * Real.sqrt (1 + x) := by
    rw [← Real.sqrt_mul h1mx_pos.le]; congr 1; ring
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqp_ne : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr h1px_pos).ne'
  have hsqm_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1mx_pos).ne'
  dsimp [F]
  rw [hsq1, hsqm1, hD_fact]
  have hfac2' : Real.sqrt (1 - x ^ 2) + (1 - y) = 1 + Real.sqrt (1 - x ^ 2) - y := by ring
  rw [hfac2']
  field_simp [hfac1, hfac2, hsq2_ne, hsqp_ne, hsqm_ne]
  rw [hprod_sqrt]
  linear_combination -(Real.sqrt (1 - x)) * Real.mul_self_sqrt h1px_pos.le -
    (Real.sqrt (1 + x)) * Real.mul_self_sqrt h1mx_pos.le

private lemma symmetricDensity_real_bivariateLaplace {x y : ℝ}
    (hx1 : -1 < x) (hx2 : x < 1) (hy : y < 0) :
    ∫ p : ℝ × ℝ, Real.exp (x * p.1 + y * p.2) * symmetricDensity p.1 p.2 =
      (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 + x)) /
        (1 + Real.sqrt (1 - x ^ 2) - y) := by
  rw [← integral_comp_polarCoord_symm]
  let g : ℝ × ℝ → ℝ := fun q ↦
    q.1 * (Real.exp (x * (q.1 * Real.cos q.2) + y * (q.1 * Real.sin q.2)) *
      symmetricDensity (q.1 * Real.cos q.2) (q.1 * Real.sin q.2))
  have htarget_eq :
      (∫ q in polarCoord.target, q.1 •
        (Real.exp (x * (polarCoord.symm q).1 + y * (polarCoord.symm q).2) *
          symmetricDensity (polarCoord.symm q).1 (polarCoord.symm q).2)) =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi, g q := by
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    congr 1
    ext ⟨r, θ⟩
    simp only [polarCoord_target, polarCoord_symm_apply, smul_eq_mul, indicator, mem_prod, mem_Ioi,
      mem_Ioo, g]
    by_cases hr : 0 < r
    · by_cases hθ : 0 < θ ∧ θ < Real.pi
      · simp [hr, hθ.1, hθ.2, show -Real.pi < θ by linarith [Real.pi_pos]]
      · by_cases hθ_range : -Real.pi < θ ∧ θ < Real.pi
        · have hle0 : θ ≤ 0 := by
            by_contra hgt; exact hθ ⟨not_le.mp hgt, hθ_range.2⟩
          have hsin_nonpos : Real.sin θ ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hθ_range.1.le
          have hv_nonpos : ¬ (0 < r * Real.sin θ) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hsin_nonpos)
          simp [hr, hθ, symmetricDensity_def, hv_nonpos]
        · simp [hr, hθ, hθ_range]
    · simp [hr]
  rw [htarget_eq]
  let w : ℝ → ℝ := fun θ ↦ 1 + Real.sin θ - x * Real.cos θ - y * Real.sin θ
  have hw_ge : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 1 - |x| ≤ w θ := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos_le : x * Real.cos θ ≤ |x| := by
      calc x * Real.cos θ ≤ |x * Real.cos θ| := le_abs_self _
        _ = |x| * |Real.cos θ| := abs_mul x _
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg x)
        _ = |x| := mul_one _
    dsimp [w]
    nlinarith
  have hc_pos : 0 < 1 - |x| := sub_pos.mpr (abs_lt.mpr ⟨hx1, hx2⟩)
  have hw_pos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < w θ := fun θ hθ ↦ lt_of_lt_of_le hc_pos (hw_ge θ hθ)
  let h : ℝ × ℝ → ℝ := fun q ↦
    (Real.sqrt (2 / Real.pi) * Real.cos (q.2 / 2 - Real.pi / 4)) *
      (Real.sqrt q.1 * Real.exp (-w q.2 * q.1))
  have hg_eq_h : EqOn g h (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr : 0 < r, hθ : θ ∈ Ioo (0 : ℝ) Real.pi⟩
    dsimp [g, h]
    rw [symmetricDensity_polar hr hθ]
    have hsq_r : r * Real.sqrt (2 / (Real.pi * r)) = Real.sqrt (2 / Real.pi) * Real.sqrt r := by
      have h1 : 2 / (Real.pi * r) = (2 / Real.pi) * r⁻¹ := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_inv]
      have hsqr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      field_simp [hsqr_ne]
      rw [Real.sq_sqrt hr.le]
    have hexp_comb :
        Real.exp (x * (r * Real.cos θ) + y * (r * Real.sin θ)) *
          Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2) =
        Real.exp (-w θ * r) := by
      rw [← Real.exp_add]
      congr 1
      have hhalf : 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 = 1 + Real.sin θ := by
        have h1 := Real.cos_two_mul (θ / 2 - Real.pi / 4)
        have h2 : 2 * (θ / 2 - Real.pi / 4) = θ - Real.pi / 2 := by ring
        rw [h2, Real.cos_sub_pi_div_two] at h1
        linarith
      dsimp [w]
      calc x * (r * Real.cos θ) + y * (r * Real.sin θ) +
            -2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2
        _ = x * r * Real.cos θ + y * r * Real.sin θ -
              r * (2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by ring
        _ = x * r * Real.cos θ + y * r * Real.sin θ - r * (1 + Real.sin θ) := by rw [hhalf]
        _ = -(1 + Real.sin θ - x * Real.cos θ - y * Real.sin θ) * r := by ring
    calc r * (Real.exp (x * (r * Real.cos θ) + y * (r * Real.sin θ)) *
          (Real.sqrt (2 / (Real.pi * r)) * Real.cos (θ / 2 - Real.pi / 4) *
            Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2)))
      _ = (r * Real.sqrt (2 / (Real.pi * r))) * Real.cos (θ / 2 - Real.pi / 4) *
            (Real.exp (x * (r * Real.cos θ) + y * (r * Real.sin θ)) *
              Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2)) := by ring
      _ = (Real.sqrt (2 / Real.pi) * Real.sqrt r) * Real.cos (θ / 2 - Real.pi / 4) *
            Real.exp (-w θ * r) := by rw [hsq_r, hexp_comb]
      _ = (Real.sqrt (2 / Real.pi) * Real.cos (θ / 2 - Real.pi / 4)) *
            (Real.sqrt r * Real.exp (-w θ * r)) := by ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hg_eq_h]
  have hh_int : IntegrableOn h (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) := by
    have hdom : IntegrableOn
        (fun q : ℝ × ℝ ↦ Real.sqrt (2 / Real.pi) * (Real.sqrt q.1 * Real.exp (-(1 - |x|) * q.1)))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) := by
      have h1 := IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg (α := (1 / 2 : ℝ)) (c := 1 - |x|) (by norm_num)
          hc_pos).const_mul (Real.sqrt (2 / Real.pi)))
        (fun r (hr : 0 < r) ↦ by rw [← Real.sqrt_eq_rpow r]) measurableSet_Ioi
      have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) Real.pi) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (h1.mul_prod h2).congr (Eventually.of_forall fun q ↦ by simp)
    refine hdom.mono' (by dsimp [h, w]; fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    rcases hq with ⟨hr : 0 < q.1, hθ : q.2 ∈ Ioo (0 : ℝ) Real.pi⟩
    have hcos_nonneg : 0 ≤ Real.cos (q.2 / 2 - Real.pi / 4) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]
    have hnonneg : 0 ≤ h q := by
      dsimp [h]; positivity
    rw [Real.norm_of_nonneg hnonneg]
    dsimp [h]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      nlinarith [hw_ge q.2 hθ]
  have hh_prod : Integrable (Function.uncurry fun r θ ↦ h (r, θ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hh_int
  rw [Measure.volume_eq_prod, setIntegral_prod h hh_int,
    MeasureTheory.integral_integral_swap hh_prod]
  have h_inner : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      (∫ r in Ioi (0 : ℝ), h (r, θ)) =
        (1 / Real.sqrt 2) *
          (Real.cos (θ / 2 - Real.pi / 4) / (w θ) ^ ((3 : ℝ) / 2)) := by
    intro θ hθ
    dsimp [h]
    rw [integral_const_mul, gamma_three_halves_scaled (hw_pos θ hθ),
      Real.sqrt_div (by norm_num)]
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hw32_ne : (w θ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (hw_pos θ hθ) _).ne'
    field_simp [hsqpi_ne, hsq2_ne, hw32_ne]
    rw [Real.sq_sqrt (by norm_num)]
  rw [setIntegral_congr_fun measurableSet_Ioo h_inner, integral_const_mul,
    angular_arctan_reduction hx1 hx2 hy, angular_rational_integral hx1 hx2 hy]

end RealBivariateLaplace

/-! ### 4. Analytic Continuation and Kernel Functional Equation Verification -/

section ComplexBivariateLaplace

private lemma integrable_norm_mul_exp_symmetricDensity {r y : ℝ} (hr : r < 1) (hy : y < 0) :
    Integrable
      (fun p : ℝ × ℝ ↦ |p.1| * Real.exp (r * |p.1| + y * p.2) * symmetricDensity p.1 p.2) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ |p.1| * Real.exp (r * |p.1| + y * p.2) * symmetricDensity p.1 p.2
  have hf_meas : Measurable f := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ |p.1| * Real.exp (r * |p.1| + y * p.2)) := by fun_prop
    exact hm.mul measurable_symmetricDensity
  have hf_nonneg : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p ↦ by
    have := symmetricDensity_nonneg p.1 p.2; dsimp [f]; positivity
  have hc_pos : 0 < 1 - max r 0 := by
    have : max r 0 < 1 := max_lt hr zero_lt_one
    linarith
  have h_polar_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ q.1 * f (polarCoord.symm q))
      polarCoord.target := by
    rw [polarCoord_target]
    have h_eq : EqOn
        (fun q : ℝ × ℝ ↦ q.1 * f (polarCoord.symm q))
        (indicator (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi)
          (fun q : ℝ × ℝ ↦ q.1 * f (polarCoord.symm q)))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      rintro ⟨ρ, θ⟩ ⟨hρ : 0 < ρ, hθ : θ ∈ Ioo (-Real.pi) Real.pi⟩
      by_cases hθ0 : 0 < θ
      · simp [indicator, hρ, hθ0, hθ.2]
      · have hsin_nonpos : Real.sin θ ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hθ0) hθ.1.le
        have hv : ¬ (0 < ρ * Real.sin θ) :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.le hsin_nonpos)
        simp [f, polarCoord_symm_apply, indicator, hρ, hθ0, symmetricDensity_def, hv]
    have hinter : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) ∩
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) = Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi :=
      inter_eq_left.mpr (prod_mono_right (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl))
    rw [integrableOn_congr_fun h_eq (measurableSet_Ioi.prod measurableSet_Ioo),
      integrableOn_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet,
      hinter]
    let c := 1 - max r 0
    have hdom : IntegrableOn
        (fun q : ℝ × ℝ ↦ Real.sqrt (2 / Real.pi) * (q.1 ^ ((3 : ℝ) / 2) * Real.exp (-c * q.1)))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) := by
      have h1 := (integrableOn_rpow_mul_exp_neg (α := (3 : ℝ) / 2) (c := c) (by norm_num)
        hc_pos).const_mul (Real.sqrt (2 / Real.pi))
      have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) Real.pi) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (h1.mul_prod h2).congr (Eventually.of_forall fun q ↦ by simp)
    have hm_prod : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ q.1 * f (polarCoord.symm q))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi)) :=
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.1).aestronglyMeasurable.mul
        (hf_meas.comp continuous_polarCoord_symm.measurable).aestronglyMeasurable
    refine hdom.mono' hm_prod ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    rcases hq with ⟨hρ : 0 < q.1, hθ : q.2 ∈ Ioo (0 : ℝ) Real.pi⟩
    have hnonneg : 0 ≤ q.1 * f (polarCoord.symm q) := mul_nonneg hρ.le (hf_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    dsimp [f]
    rw [polarCoord_symm_apply, symmetricDensity_polar hρ hθ]
    have hcos_nonneg : 0 ≤ Real.cos (q.2 / 2 - Real.pi / 4) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]
    have habs_le : |q.1 * Real.cos q.2| ≤ q.1 := by
      rw [abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (Real.abs_cos_le_one q.2)
    have hsin_pos : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hexp_le : r * |q.1 * Real.cos q.2| + y * (q.1 * Real.sin q.2) +
        -2 * q.1 * Real.cos (q.2 / 2 - Real.pi / 4) ^ 2 ≤ -c * q.1 := by
      have hhalf : 2 * Real.cos (q.2 / 2 - Real.pi / 4) ^ 2 = 1 + Real.sin q.2 := by
        have h1 := Real.cos_two_mul (q.2 / 2 - Real.pi / 4)
        have h2 : 2 * (q.2 / 2 - Real.pi / 4) = q.2 - Real.pi / 2 := by ring
        rw [h2, Real.cos_sub_pi_div_two] at h1
        linarith
      have hr_le : r * |q.1 * Real.cos q.2| ≤ max r 0 * q.1 :=
        mul_le_mul (le_max_left r 0) habs_le (abs_nonneg _) (le_max_right r 0)
      have hy_nonpos : y * (q.1 * Real.sin q.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hy.le (mul_pos hρ hsin_pos).le
      dsimp [c]
      nlinarith [mul_pos hρ hsin_pos]
    have hpow_eq : q.1 * (q.1 * Real.sqrt (2 / (Real.pi * q.1))) =
        Real.sqrt (2 / Real.pi) * q.1 ^ ((3 : ℝ) / 2) := by
      have h1 : 2 / (Real.pi * q.1) = (2 / Real.pi) * q.1⁻¹ := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_inv]
      have hpow : q.1 ^ ((3 : ℝ) / 2) = q.1 * Real.sqrt q.1 := by
        conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hρ,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      have hsqr_ne : Real.sqrt q.1 ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      field_simp [hsqr_ne]
      rw [Real.sq_sqrt hρ.le]
    have hcos_part : Real.sqrt (2 / (Real.pi * q.1)) * Real.cos (q.2 / 2 - Real.pi / 4) ≤
        Real.sqrt (2 / (Real.pi * q.1)) :=
      mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    calc q.1 * (|q.1 * Real.cos q.2| *
          Real.exp (r * |q.1 * Real.cos q.2| + y * (q.1 * Real.sin q.2)) *
          (Real.sqrt (2 / (Real.pi * q.1)) * Real.cos (q.2 / 2 - Real.pi / 4) *
            Real.exp (-2 * q.1 * Real.cos (q.2 / 2 - Real.pi / 4) ^ 2)))
      _ = q.1 * (|q.1 * Real.cos q.2| *
            (Real.sqrt (2 / (Real.pi * q.1)) * Real.cos (q.2 / 2 - Real.pi / 4)) *
            Real.exp (r * |q.1 * Real.cos q.2| + y * (q.1 * Real.sin q.2) +
              -2 * q.1 * Real.cos (q.2 / 2 - Real.pi / 4) ^ 2)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ q.1 * (q.1 * Real.sqrt (2 / (Real.pi * q.1)) * Real.exp (-c * q.1)) := by
          have hexp_mon :
              Real.exp (r * |q.1 * Real.cos q.2| + y * (q.1 * Real.sin q.2) +
                -2 * q.1 * Real.cos (q.2 / 2 - Real.pi / 4) ^ 2) ≤ Real.exp (-c * q.1) :=
            Real.exp_le_exp.mpr hexp_le
          gcongr
      _ = (q.1 * (q.1 * Real.sqrt (2 / (Real.pi * q.1)))) * Real.exp (-c * q.1) := by ring
      _ = (Real.sqrt (2 / Real.pi) * q.1 ^ ((3 : ℝ) / 2)) * Real.exp (-c * q.1) := by rw [hpow_eq]
      _ = Real.sqrt (2 / Real.pi) * (q.1 ^ ((3 : ℝ) / 2) * Real.exp (-c * q.1)) := by ring
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nonneg),
    ← lintegral_comp_polarCoord_symm]
  have h_lint_eq : (∫⁻ q in polarCoord.target,
      ENNReal.ofReal q.1 • ENNReal.ofReal (f (polarCoord.symm q))) =
      ∫⁻ q in polarCoord.target, ENNReal.ofReal (q.1 * f (polarCoord.symm q)) := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet (fun q hq ↦ ?_)
    rw [polarCoord_target, mem_prod, mem_Ioi] at hq
    rw [smul_eq_mul, ENNReal.ofReal_mul hq.1.le]
  have h_pos_target :
      ∀ᵐ q ∂(volume.restrict polarCoord.target), 0 ≤ q.1 * f (polarCoord.symm q) := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with q hq
    rw [polarCoord_target, mem_prod, mem_Ioi] at hq
    exact mul_nonneg hq.1.le (hf_nonneg _)
  rw [h_lint_eq, ← hasFiniteIntegral_iff_ofReal h_pos_target]
  exact h_polar_int.2

/-- Proposition 3.7 (`arXiv:2604.27951v2`, Equation (18)): the bivariate
Laplace transform of the explicit stationary probability measure `symmetricStationaryMeasure`
along the imaginary slice $x = it$ ($t \in \mathbb{R}$, $\mathrm{Re}(y) \le 0$) equals
`symmetricClosedFormLaplace (Complex.I * t) y`. -/
theorem symmetricStationaryMeasure_bivariateLaplace (t : ℝ) {y : ℂ} (hy : y.re ≤ 0) :
    bivariateLaplace symmetricStationaryMeasure (Complex.I * t) y =
      symmetricClosedFormLaplace (Complex.I * t) y := by
  have hm_complex : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (symmetricDensity p.1 p.2 : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp measurable_symmetricDensity).aestronglyMeasurable
  have hmeas_w : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (symmetricDensity p.1 p.2)) :=
    Measurable.ennreal_ofReal measurable_symmetricDensity
  -- Step 1: Real `y₀ < 0` and complex `x` in the open strip `|x.re| < 1`.
  have h_real_y : ∀ y₀ : ℝ, y₀ < 0 →
      bivariateLaplace symmetricStationaryMeasure (Complex.I * t) y₀ =
        symmetricClosedFormLaplace (Complex.I * t) y₀ := by
    intro y₀ hy₀
    let Ux : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 1}
    have hUx_open : IsOpen Ux :=
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage Complex.continuous_re
    have hUx_conv : Convex ℝ Ux :=
      (convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
    have h_eq_vol : ∀ z : ℂ, bivariateLaplace symmetricStationaryMeasure z y₀ =
        ∫ p : ℝ × ℝ,
          ((symmetricDensity p.1 p.2 : ℂ) *
            Complex.exp (z * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ))) := by
      intro z
      rw [bivariateLaplace_def]
      rw [symmetricStationaryMeasure_def,
        integral_withDensity_eq_integral_toReal_smul hmeas_w
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (symmetricDensity_nonneg p.1 p.2), Complex.real_smul]
    have hlhs_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ bivariateLaplace symmetricStationaryMeasure z y₀) Ux := by
      intro x₀ hx₀
      set r : ℝ := (|x₀.re| + 1) / 2
      have hr_gt : |x₀.re| < r := by
        have : |x₀.re| < 1 := abs_lt.mpr hx₀
        dsimp [r]; linarith
      have hr_lt : r < 1 := by
        have : |x₀.re| < 1 := abs_lt.mpr hx₀
        dsimp [r]; linarith
      have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr_gt
      set δ : ℝ := (r - |x₀.re|) / 2
      have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr_gt)
      rw [funext h_eq_vol]
      let bound : ℝ × ℝ → ℝ := fun p ↦
        |p.1| * Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2
      have hbound_int : Integrable bound := integrable_norm_mul_exp_symmetricDensity hr_lt hy₀
      have h_ball : ∀ z ∈ Metric.ball x₀ δ, |z.re| ≤ r := by
        intro z hz
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have hre_diff : |z.re - x₀.re| ≤ ‖z - x₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - x₀)
        have h1 : |z.re| ≤ |x₀.re| + ‖z - x₀‖ := by
          calc |z.re| = |(z.re - x₀.re) + x₀.re| := by ring_nf
            _ ≤ |z.re - x₀.re| + |x₀.re| := abs_add_le _ _
            _ ≤ |x₀.re| + ‖z - x₀‖ := by linarith
        dsimp [δ] at hz
        linarith
      have h_meas_z : ∀ z : ℂ, AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦
            (symmetricDensity p.1 p.2 : ℂ) * Complex.exp (z * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ)))
          volume := fun z ↦
        hm_complex.mul
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (z * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ))).aestronglyMeasurable
      have h_meas_d : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦
            (symmetricDensity p.1 p.2 : ℂ) *
              (Complex.exp (x₀ * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ)) * (p.1 : ℂ)))
          volume :=
        hm_complex.mul
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (x₀ * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ))).aestronglyMeasurable.mul
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ)).aestronglyMeasurable)
      have h_hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds x₀ hδ_pos)
        (Eventually.of_forall h_meas_z)
        (by
          have h0 : Integrable (fun p : ℝ × ℝ ↦
              Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2) := by
            have hdom : Integrable
                (fun p : ℝ × ℝ ↦ bound p + Real.exp 1 * symmetricDensity p.1 p.2) :=
              hbound_int.add (symmetricDensity_integrable.const_mul (Real.exp 1))
            refine hdom.mono'
              ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
                Real.exp (r * |p.1| + y₀ * p.2)).aestronglyMeasurable.mul
                measurable_symmetricDensity.aestronglyMeasurable)
              (Eventually.of_forall fun p ↦ ?_)
            have hd_nonneg := symmetricDensity_nonneg p.1 p.2
            rw [Real.norm_of_nonneg (by positivity)]
            dsimp [bound]
            by_cases hp1 : 1 ≤ |p.1|
            · have hmul :
                  1 * (Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2) ≤
                    |p.1| * (Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2) :=
                mul_le_mul_of_nonneg_right hp1 (by positivity)
              linarith [show 0 ≤ Real.exp 1 * symmetricDensity p.1 p.2 by positivity]
            · have hlt1 : |p.1| < 1 := lt_of_not_ge hp1
              by_cases hp2 : 0 < p.2
              · have hy_le0 : y₀ * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy₀.le hp2.le
                have hexp1 : Real.exp (r * |p.1| + y₀ * p.2) ≤ Real.exp 1 :=
                  Real.exp_le_exp.mpr (by nlinarith)
                have hmul : Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2 ≤
                    Real.exp 1 * symmetricDensity p.1 p.2 :=
                  mul_le_mul_of_nonneg_right hexp1 hd_nonneg
                linarith [show 0 ≤ |p.1| * Real.exp (r * |p.1| + y₀ * p.2) *
                  symmetricDensity p.1 p.2 by positivity]
              · have h0d : symmetricDensity p.1 p.2 = 0 := by simp [symmetricDensity_def, hp2]
                simp [h0d]
          refine h0.mono' (h_meas_z x₀) (Eventually.of_forall fun p ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmetricDensity_nonneg p.1 p.2),
            Complex.norm_exp]
          have hre : (x₀ * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ)).re = x₀.re * p.1 + y₀ * p.2 := by simp
          rw [hre, mul_comm (symmetricDensity p.1 p.2)]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (symmetricDensity_nonneg _ _)
          have h1 : x₀.re * p.1 ≤ |x₀.re| * |p.1| := by
            calc x₀.re * p.1 ≤ |x₀.re * p.1| := le_abs_self _
              _ = |x₀.re| * |p.1| := abs_mul _ _
          nlinarith [abs_nonneg p.1])
        h_meas_d
        (?_)
        hbound_int
        (Eventually.of_forall fun p z _ ↦ by
          have hd1 : HasDerivAt (fun w : ℂ ↦ w * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ)) (p.1 : ℂ) z := by
            simpa using ((hasDerivAt_id z).mul_const (p.1 : ℂ)).add_const ((y₀ : ℂ) * (p.2 : ℂ))
          convert ((Complex.hasDerivAt_exp _).comp z hd1).const_mul (symmetricDensity p.1 p.2 : ℂ)
            using 1
          ext w; dsimp [Function.comp])
      · exact h_hd.2.differentiableAt.differentiableWithinAt
      · filter_upwards with p z hz
        dsimp only [bound]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (symmetricDensity_nonneg p.1 p.2),
          Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (z * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ)).re = z.re * p.1 + y₀ * p.2 := by simp
        rw [hre]
        have hz_le := h_ball z hz
        have h1 : z.re * p.1 ≤ r * |p.1| := by
          calc z.re * p.1 ≤ |z.re * p.1| := le_abs_self _
            _ = |z.re| * |p.1| := abs_mul _ _
            _ ≤ r * |p.1| := mul_le_mul_of_nonneg_right hz_le (abs_nonneg _)
        calc symmetricDensity p.1 p.2 * (Real.exp (z.re * p.1 + y₀ * p.2) * |p.1|)
          _ ≤ symmetricDensity p.1 p.2 * (Real.exp (r * |p.1| + y₀ * p.2) * |p.1|) := by
              gcongr
              exact symmetricDensity_nonneg p.1 p.2
          _ = |p.1| * Real.exp (r * |p.1| + y₀ * p.2) * symmetricDensity p.1 p.2 := by ring
    have hrhs_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ symmetricClosedFormLaplace z y₀) Ux := by
      intro z hz
      simp_rw [symmetricClosedFormLaplace_def]
      have h1mz_re : 0 < (1 - z).re := by simp; linarith [hz.2]
      have h1pz_re : 0 < (1 + z).re := by simp; linarith [hz.1]
      have h1mz_slit : 1 - z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl h1mz_re)
      have h1pz_slit : 1 + z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl h1pz_re)
      have h1mz2_re : 0 < (1 - z ^ 2).re := by
        have hre : (1 - z ^ 2).re = 1 - z.re ^ 2 + z.im ^ 2 := by simp [sq]; ring
        rw [hre]; nlinarith [hz.1, hz.2, sq_nonneg z.im]
      have h1mz2_slit : 1 - z ^ 2 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl h1mz2_re)
      have hsq_pos : ∀ w : ℂ, 0 ≤ (Complex.sqrt w).re := by
        intro w
        rw [Complex.sqrt_eq_real_add_ite]
        split_ifs <;> simp only [add_re, ofReal_re, mul_re, mul_im, one_im, neg_im, I_re, mul_zero,
        ofReal_im, I_im, mul_one, zero_mul, neg_zero, sub_zero, add_zero, Real.sqrt_nonneg]
      have hden_ne : 1 + Complex.sqrt (1 - z ^ 2) - (y₀ : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, add_re, one_re, ofReal_re, zero_re] at hre
        linarith [hsq_pos (1 - z ^ 2)]
      have hd_1mz : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (1 - w)) z :=
        (Complex.hasDerivAt_sqrt h1mz_slit).differentiableAt.comp z
          ((differentiableAt_const 1).sub differentiableAt_id)
      have hd_1pz : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (1 + w)) z :=
        (Complex.hasDerivAt_sqrt h1pz_slit).differentiableAt.comp z
          ((differentiableAt_const 1).add differentiableAt_id)
      have hd_1mz2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (1 - w ^ 2)) z :=
        (Complex.hasDerivAt_sqrt h1mz2_slit).differentiableAt.comp z
          ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2))
      have hsq1_ne : Complex.sqrt (1 - z) ≠ 0 := complex_sqrt_ne_zero_of_re_pos h1mz_re
      have hsq2_ne : Complex.sqrt (1 + z) ≠ 0 := complex_sqrt_ne_zero_of_re_pos h1pz_re
      have hnum_diff : DifferentiableAt ℂ
          (fun w : ℂ ↦ 1 / Complex.sqrt (1 - w) + 1 / Complex.sqrt (1 + w)) z :=
        ((differentiableAt_const 1).div hd_1mz hsq1_ne).add
          ((differentiableAt_const 1).div hd_1pz hsq2_ne)
      have hden_diff : DifferentiableAt ℂ
          (fun w : ℂ ↦ 1 + Complex.sqrt (1 - w ^ 2) - (y₀ : ℂ)) z :=
        ((differentiableAt_const 1).add hd_1mz2).sub (differentiableAt_const _)
      exact (hnum_diff.div hden_diff hden_ne).differentiableWithinAt
    have h_real : ∀ x ∈ Ioo (-1 : ℝ) 1,
        bivariateLaplace symmetricStationaryMeasure (x : ℂ) y₀ =
          symmetricClosedFormLaplace (x : ℂ) y₀ := by
      intro x hx
      rw [h_eq_vol (x : ℂ), symmetricClosedFormLaplace_def]
      have hint_fn : (fun p : ℝ × ℝ ↦
          (symmetricDensity p.1 p.2 : ℂ) *
            Complex.exp ((x : ℂ) * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ))) =
          fun p : ℝ × ℝ ↦ ((Real.exp (x * p.1 + y₀ * p.2) * symmetricDensity p.1 p.2 : ℝ) : ℂ) := by
        ext p; simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_add]; ring
      have h_int_eq : (∫ p : ℝ × ℝ,
          (symmetricDensity p.1 p.2 : ℂ) *
            Complex.exp ((x : ℂ) * (p.1 : ℂ) + (y₀ : ℂ) * (p.2 : ℂ))) =
          ((∫ p : ℝ × ℝ, Real.exp (x * p.1 + y₀ * p.2) * symmetricDensity p.1 p.2 : ℝ) : ℂ) := by
        rw [hint_fn]
        exact integral_ofReal (𝕜 := ℂ)
      rw [h_int_eq, symmetricDensity_real_bivariateLaplace hx.1 hx.2 hy₀]
      push_cast
      rw [← complex_sqrt_ofReal_nonneg (by linarith [hx.2]),
        ← complex_sqrt_ofReal_nonneg (by linarith [hx.1]),
        ← complex_sqrt_ofReal_nonneg (by nlinarith [hx.1, hx.2]),
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
        Complex.ofReal_one]
    exact eqOn_of_preconnected_of_real_Ioo' hUx_conv.isPreconnected hUx_open hlhs_diff hrhs_diff
      zero_lt_one (x₀ := 0) (by dsimp [Ux]; constructor <;> norm_num)
      (fun x hx ↦ h_real x (by simpa using hx)) (by dsimp [Ux]; simp)
  -- Step 2: Fix `x = I * t` and extend from `y₀ < 0` to all `y : ℂ` with `y.re < 0`.
  have h_open_y : ∀ w : ℂ, w.re < 0 →
      bivariateLaplace symmetricStationaryMeasure (Complex.I * t) w =
        symmetricClosedFormLaplace (Complex.I * t) w := by
    intro w hw
    let Uy : Set ℂ := {z : ℂ | z.re < 0}
    have hUy_open : IsOpen Uy := isOpen_Iio.preimage Complex.continuous_re
    have hUy_conv : Convex ℝ Uy := (convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
    have hlhs_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ bivariateLaplace symmetricStationaryMeasure (Complex.I * t) z) Uy := by
      intro y₀ (hy₀ : y₀.re < 0)
      set δ : ℝ := -y₀.re / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      let bound : ℝ × ℝ → ℝ := fun _ ↦ δ⁻¹
      have hbound_int : Integrable bound symmetricStationaryMeasure := integrable_const _
      have h_hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds y₀ hδ_pos)
        (Eventually.of_forall fun z ↦
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ) + z * (p.2 : ℂ))).aestronglyMeasurable)
        (integrable_exp_bivariate symmetricStationaryMeasure_ae_upperHalfPlane2D (by simp) hy₀.le)
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ) + y₀ * (p.2 : ℂ))).aestronglyMeasurable.mul
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ)).aestronglyMeasurable)
        (?_)
        hbound_int
        (Eventually.of_forall fun p z _ ↦ by
          have hd1 : HasDerivAt (fun u : ℂ ↦ Complex.I * (t : ℂ) * (p.1 : ℂ) + u * (p.2 : ℂ))
              (p.2 : ℂ) z := by
            simpa using ((hasDerivAt_id z).mul_const (p.2 : ℂ)).const_add
              (Complex.I * (t : ℂ) * (p.1 : ℂ))
          convert ((Complex.hasDerivAt_exp _).comp z hd1) using 1
          rfl)
      · simp_rw [bivariateLaplace_def]
        exact h_hd.2.differentiableAt.differentiableWithinAt
      · filter_upwards [symmetricStationaryMeasure_ae_upperHalfPlane2D] with p (hp : 0 ≤ p.2) z hz
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have hre_diff : z.re - y₀.re ≤ ‖z - y₀‖ := by
          simpa [Complex.sub_re] using (le_abs_self _).trans (Complex.abs_re_le_norm (z - y₀))
        have hz_le : z.re ≤ -δ := by dsimp [δ] at hz ⊢; linarith
        dsimp [bound]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, Complex.norm_exp]
        have hre : (Complex.I * (t : ℂ) * (p.1 : ℂ) + z * (p.2 : ℂ)).re = z.re * p.2 := by simp
        rw [hre]
        have hexp_le : Real.exp (z.re * p.2) ≤ Real.exp (-(δ * p.2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1 : δ * p.2 ≤ Real.exp (δ * p.2) := by
          have := Real.add_one_le_exp (δ * p.2); linarith
        have hexp_inv : Real.exp (-(δ * p.2)) = (Real.exp (δ * p.2))⁻¹ := Real.exp_neg _
        calc Real.exp (z.re * p.2) * p.2
          _ ≤ Real.exp (-(δ * p.2)) * p.2 := by gcongr
          _ = (δ * p.2) * (Real.exp (δ * p.2))⁻¹ * δ⁻¹ := by
              rw [hexp_inv]; field_simp [hδ_pos.ne']
          _ ≤ 1 * δ⁻¹ := by
              have : (δ * p.2) * (Real.exp (δ * p.2))⁻¹ ≤ 1 := by
                rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
              gcongr
          _ = δ⁻¹ := one_mul _
    have hrhs_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ symmetricClosedFormLaplace (Complex.I * t) z) Uy := by
      intro z (hz : z.re < 0)
      simp_rw [symmetricClosedFormLaplace_def]
      have hsq_nonneg : 0 ≤ (Complex.sqrt (1 - (Complex.I * (t : ℂ)) ^ 2)).re := by
        rw [Complex.sqrt_eq_real_add_ite]
        split_ifs <;> simp only [add_re, ofReal_re, mul_re, mul_im, one_im, neg_im, I_re, mul_zero,
        ofReal_im, I_im, mul_one, zero_mul, neg_zero, sub_zero, add_zero, Real.sqrt_nonneg]
      have hden_ne : 1 + Complex.sqrt (1 - (Complex.I * (t : ℂ)) ^ 2) - z ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, add_re, one_re, zero_re] at hre
        linarith
      exact ((differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id)
        hden_ne).differentiableWithinAt
    exact eqOn_of_preconnected_of_real_Ioo' hUy_conv.isPreconnected hUy_open hlhs_diff hrhs_diff
      zero_lt_one (x₀ := -1) (by dsimp [Uy]; norm_num)
      (fun u hu ↦ h_real_y u (by linarith [hu.2])) hw
  -- Step 3: Extend to the boundary `y.re = 0` via `y_n = y - 1/(n+1)` and Dominated Convergence.
  let yn : ℕ → ℂ := fun n ↦ y - (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)
  have hyn_lt : ∀ n : ℕ, (yn n).re < 0 := by
    intro n
    dsimp [yn]
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    simp; linarith
  have hyn_lim : Tendsto yn atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [yn] using tendsto_const_nhds.sub h0
  have hlhs_tendsto : Tendsto
      (fun n : ℕ ↦ bivariateLaplace symmetricStationaryMeasure (Complex.I * t) (yn n))
      atTop (𝓝 (bivariateLaplace symmetricStationaryMeasure (Complex.I * t) y)) := by
    simp_rw [bivariateLaplace_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ) + yn n * (p.2 : ℂ))).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ?_)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun p ↦ ?_)
    · filter_upwards [symmetricStationaryMeasure_ae_upperHalfPlane2D] with p hp
      exact norm_exp_bivariate_le_one (by simp) (hyn_lt n).le hp
    · exact ((Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.add (hyn_lim.mul tendsto_const_nhds)))
  have hrhs_cont : ContinuousAt (fun z : ℂ ↦ symmetricClosedFormLaplace (Complex.I * t) z) y := by
    simp_rw [symmetricClosedFormLaplace_def]
    have hsq_nonneg : 0 ≤ (Complex.sqrt (1 - (Complex.I * (t : ℂ)) ^ 2)).re := by
      rw [Complex.sqrt_eq_real_add_ite]
      split_ifs <;> simp only [add_re, ofReal_re, mul_re, mul_im, one_im, neg_im, I_re, mul_zero,
        ofReal_im, I_im, mul_one, zero_mul, neg_zero, sub_zero, add_zero, Real.sqrt_nonneg]
    have hden_ne : 1 + Complex.sqrt (1 - (Complex.I * (t : ℂ)) ^ 2) - y ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, one_re, zero_re] at hre
      linarith
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) hden_ne
  have hrhs_tendsto : Tendsto
      (fun n : ℕ ↦ symmetricClosedFormLaplace (Complex.I * t) (yn n))
      atTop (𝓝 (symmetricClosedFormLaplace (Complex.I * t) y)) :=
    hrhs_cont.tendsto.comp hyn_lim
  have heq_seq : (fun n : ℕ ↦ bivariateLaplace symmetricStationaryMeasure (Complex.I * t) (yn n)) =
      fun n : ℕ ↦ symmetricClosedFormLaplace (Complex.I * t) (yn n) :=
    funext fun n ↦ h_open_y (yn n) (hyn_lt n)
  rw [heq_seq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Combining `symmetricStationaryMeasure_bivariateLaplace`, `symmetricLateralMeasurePos_laplace`,
`symmetricLateralMeasureNeg_laplace`, and `symmetricClosedFormLaplace_satisfies_fe` shows that
the explicit stationary density triple `(symmetricStationaryMeasure, symmetricLateralMeasurePos,
symmetricLateralMeasureNeg)` satisfies the kernel functional equation
identically for all $t \in \mathbb{R}$ and $\mathrm{Re}(y) \le 0$. -/
theorem symmetricStationaryMeasure_satisfies_kernel_fe (t : ℝ) {y : ℂ} (hy : y.re ≤ 0) :
    kernelPoly 0 (-1) (Complex.I * t) y *
        bivariateLaplace symmetricStationaryMeasure (Complex.I * t) y +
      boundaryPolyPos (-1) (Complex.I * t) y *
        lateralLaplacePos symmetricLateralMeasurePos (Complex.I * t) +
      boundaryPolyNeg 1 (Complex.I * t) y *
        lateralLaplaceNeg symmetricLateralMeasureNeg (Complex.I * t) = 0 := by
  rw [symmetricStationaryMeasure_bivariateLaplace t hy,
    symmetricLateralMeasurePos_laplace (by simp),
    symmetricLateralMeasureNeg_laplace (by simp)]
  exact symmetricClosedFormLaplace_satisfies_fe t hy

/-- `symmetricLateralMeasurePos` is supported on `posAxis`. -/
theorem symmetricLateralMeasurePos_ae_posAxis :
    ∀ᵐ u ∂symmetricLateralMeasurePos, u ∈ posAxis := by
  rw [symmetricLateralMeasurePos,
    ae_withDensity_iff measurable_symmetricLateralDensity.ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu _
  exact hu

/-- `symmetricLateralMeasureNeg` is supported on `negAxis`. -/
theorem symmetricLateralMeasureNeg_ae_negAxis :
    ∀ᵐ u ∂symmetricLateralMeasureNeg, u ∈ negAxis := by
  rw [symmetricLateralMeasureNeg,
    ae_withDensity_iff measurable_symmetricLateralDensity.ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu _
  exact hu

/-- Proposition 3.7 (`main.tex`, lines 453--457): any stationary Basic Adjoint Relationship
probability triple $(\boldsymbol{\pi}, \boldsymbol{\pi}_+, \boldsymbol{\pi}_-)$ supported on
$(\mathbb{H}_+, \mathbb{R}_+, \mathbb{R}_-)$ for the symmetric parameters
$(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ coincides with the explicit density measures
`(symmetricStationaryMeasure, symmetricLateralMeasurePos, symmetricLateralMeasureNeg)`. -/
theorem symmetric_bar_measure_unique
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple (-1) 1 0 (-1) πMeasure πPos πNeg) :
    πMeasure = symmetricStationaryMeasure ∧
      πPos = symmetricLateralMeasurePos ∧
      πNeg = symmetricLateralMeasureNeg := by
  obtain ⟨hlap_pos, hlap_neg⟩ := symmetric_explicit_laplace hsupp hsuppPos hsuppNeg hbar
  let step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ inv_pos.mpr (by positivity)
  have hstep_lim : Tendsto (fun n : ℕ ↦ (step n : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hπPos_eq : πPos = symmetricLateralMeasurePos := by
    apply Measure.ext_of_charFun
    ext t
    have hchar_eq : ∀ μ : Measure ℝ, charFun μ t = varphiPos μ t := fun μ ↦ by
      rw [charFun_apply_real, varphiPos_def, lateralLaplacePos_def]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      congr 1; ring
    rw [hchar_eq, hchar_eq]
    let zn : ℕ → ℂ := fun n ↦ (t : ℂ) + Complex.I * (step n : ℂ)
    have hzn_mem : ∀ n : ℕ, zn n ∈ {z : ℂ | 0 ≤ z.im} := fun n ↦ by
      dsimp [zn]; simp [(hstep_pos n).le]
    have hzn_lim : Tendsto zn atTop (𝓝[({z : ℂ | 0 ≤ z.im})] (t : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zn
        (by simpa [zn] using tendsto_const_nhds.add (tendsto_const_nhds.mul hstep_lim))
        (Eventually.of_forall hzn_mem)
    have hseq_eq : ∀ n : ℕ, varphiPos πPos (zn n) =
        varphiPos symmetricLateralMeasurePos (zn n) := by
      intro n
      have hre : (Complex.I * zn n).re < 0 := by
        dsimp [zn]; simp; linarith [hstep_pos n]
      rw [varphiPos_def, varphiPos_def, hlap_pos _ hre,
        symmetricLateralMeasurePos_laplace (by linarith)]
    have hl1 := ((continuousOn_varphiPos hsuppPos).continuousWithinAt (by simp)).tendsto.comp
      hzn_lim
    have hl2 := ((continuousOn_varphiPos symmetricLateralMeasurePos_ae_posAxis).continuousWithinAt
      (by simp)).tendsto.comp hzn_lim
    exact tendsto_nhds_unique (hl1.congr hseq_eq) hl2
  have hπNeg_eq : πNeg = symmetricLateralMeasureNeg := by
    apply Measure.ext_of_charFun
    ext t
    have hchar_eq : ∀ μ : Measure ℝ, charFun μ t = varphiNeg μ t := fun μ ↦ by
      rw [charFun_apply_real, varphiNeg_def, lateralLaplaceNeg_def]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      congr 1; ring
    rw [hchar_eq, hchar_eq]
    let zn : ℕ → ℂ := fun n ↦ (t : ℂ) - Complex.I * (step n : ℂ)
    have hzn_mem : ∀ n : ℕ, zn n ∈ {z : ℂ | z.im ≤ 0} := fun n ↦ by
      dsimp [zn]; simp [(hstep_pos n).le]
    have hzn_lim : Tendsto zn atTop (𝓝[({z : ℂ | z.im ≤ 0})] (t : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zn
        (by simpa [zn] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hstep_lim))
        (Eventually.of_forall hzn_mem)
    have hseq_eq : ∀ n : ℕ, varphiNeg πNeg (zn n) =
        varphiNeg symmetricLateralMeasureNeg (zn n) := by
      intro n
      have hre : 0 < (Complex.I * zn n).re := by
        dsimp [zn]; simp; linarith [hstep_pos n]
      rw [varphiNeg_def, varphiNeg_def, hlap_neg _ hre,
        symmetricLateralMeasureNeg_laplace (by linarith)]
    have hl1 := ((continuousOn_varphiNeg hsuppNeg).continuousWithinAt (by simp)).tendsto.comp
      hzn_lim
    have hl2 := ((continuousOn_varphiNeg symmetricLateralMeasureNeg_ae_negAxis).continuousWithinAt
      (by simp)).tendsto.comp hzn_lim
    exact tendsto_nhds_unique (hl1.congr hseq_eq) hl2
  have hbiv_eq : ∀ t s : ℝ,
      bivariateLaplace πMeasure (Complex.I * t) (Complex.I * s) =
        bivariateLaplace symmetricStationaryMeasure (Complex.I * t) (Complex.I * s) := by
    intro t s
    by_cases hts : t = 0 ∧ s = 0
    · rcases hts with ⟨rfl, rfl⟩
      simp [bivariateLaplace_def]
    · have hfe1 := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar
        (x := Complex.I * t) (y := Complex.I * s) (by simp) (by simp)
      rw [hπPos_eq, hπNeg_eq] at hfe1
      have hfe2 := symmetricStationaryMeasure_satisfies_kernel_fe t (y := Complex.I * s) (by simp)
      have hmul : kernelPoly 0 (-1) (Complex.I * t) (Complex.I * s) *
          (bivariateLaplace πMeasure (Complex.I * t) (Complex.I * s) -
            bivariateLaplace symmetricStationaryMeasure (Complex.I * t) (Complex.I * s)) = 0 := by
        linear_combination hfe1 - hfe2
      have hk_ne : kernelPoly 0 (-1) (Complex.I * t) (Complex.I * s) ≠ 0 := by
        intro hk0
        have hk_id : kernelPoly 0 (-1) (Complex.I * t) (Complex.I * s) =
            ((-(t ^ 2 + s ^ 2) / 2 : ℝ) : ℂ) + Complex.I * ((-s : ℝ) : ℂ) := by
          rw [kernelPoly_def]
          have ht2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
            rw [mul_pow, Complex.I_sq]; ring
          have hs2 : (Complex.I * (s : ℂ)) ^ 2 = -((s : ℂ) ^ 2) := by
            rw [mul_pow, Complex.I_sq]; ring
          rw [ht2, hs2]; push_cast; ring
        rw [hk_id] at hk0
        have him := congrArg Complex.im hk0
        have hre := congrArg Complex.re hk0
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, one_mul, zero_add,
          zero_im] at him
        simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, zero_re] at hre
        have hs0 : s = 0 := by linarith
        have ht_ne : t ≠ 0 := fun ht0 ↦ hts ⟨ht0, hs0⟩
        nlinarith [sq_pos_of_ne_zero ht_ne]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk_ne)
  have hπ_eq : πMeasure = symmetricStationaryMeasure := by
    apply Measure.ext_of_charFunDual
    ext L
    set t : ℝ := L (1, 0)
    set s : ℝ := L (0, 1)
    have hchar_biv : ∀ μ : Measure (ℝ × ℝ),
        charFunDual μ L = bivariateLaplace μ (Complex.I * t) (Complex.I * s) := fun μ ↦ by
      rw [charFunDual_apply, bivariateLaplace_def]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      have hp_eq : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hp : L p = p.1 * t + p.2 * s := by
        conv_lhs => rw [hp_eq]
        rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only
      rw [hp]
      congr 1; push_cast; ring
    rw [hchar_biv, hchar_biv, hbiv_eq t s]
  exact ⟨hπ_eq, hπPos_eq, hπNeg_eq⟩

end ComplexBivariateLaplace

end Papers.arxiv_2604_27951
