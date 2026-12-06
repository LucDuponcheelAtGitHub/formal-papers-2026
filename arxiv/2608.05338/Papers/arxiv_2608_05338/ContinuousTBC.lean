module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Transparent Boundary Conditions in the Laplace Domain

Formalizes Section 2.1 (`paper.tex:134-159`) of `arXiv:2608.05338v1` under standard Lean axioms:

- Complex Laplace transform of $t \mapsto t^{-1/2}$ on the right half-plane $\mathrm{Re}(s) > 0$:
  $\mathcal{L}[t^{-1/2}](s) = \sqrt{\pi} / \sqrt{s}$.
- Algebraic square identity $(-\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{z})^2 = -2\mathrm{i} z$
  and strict negativity $\mathrm{Re}(-\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{s +
  \mathrm{i} V_L}) < 0$ for $\mathrm{Re}(s) > 0$, matching outgoing wave selection.
- Laplace-domain verification of `continuousRightTBC` (for both $V_L = 0$ and arbitrary
  $V_L \in \mathbb{R}$) and `continuousLeftTBC`.

## Main declarations

- `Papers.arxiv_2608_05338.complexLaplace_inv_sqrt`
- `Papers.arxiv_2608_05338.cexp_neg_I_pi_div_four_sq`
- `Papers.arxiv_2608_05338.re_continuousRightSymbol_neg`
- `Papers.arxiv_2608_05338.complexLaplace_continuousRightTBC_zero`
- `Papers.arxiv_2608_05338.complexLaplace_continuousLeftTBC`
- `Papers.arxiv_2608_05338.complexLaplace_continuousRightTBC`

## Source correspondence

- Section 2.1 step 4 (`paper.tex:139`): `re_continuousRightSymbol_neg`
- `\eqref{tbcconR}`–`\eqref{tbcconL}` (`paper.tex:150-158`): `complexLaplace_inv_sqrt`,
  `cexp_neg_I_pi_div_four_sq`, `complexLaplace_continuousRightTBC_zero`,
  `complexLaplace_continuousLeftTBC`, `complexLaplace_continuousRightTBC`
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped ComplexOrder Topology

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]
    norm_num

private lemma integrableOn_cexp_neg_mul_inv_sqrt {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Ioi 0) := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s.re * t)))
      (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := s.re)
        (by norm_num) one_pos hs)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')
  refine hreal.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _), mul_comm,
    neg_mul]

private lemma complexLaplace_inv_sqrt_ofReal {r : ℝ} (hr : 0 < r) :
    LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (r : ℂ) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) / Complex.sqrt (r : ℂ) := by
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (-(1 / 2 : ℝ)) =
      Real.sqrt Real.pi / Real.sqrt r := by
    have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) one_half_pos hr
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (-(1 / 2 : ℝ))) =
        ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, neg_mul, mul_comm]
    rw [heq, h0, Real.Gamma_one_half_eq, one_div, Real.inv_rpow hr.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  have hL : LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (r : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [LaplaceTransform.complexLaplace_def]
    have heq : (fun t : ℝ ↦
          Complex.exp (-(r : ℂ) * (t : ℂ)) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-r * t) * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      ext t
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [heq]
    exact integral_complex_ofReal
  have hsqrt : Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
    have hnn : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr hr.le
    rw [Complex.sqrt_of_nonneg hnn, Complex.ofReal_re]
  rw [hL, hint, hsqrt]
  push_cast
  rfl

private lemma differentiableOn_complexLaplace_inv_sqrt :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) s)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := half_pos hre0
  let F : ℂ → ℝ → ℂ :=
    fun s t ↦ Complex.exp (-s * (t : ℂ)) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun s t ↦ -((t : ℂ) * Complex.exp (-s * (t : ℂ))) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := fun s ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')
  have hmeas' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    simpa only [bound, IntegrableOn, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 / 2 : ℝ)) (b := ε)
        (by norm_num) one_pos hε)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
    have hlin : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using ((hasDerivAt_id' s).neg.mul_const (t : ℂ))
    refine ((hlin.cexp).mul_const ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).congr_deriv ?_
    simp only [F']
    ring
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
    have hball : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hsre : ε ≤ s.re := by
      dsimp only [ε] at *
      linarith [(abs_le.mp (hdist.trans hball.le)).1]
    rw [show F' s t = -((t : ℂ) * Complex.exp (-s * (t : ℂ)) *
        ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) by simp only [F']; ring,
      norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have hexp : Real.exp (-s.re * t) ≤ Real.exp (-(ε * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      calc t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (1 / 2 : ℝ) := by norm_num
    calc t * Real.exp (-s.re * t) * t ^ (-(1 / 2 : ℝ))
        = (t * t ^ (-(1 / 2 : ℝ))) * Real.exp (-s.re * t) := by ring
      _ ≤ t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t)) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht0.le _)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall hmeas)
    (integrableOn_cexp_neg_mul_inv_sqrt hre0)
    hmeas' h_bound hbound_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

/-- Complex Laplace transform of $t \mapsto t^{-1/2}$ on the right half-plane
$\mathrm{Re}(s) > 0$: $\mathcal{L}[t^{-1/2}](s) = \sqrt{\pi} / \sqrt{s}$. -/
theorem complexLaplace_inv_sqrt {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) s =
      ((Real.sqrt Real.pi : ℝ) : ℂ) / Complex.sqrt s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let L : ℂ → ℂ := fun z ↦
    LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z
  let R : ℂ → ℂ := fun z ↦ ((Real.sqrt Real.pi : ℝ) : ℂ) / Complex.sqrt z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL_diff : DifferentiableOn ℂ L U := differentiableOn_complexLaplace_inv_sqrt
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hrt : DifferentiableAt ℂ Complex.sqrt z :=
      (Complex.hasDerivAt_sqrt hz_slit).differentiableAt
    have hrt_ne : Complex.sqrt z ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by rw [← complex_sq_sqrt z, h0, sq, zero_mul]
      have hre0 : (0 : ℝ) < (0 : ℂ).re := hz0 ▸ hz
      simp at hre0
    exact ((differentiableAt_const _).div hrt hrt_ne).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy c d hc hd hcd
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (c • x + d • y).re
      have hre : (c • x + d • y).re = c * x.re + d * y.re := by simp
      rw [hre]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        subst hd1; simpa using hy'
      · nlinarith
    exact hconv.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hT
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by positivity
    have hmem_ball : (r : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (r : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast [r]; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hne1 : (r : ℂ) ≠ 1 := by
      intro h
      have h1 := congrArg Complex.re h
      simp [r] at h1
      linarith
    refine ⟨(r : ℂ), hTS ⟨hball hmem_ball, hne1⟩, ?_⟩
    exact complexLaplace_inv_sqrt_ofReal hr_pos
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_conn (by simp [U]) hfreq hs

/-- Algebraic square identity for the continuous TBC multiplier:
$(-\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{z})^2 = -2\mathrm{i} z$. -/
theorem cexp_neg_I_pi_div_four_sq (z : ℂ) :
    (-((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
      Complex.sqrt z) ^ 2 = -2 * Complex.I * z := by
  have hexp : Complex.exp (-Complex.I * (Real.pi / 4)) ^ 2 = -Complex.I := by
    rw [← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (-Complex.I * ((Real.pi : ℂ) / 4)) =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [harg, Complex.exp_neg, hpi2, Complex.inv_I]
  have hrt2 : (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [neg_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    push_cast; rfl
  rw [mul_pow, mul_pow, hrt2, hexp, complex_sq_sqrt]
  ring

/-- For `0 < s.re` and exterior potential $V_L \in \mathbb{R}$, the continuous right exterior
symbol $-\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{s + \mathrm{i} V_L}$ (`paper.tex:139`)
has strictly negative real part, matching outgoing-wave decay as $x \to +\infty$. -/
theorem re_continuousRightSymbol_neg (V_L : ℝ) {s : ℂ} (hs : 0 < s.re) :
    (-((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
      Complex.sqrt (s + Complex.I * (V_L : ℂ))).re < 0 := by
  have hmult : -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) =
      -1 + Complex.I := by
    have harg : -Complex.I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hcos : Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
    have hsin : Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) = ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four]
    rw [hcos, hsin]
    have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
      push_cast; rfl
    push_cast
    linear_combination -(hrt2 / 2) + (hrt2 / 2) * Complex.I
  set z : ℂ := s + Complex.I * (V_L : ℂ)
  set w : ℂ := Complex.sqrt z
  have hz_re : 0 < z.re := by simpa [z, Complex.add_re, Complex.mul_re] using hs
  have hw_re_nn : 0 ≤ w.re := by
    have hre : w.re = Real.sqrt ((‖z‖ + z.re) / 2) := by
      dsimp only [w]
      rw [Complex.sqrt_eq_real_add_ite]
      split_ifs <;> simp
    rw [hre]
    exact Real.sqrt_nonneg _
  have hw_sq : w.re ^ 2 - w.im ^ 2 = z.re := by
    have h := congrArg Complex.re (complex_sq_sqrt z)
    simpa [w, sq, Complex.mul_re] using h
  have hpos : 0 < w.re + w.im := by
    by_contra hle
    have hle' : w.re + w.im ≤ 0 := not_lt.mp hle
    have hsub : 0 ≤ w.re - w.im := by linarith
    have hmul : (w.re + w.im) * (w.re - w.im) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hsub
    linarith
  rw [hmult]
  have hre : ((-1 + Complex.I) * w).re = -(w.re + w.im) := by
    simp [Complex.mul_re]; ring
  rw [hre]
  linarith

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b :=
    fun t ↦ ⟨le_max_left _ _, max_le (hx.1.le.trans hx.2.le) (min_le_left _ _)⟩
  let fext : ℝ → ℂ := fun t ↦ f (clamp t)
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hfext_eq : EqOn fext f (Icc a b) := fun t ht ↦ by
    simp [fext, clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

private lemma differentiableAt_riemannLiouvilleIntegral_half {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 f) t := by
  let b : ℝ := t + 1
  have hb : 0 < b := by linarith
  have ht_mem : t ∈ Ioo (0 : ℝ) b := ⟨ht, by linarith⟩
  have hf_Icc : ContDiffOn ℝ 1 f (Icc 0 b) := hf.mono Icc_subset_Ici_self
  let g : ℝ → ℂ := derivWithin f (Icc 0 b)
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    hf_Icc.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  have hg_eq : ∀ u ∈ Ioo (0 : ℝ) b, g u = deriv f u :=
    fun u hu ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
  have hg_int : ∀ y ∈ Icc (0 : ℝ) b, ∫ u in Ioo (0 : ℝ) y, g u = f y - f 0 := fun y hy ↦ by
    have hcongr : ∫ u in Ioo (0 : ℝ) y, g u = ∫ u in Ioo (0 : ℝ) y, deriv f u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        hg_eq u ⟨hu.1, hu.2.trans_le hy.2⟩
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf_Icc.mono (Icc_subset_Icc_right hy.2)) hy.1
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 f =ᶠ[𝓝 t] fun y ↦
      (∫ u in Ioo (0 : ℝ) y, MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 g u) +
        ((y ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) • f 0) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy
    have hsplit : MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 f y =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0
          ((fun _ ↦ f 0) + MeasureTheory.riemannLiouvilleIntegral 1 0 g) y := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      dsimp only [Pi.add_apply]
      rw [MeasureTheory.riemannLiouvilleIntegral_one,
        hg_int u ⟨hu.1.le, hu.2.le.trans hy.2.le⟩, add_sub_cancel]
    have hint1 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2 : ℝ) 0 (fun _ : ℝ ↦ f 0) y :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable one_half_pos continuousOn_const
    have hint2 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2 : ℝ) 0
        (MeasureTheory.riemannLiouvilleIntegral 1 0 g) y :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable one_half_pos
        ((MeasureTheory.continuousOn_riemannLiouvilleIntegral one_pos hb.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, MeasureTheory.riemannLiouvilleIntegral_add hint1 hint2,
      MeasureTheory.riemannLiouvilleIntegral_const one_half_pos hy.1.le (f 0), sub_zero,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral one_half_pos one_pos
        hg_cont (Ioo_subset_Icc_self hy),
      add_comm (1 / 2 : ℝ) 1,
      ← MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_half_pos
        hg_cont (Ioo_subset_Icc_self hy),
      MeasureTheory.riemannLiouvilleIntegral_one, add_comm]
  have hd1 := hasDerivAt_setIntegral_Ioo_of_continuousOn
    (MeasureTheory.continuousOn_riemannLiouvilleIntegral one_half_pos hb.le hg_cont) ht_mem
  have hd2 := (((hasDerivAt_id' t).rpow_const (p := (1 / 2 : ℝ))
    (Or.inl ht.ne')).div_const (Real.Gamma (3 / 2 : ℝ))).smul_const (f 0)
  exact ((hd1.add hd2).congr_of_eventuallyEq hev).differentiableAt

private lemma continuousOn_riemannLiouvilleIntegral_half {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 ψ) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hIcc : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 ψ)
      (Icc 0 (t + 1)) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral one_half_pos (by linarith)
      (hψ.mono Icc_subset_Ici_self)
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (continuousWithinAt_inter' hmem).mp ((hIcc t ⟨ht0, by linarith⟩).mono inter_subset_right)

/-- Laplace-domain verification of the zero-potential continuous right TBC `\eqref{tbcconR}`
(`paper.tex:150-153`):
$\mathcal{L}[\mathrm{continuousRightTBC}\ 0\ \psi](s)
= -\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{s}\,\mathcal{L}[\psi](s)$. -/
theorem complexLaplace_continuousRightTBC_zero {ψ : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hcd : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ψ t) (Ioi 0))
    (hderiv_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * continuousRightTBC 0 ψ t) (Ioi 0)) :
    LaplaceTransform.complexLaplace (continuousRightTBC 0 ψ) s =
      -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        Complex.sqrt s * LaplaceTransform.complexLaplace ψ s := by
  let c : ℂ := -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4))
  let F : ℝ → ℂ := MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0 ψ
  let F' : ℝ → ℂ := MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ
  have hcont_ψ : ContinuousOn ψ (Ici 0) := hcd.continuousOn
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_riemannLiouvilleIntegral_half hcont_ψ
  have hF_eq_conv : ∀ t ∈ Ioi (0 : ℝ), F t = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ in Ioo (0 : ℝ) t, (((t - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ τ := by
    intro t _
    dsimp only [F]
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq,
      Complex.real_smul, div_eq_mul_inv]
    push_cast
    ring
  have hK_int := integrableOn_cexp_neg_mul_inv_sqrt hs
  have hF_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * F t) (Ioi 0) := by
    have hconv : IntegrableOn (fun t : ℝ ↦ ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-s * (t : ℂ)) *
          ∫ τ in Ioo (0 : ℝ) t, (((t - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ τ)) (Ioi 0) :=
      (LaplaceTransform.integrableOn_causalConvolution hK_int hψ_int).const_mul _
    refine hconv.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hF_eq_conv t ht]
    ring
  have hF'_eq : ∀ t : ℝ, continuousRightTBC 0 ψ t = c * F' t := fun t ↦ by
    rw [continuousRightTBC_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rfl
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hF'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * F' t) (Ioi 0) := by
    have hscaled : IntegrableOn
        (fun t : ℝ ↦ c⁻¹ * (Complex.exp (-s * (t : ℂ)) * continuousRightTBC 0 ψ t)) (Ioi 0) :=
      hderiv_int.const_mul c⁻¹
    refine hscaled.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hF'_eq t, mul_left_comm (Complex.exp (-s * (t : ℂ))), ← mul_assoc,
      inv_mul_cancel₀ hc_ne, one_mul]
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
    have hd := differentiableAt_riemannLiouvilleIntegral_half hcd (mem_Ioi.mp ht)
    have hF' : F' t = deriv F t := by
      dsimp only [F', F]
      rw [MeasureTheory.riemannLiouvilleDeriv_def, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [hF']
    exact hd.hasDerivAt
  have hL_F' := LaplaceTransform.complexLaplace_deriv_eq hF_cont hF_deriv hF_int hF'_int
  have hF0 : F 0 = 0 := MeasureTheory.riemannLiouvilleIntegral_same (1 / 2) 0 ψ
  have hL_F : LaplaceTransform.complexLaplace F s =
      (Complex.sqrt s)⁻¹ * LaplaceTransform.complexLaplace ψ s := by
    have hcongr : LaplaceTransform.complexLaplace F s =
        ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * LaplaceTransform.complexLaplace
          (fun t ↦ ∫ τ in Ioo (0 : ℝ) t, (((t - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ τ) s := by
      rw [← LaplaceTransform.complexLaplace_const_mul]
      exact LaplaceTransform.complexLaplace_congr_Ioi hF_eq_conv
    rw [hcongr, LaplaceTransform.complexLaplace_causalConvolution hK_int hψ_int,
      complexLaplace_inv_sqrt hs]
    have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hs_ne : Complex.sqrt s ≠ 0 := by
    intro h0
    have hs0 : s = 0 := by rw [← complex_sq_sqrt s, h0, sq, zero_mul]
    have : (0 : ℝ) < (0 : ℂ).re := hs0 ▸ hs
    simp at this
  have hL_TBC : LaplaceTransform.complexLaplace (continuousRightTBC 0 ψ) s =
      c * LaplaceTransform.complexLaplace F' s := by
    rw [← LaplaceTransform.complexLaplace_const_mul]
    exact LaplaceTransform.complexLaplace_congr_Ioi fun t _ ↦ hF'_eq t
  rw [hL_TBC, hL_F', hF0, sub_zero, hL_F]
  calc c * (s * ((Complex.sqrt s)⁻¹ * LaplaceTransform.complexLaplace ψ s))
      = c * ((Complex.sqrt s ^ 2 * (Complex.sqrt s)⁻¹) *
          LaplaceTransform.complexLaplace ψ s) := by
          rw [complex_sq_sqrt]; ring
    _ = c * Complex.sqrt s * LaplaceTransform.complexLaplace ψ s := by
          field_simp [hs_ne]

/-- Laplace-domain verification of the continuous left TBC `\eqref{tbcconL}`
(`paper.tex:155-158`):
$\mathcal{L}[\mathrm{continuousLeftTBC}\ \psi](s)
= \sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{s}\,\mathcal{L}[\psi](s)$. -/
theorem complexLaplace_continuousLeftTBC {ψ : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hcd : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ψ t) (Ioi 0))
    (hderiv_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * continuousLeftTBC ψ t) (Ioi 0)) :
    LaplaceTransform.complexLaplace (continuousLeftTBC ψ) s =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        Complex.sqrt s * LaplaceTransform.complexLaplace ψ s := by
  have hderiv_right : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * continuousRightTBC 0 ψ t) (Ioi 0) := by
    have hneg : IntegrableOn
        (fun t : ℝ ↦ -(Complex.exp (-s * (t : ℂ)) * continuousLeftTBC ψ t)) (Ioi 0) :=
      hderiv_int.neg
    refine hneg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [continuousLeftTBC_eq_neg_continuousRightTBC]
    ring
  have hL : LaplaceTransform.complexLaplace (continuousLeftTBC ψ) s =
      -LaplaceTransform.complexLaplace (continuousRightTBC 0 ψ) s := by
    have hcongr := LaplaceTransform.complexLaplace_congr_Ioi (s := s)
      (f := continuousLeftTBC ψ) (g := fun t ↦ (-1 : ℂ) * continuousRightTBC 0 ψ t)
      fun t _ ↦ by rw [continuousLeftTBC_eq_neg_continuousRightTBC]; ring
    rw [hcongr, LaplaceTransform.complexLaplace_const_mul, neg_one_mul]
  rw [hL, complexLaplace_continuousRightTBC_zero hs hcd hψ_int hderiv_right]
  ring

/-- Laplace-domain verification of the shifted continuous right TBC `\eqref{tbcconR}`
(`paper.tex:150-153`) with exterior potential $V_L \in \mathbb{R}$:
$\mathcal{L}[\mathrm{continuousRightTBC}\ V_L\ \psi](s)
= -\sqrt{2}\,\mathrm{e}^{-\mathrm{i}\pi/4}\sqrt{s + \mathrm{i} V_L}\,\mathcal{L}[\psi](s)$. -/
theorem complexLaplace_continuousRightTBC (V_L : ℝ) {ψ : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hcd : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ψ t) (Ioi 0))
    (hderiv_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * continuousRightTBC V_L ψ t) (Ioi 0)) :
    LaplaceTransform.complexLaplace (continuousRightTBC V_L ψ) s =
      -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        Complex.sqrt (s + Complex.I * (V_L : ℂ)) * LaplaceTransform.complexLaplace ψ s := by
  let α : ℂ := Complex.I * (V_L : ℂ)
  let ψV : ℝ → ℂ := fun τ ↦ ψ τ * Complex.exp (α * (τ : ℂ))
  have hsV : 0 < (s + α).re := by
    simpa [α, Complex.add_re, Complex.mul_re] using hs
  have hexp_cd : ContDiff ℝ 1 (fun τ : ℝ ↦ Complex.exp (α * (τ : ℂ))) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcdV : ContDiffOn ℝ 1 ψV (Ici 0) := hcd.mul hexp_cd.contDiffOn
  have hψV_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s + α) * (t : ℂ)) * ψV t) (Ioi 0) := by
    refine hψ_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [ψV]
    rw [show -(s + α) * (t : ℂ) = -s * (t : ℂ) - α * (t : ℂ) by ring, sub_eq_add_neg,
      Complex.exp_add, mul_assoc, mul_left_comm (Complex.exp (-(α * (t : ℂ)))) (ψ t),
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hrel : ∀ t : ℝ, continuousRightTBC V_L ψ t =
      Complex.exp (-α * (t : ℂ)) * continuousRightTBC 0 ψV t := fun t ↦ by
    rw [continuousRightTBC_def, continuousRightTBC_def]
    have hinner : (fun τ ↦ ψV τ * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (τ : ℂ))) =
        fun τ ↦ ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ)) := by
      ext τ
      simp [ψV, α]
    rw [hinner]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, α]
    ring
  have hderivV_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(s + α) * (t : ℂ)) * continuousRightTBC 0 ψV t) (Ioi 0) := by
    refine hderiv_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hrel t, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hshift1 : LaplaceTransform.complexLaplace (continuousRightTBC V_L ψ) s =
      LaplaceTransform.complexLaplace (continuousRightTBC 0 ψV) (s + α) := by
    rw [← LaplaceTransform.complexLaplace_shift α (continuousRightTBC 0 ψV) s]
    exact LaplaceTransform.complexLaplace_congr_Ioi fun t _ ↦ hrel t
  have hshift2 : LaplaceTransform.complexLaplace ψV (s + α) =
      LaplaceTransform.complexLaplace ψ s := by
    have heq : ψV = fun τ : ℝ ↦ Complex.exp (-(-α) * (τ : ℂ)) * ψ τ := by
      ext τ; simp only [ψV, neg_neg, mul_comm]
    rw [heq, LaplaceTransform.complexLaplace_shift (-α) ψ (s + α)]
    congr 1
    ring
  rw [hshift1, complexLaplace_continuousRightTBC_zero hsV hcdV hψV_int hderivV_int, hshift2]

end Papers.arxiv_2608_05338

end
