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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_27951.BreveHolder

import PaperLib.Analysis.Complex.SokhotskiLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sokhotski--Plemelj Boundary Formulas

This module formalizes Proposition `prop:SP` and Equation `eq:jump_cond` of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951`), defining the sectionally analytic Cauchy transform and Cauchy principal value
for $f \in \breve{H}^\mu$, proving the jump and principal-value boundary limits from above and
below along $\mathbb{R}$, sectional analyticity on $\mathbb{C} \setminus \mathbb{R}$, and uniform
boundedness at infinity.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 2. Cauchy Transform, Principal Value, and Sokhotski--Plemelj Formulas
(Proposition `prop:SP`) -/

section SokhotskiPlemelj

/-- Sectionally analytic Cauchy-type integral (`Proposition prop:SP`):
$$F(z) = \frac{1}{2\pi i}\int_{\mathbb{R}} \frac{f(\tau) - f_\infty}{\tau - z}\,d\tau
\pm \frac{1}{2} f_\infty \quad (\pm \mathrm{Im}(z) > 0),$$
which equals $\lim_{R\to+\infty}\frac{1}{2\pi i}\int_{-R}^R \frac{f(\tau)}{\tau - z}\,d\tau$. -/
def cauchyTransform (f : ℝ → ℂ) (fInf : ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z)) +
    if 0 < z.im then (1 / 2 : ℂ) * fInf
    else if z.im < 0 then -(1 / 2 : ℂ) * fInf
    else 0

/-- Cauchy principal value integral (`Proposition prop:SP`, line 374):
$$\mathrm{p.v.}\int_{\mathbb{R}}\frac{f(\tau)}{\tau - t}\,d\tau
= \int_{t-1}^{t+1} \frac{f(\tau) - f(t)}{\tau - t}\,d\tau
+ \int_{\mathbb{R}\setminus(t-1,t+1)} \frac{f(\tau) - f_\infty}{\tau - t}\,d\tau.$$ -/
def cauchyPrincipalValue (f : ℝ → ℂ) (fInf : ℂ) (t : ℝ) : ℂ :=
  (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
    (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))

lemma cauchyTransform_def (f : ℝ → ℂ) (fInf : ℂ) (z : ℂ) :
    cauchyTransform f fInf z = (2 * Real.pi * Complex.I)⁻¹ *
      (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z)) +
      if 0 < z.im then (1 / 2 : ℂ) * fInf else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0 := rfl

lemma cauchyPrincipalValue_def (f : ℝ → ℂ) (fInf : ℂ) (t : ℝ) :
    cauchyPrincipalValue f fInf t =
      (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ))) := rfl

private lemma aestronglyMeasurable_div_ofReal_sub (g : ℝ → ℂ) (hg : Continuous g) (z : ℂ) :
    AEStronglyMeasurable (fun τ : ℝ ↦ g τ / ((τ : ℂ) - z)) := by
  simp only [div_eq_mul_inv]
  exact hg.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable

private lemma integrable_sub_limit_div_sub {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf))
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z)) := by
  obtain ⟨fInf', hfInf'_top, _, a, b, κ', _, hb, hκ', hdecay⟩ := hf.exists_limit_at_infinity hμ
  have hInf_eq : fInf = fInf' := tendsto_nhds_unique hfInf hfInf'_top
  subst hInf_eq
  have hcont : Continuous fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z) := by
    refine (hf.1.sub continuous_const).div (Complex.continuous_ofReal.sub continuous_const) ?_
    intro τ h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hz him
  let R₀ : ℝ := max (max (-a) b) (2 * |z.re| + 1) + 1
  have hmax1 : -a ≤ max (max (-a) b) (2 * |z.re| + 1) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hmax2 : b ≤ max (max (-a) b) (2 * |z.re| + 1) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hmax3 : 2 * |z.re| + 1 ≤ max (max (-a) b) (2 * |z.re| + 1) := le_max_right _ _
  have hR₀_eq : R₀ = max (max (-a) b) (2 * |z.re| + 1) + 1 := rfl
  have hR₀_pos : 0 < R₀ := by
    have h1 : 0 ≤ max (-a) b := le_max_of_le_right hb.le
    have h2 : 0 ≤ 2 * |z.re| + 1 := by positivity
    linarith
  have hdom : ∀ τ : ℝ, R₀ < |τ| →
      ‖(f τ - fInf) / ((τ : ℂ) - z)‖ ≤ (2 * κ') * |τ| ^ (-1 - μ) := by
    intro τ hτ
    have hτ_ne : τ ≠ 0 := abs_pos.mp (lt_trans hR₀_pos hτ)
    have hτ_notMem : τ ∉ Icc a b := by
      rw [mem_Icc, not_and_or, not_le, not_le]
      rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
      · left; rw [abs_of_neg hneg] at hτ; linarith
      · right; rw [abs_of_pos hpos] at hτ; linarith
    have hden_ge : |τ| / 2 ≤ ‖(τ : ℂ) - z‖ := by
      have h1 : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
      have h2 : |τ| - |z.re| ≤ |τ - z.re| := abs_sub_abs_le_abs_sub τ z.re
      linarith
    have hnum_le : ‖f τ - fInf‖ ≤ κ' * |τ| ^ (-μ) := by
      calc ‖f τ - fInf‖
        _ ≤ κ' * |τ⁻¹| ^ μ := hdecay τ hτ_notMem
        _ = κ' * |τ| ^ (-μ) := by
            rw [abs_inv, Real.inv_rpow (abs_nonneg τ), Real.rpow_neg (abs_nonneg τ)]
    rw [norm_div]
    calc ‖f τ - fInf‖ / ‖(τ : ℂ) - z‖
      _ ≤ (κ' * |τ| ^ (-μ)) / (|τ| / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (2 * κ') * (|τ| ^ (-μ) * |τ| ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (2 * κ') * |τ| ^ (-1 - μ) := by
          rw [← Real.rpow_add (abs_pos.mpr hτ_ne)]
          congr 2; ring
  have hint_Ioi : IntegrableOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z)) (Ioi R₀) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - μ < -1) hR₀_pos).const_mul
      (2 * κ')).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : R₀ < τ)
    have hτ' : R₀ < |τ| := by rwa [abs_of_pos (lt_trans hR₀_pos hτ)]
    simpa [abs_of_pos (lt_trans hR₀_pos hτ)] using hdom τ hτ'
  have hint_Iio : IntegrableOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z)) (Iio (-R₀)) := by
    have h_even : IntegrableOn (fun τ : ℝ ↦ (2 * κ') * |τ| ^ (-1 - μ)) (Iio (-R₀)) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hemb := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : Neg.neg ⁻¹' Ioi R₀ = Iio (-R₀) := by
        ext x; simp [mem_Iio, lt_neg]
      have h1 : IntegrableOn (fun τ : ℝ ↦ (2 * κ') * (-τ) ^ (-1 - μ)) (Iio (-R₀)) := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage hemb).mpr
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - μ < -1) hR₀_pos).const_mul (2 * κ'))
      refine h1.congr_fun (fun τ (hτ : τ ∈ Iio (-R₀)) ↦ ?_) measurableSet_Iio
      have hτ_neg : τ < 0 := lt_trans hτ (neg_lt_zero.mpr hR₀_pos)
      simp [abs_of_neg hτ_neg]
    refine h_even.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with τ (hτ : τ < -R₀)
    have hτ_neg : τ < 0 := lt_trans hτ (neg_lt_zero.mpr hR₀_pos)
    have hτ' : R₀ < |τ| := by rw [abs_of_neg hτ_neg]; linarith
    exact hdom τ hτ'
  have hint_Icc : IntegrableOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z)) (Icc (-R₀) R₀) :=
    hcont.continuousOn.integrableOn_Icc
  have hunion : Iio (-R₀) ∪ Icc (-R₀) R₀ ∪ Ioi R₀ = univ := by
    ext τ; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : τ < -R₀
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : τ ≤ R₀
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact (hint_Iio.union hint_Icc).union hint_Ioi

private lemma tendsto_integral_symm_inv_sub {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ τ in -R..R, ((τ : ℂ) - z)⁻¹) atTop
      (𝓝 (if 0 < z.im then Complex.I * Real.pi else -(Complex.I * Real.pi))) := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hz_eq : z = (x : ℂ) + Complex.I * (y : ℂ) := by
    rw [← Complex.re_add_im z]; dsimp [x, y]; ring
  have hshift : ∀ R : ℝ,
      (∫ τ in -R..R, ((τ : ℂ) - z)⁻¹) =
        (∫ ω in -R..R, ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) +
        (∫ ω in R..(R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) -
        (∫ ω in (-R)..(-R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) := by
    intro R
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun ω : ℝ ↦ ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) (a := -R) (b := R) x
    have hcongr_in : (∫ τ in -R..R, ((τ : ℂ) - z)⁻¹) =
        ∫ τ in -R..R, (((τ - x : ℝ) : ℂ) - Complex.I * (y : ℂ))⁻¹ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      congr 1; rw [hz_eq]; push_cast; ring
    rw [hcongr_in, hcomp]
    have hcont : Continuous fun ω : ℝ ↦ ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹ := by
      refine Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun ω h0 ↦ ?_
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.zero_im, mul_zero, one_mul, zero_add, zero_sub,
        neg_eq_zero] at him
      exact hz him
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-R - x) (-R)) (hcont.intervalIntegrable (-R) (R - x))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-R) R) (hcont.intervalIntegrable R (R - x))
    rw [intervalIntegral.integral_symm (-R - x) (-R)]
    linear_combination -h1 - h2
  have hlim0 : Tendsto (fun R : ℝ ↦ |x| / (R + -|x|)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := |x|)).div_atTop
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -|x|)))
  have htail_pos : Tendsto (fun R : ℝ ↦ ∫ ω in R..(R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_gt_atTop (|x| + 1)] with R hR
    have hbound : ∀ ω ∈ uIoc R (R - x), ‖((ω : ℂ) - Complex.I * (y : ℂ))⁻¹‖ ≤ (R - |x|)⁻¹ := by
      intro ω hω
      rw [uIoc_eq_union] at hω
      have hω_ge : R - |x| ≤ ω := by
        rcases hω with h | h
        · linarith [h.1, abs_nonneg x]
        · linarith [h.1, le_abs_self x]
      have hden : R - |x| ≤ ‖(ω : ℂ) - Complex.I * (y : ℂ)‖ := by
        have h1 : |ω| ≤ ‖(ω : ℂ) - Complex.I * (y : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm ((ω : ℂ) - Complex.I * (y : ℂ))
        rw [abs_of_pos (by linarith)] at h1
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hden
    calc ‖∫ ω in R..(R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹‖
      _ ≤ (R - |x|)⁻¹ * |(R - x) - R| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = |x| / (R + -|x|) := by
          rw [show (R - x) - R = -x by ring, abs_neg, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
  have htail_neg : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..(-R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_gt_atTop (|x| + 1)] with R hR
    have hbound : ∀ ω ∈ uIoc (-R) (-R - x),
        ‖((ω : ℂ) - Complex.I * (y : ℂ))⁻¹‖ ≤ (R - |x|)⁻¹ := by
      intro ω hω
      rw [uIoc_eq_union] at hω
      have hω_le : ω ≤ -(R - |x|) := by
        rcases hω with h | h
        · linarith [h.2, neg_abs_le x]
        · linarith [h.2, abs_nonneg x]
      have hden : R - |x| ≤ ‖(ω : ℂ) - Complex.I * (y : ℂ)‖ := by
        have h1 : |ω| ≤ ‖(ω : ℂ) - Complex.I * (y : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm ((ω : ℂ) - Complex.I * (y : ℂ))
        rw [abs_of_neg (by linarith)] at h1
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hden
    calc ‖∫ ω in (-R)..(-R - x), ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹‖
      _ ≤ (R - |x|)⁻¹ * |(-R - x) - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = |x| / (R + -|x|) := by
          rw [show (-R - x) - (-R) = -x by ring, abs_neg, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
  have hmain : Tendsto (fun R : ℝ ↦ ∫ ω in -R..R, ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) atTop
      (𝓝 (if 0 < z.im then Complex.I * Real.pi else -(Complex.I * Real.pi))) := by
    rcases lt_or_gt_of_ne hz with hy_neg | hy_pos
    · have hnot : ¬ (0 < z.im) := not_lt.mpr hy_neg.le
      rw [ite_eq_right hnot]
      have h_add := Complex.tendsto_integral_symm_sokhotskiKernelAdd (neg_pos.mpr hy_neg)
      refine h_add.congr fun R ↦ intervalIntegral.integral_congr fun ω _ ↦ ?_
      simp [Complex.sokhotskiKernelAdd_def, sub_eq_add_neg, y]
    · rw [ite_eq_left hy_pos]
      exact Complex.tendsto_integral_symm_sokhotskiKernelSub hy_pos
  have hfull := (hmain.add htail_pos).sub htail_neg
  rw [add_zero, sub_zero] at hfull
  exact hfull.congr fun R ↦ (hshift R).symm

/-- Equivalence of `cauchyTransform` with the symmetric improper integral
$\lim_{R \to +\infty} \frac{1}{2\pi i} \int_{-R}^R \frac{f(\tau)}{\tau - z}\,d\tau$. -/
theorem cauchyTransform_eq_tendsto_symm {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ in -R..R, f τ / ((τ : ℂ) - z))
      atTop (𝓝 (cauchyTransform f fInf z)) := by
  have hint := integrable_sub_limit_div_sub hμ hf hfInf hz
  have h1 : Tendsto (fun R : ℝ ↦ ∫ τ in -R..R, (f τ - fInf) / ((τ : ℂ) - z)) atTop
      (𝓝 (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ ↦ fInf * ∫ τ in -R..R, ((τ : ℂ) - z)⁻¹) atTop
      (𝓝 (fInf * (if 0 < z.im then Complex.I * Real.pi else -(Complex.I * Real.pi)))) :=
    (tendsto_const_nhds (x := fInf)).mul (tendsto_integral_symm_inv_sub hz)
  have hsum := h1.add h2
  have hcomb := (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul hsum
  have htarget : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z)) +
        fInf * (if 0 < z.im then Complex.I * Real.pi else -(Complex.I * Real.pi))) =
      cauchyTransform f fInf z := by
    unfold cauchyTransform
    rw [mul_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rcases lt_or_gt_of_ne hz with hy_neg | hy_pos
    · have hnot : ¬ (0 < z.im) := not_lt.mpr hy_neg.le
      rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_left hy_neg]
      field_simp [hpi, Complex.I_ne_zero]
    · rw [ite_eq_left hy_pos, ite_eq_left hy_pos]
      field_simp [hpi, Complex.I_ne_zero]
  rw [htarget] at hcomb
  refine hcomb.congr fun R ↦ ?_
  have hcont2 : Continuous fun τ : ℝ ↦ fInf * ((τ : ℂ) - z)⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const)
      fun τ h0 ↦ ?_)
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hz him
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint.intervalIntegrable (hcont2.intervalIntegrable (-R) R)]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [div_eq_mul_inv]
  ring

private lemma integrable_unit_rpow_sub (L μ t : ℝ) (hμ : 0 < μ) :
    IntegrableOn (fun τ : ℝ ↦ L * |τ - t| ^ (μ - 1)) (Ioo (t - 1) (t + 1)) := by
  have h1 : IntegrableOn (fun ω : ℝ ↦ L * |ω| ^ (μ - 1)) (Ioo (-1) 1) := by
    have hpos : IntegrableOn (fun ω : ℝ ↦ ω ^ (μ - 1)) (Ioo 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < μ - 1)).1.mono_set Ioo_subset_Ioc_self
    have hneg : IntegrableOn (fun ω : ℝ ↦ (-ω) ^ (μ - 1)) (Ioo (-1) 0) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hemb := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by
        ext ω; simp only [mem_preimage, mem_Ioo, neg_pos, neg_lt]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr hpos
    have hunion : Ioo (-1 : ℝ) 0 ∪ {0} ∪ Ioo 0 1 = Ioo (-1) 1 := by
      ext ω; simp only [mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ((h | rfl) | h)
        · exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · exact ⟨by norm_num, by norm_num⟩
        · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · intro h; rcases lt_trichotomy ω 0 with h1 | rfl | h2
        · exact Or.inl (Or.inl ⟨h.1, h1⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h2, h.2⟩
    rw [← hunion]
    refine ((hneg.congr_fun (fun ω hω ↦ by simp [abs_of_neg hω.2]) measurableSet_Ioo).union
      (integrableOn_singleton (hx := by simp))).union
      (hpos.congr_fun (fun ω hω ↦ by simp [abs_of_pos hω.1]) measurableSet_Ioo) |>.const_mul L
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (-t)
  have hemb := (Homeomorph.addRight (-t)).measurableEmbedding
  have hpre : (fun τ : ℝ ↦ τ + -t) ⁻¹' Ioo (-1) 1 = Ioo (t - 1) (t + 1) := by
    ext τ; simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  convert (hmp.integrableOn_comp_preimage hemb).mpr h1 using 2
  simp [sub_eq_add_neg]

private lemma holder_rpow_div_abs_eq {L μ τ t : ℝ} (hτ_ne : τ ≠ t) :
    (L * |τ - t| ^ μ) / |τ - t| = L * |τ - t| ^ (μ - 1) := by
  have habs_ne : |τ - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
  conv_lhs => rw [show μ = (μ - 1) + 1 by ring, Real.rpow_add_one habs_ne]; field_simp [habs_ne]

private lemma integrableOn_local_diff {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ))) (Ioo (t - 1) (t + 1)) := by
  obtain ⟨L, _, hloc⟩ := hf.uniform_unit_holder hμ
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
      (volume.restrict (Ioo (t - 1) (t + 1))) :=
    (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - f t)
      (hf.1.sub continuous_const) (t : ℂ)).restrict
  refine (integrable_unit_rpow_sub L μ t hμ).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with τ hτ (hτ_ne : τ ≠ t)
  rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc ‖f τ - f t‖ / |τ - t|
    _ ≤ (L * |τ - t| ^ μ) / |τ - t| :=
        div_le_div_of_nonneg_right (hloc t τ hτ) (abs_nonneg _)
    _ = L * |τ - t| ^ (μ - 1) := holder_rpow_div_abs_eq hτ_ne

private lemma integrableOn_outer_diff {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - (t : ℂ))) (Ioo (t - 1) (t + 1))ᶜ := by
  have hint_I := integrable_sub_limit_div_sub hμ hf hfInf (z := (t : ℂ) + Complex.I) (by simp)
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))
      (volume.restrict (Ioo (t - 1) (t + 1))ᶜ) :=
    (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - fInf)
      (hf.1.sub continuous_const) (t : ℂ)).restrict
  refine (hint_I.norm.const_mul 2).integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
  have hge1 : 1 ≤ |τ - t| := by
    rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hτ
    rcases hτ with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hden_cmp : ‖(τ : ℂ) - ((t : ℂ) + Complex.I)‖ ≤ 2 * |τ - t| := by
    calc ‖(τ : ℂ) - ((t : ℂ) + Complex.I)‖
      _ = ‖((τ - t : ℝ) : ℂ) - Complex.I‖ := by congr 1; push_cast; ring
      _ ≤ ‖((τ - t : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = |τ - t| + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
      _ ≤ 2 * |τ - t| := by linarith
  rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_div]
  have hden_pos : 0 < ‖(τ : ℂ) - ((t : ℂ) + Complex.I)‖ := by
    rw [norm_pos_iff]; intro h0; have := congrArg Complex.im h0; simp at this
  calc ‖f τ - fInf‖ / |τ - t|
    _ ≤ ‖f τ - fInf‖ / (‖(τ : ℂ) - ((t : ℂ) + Complex.I)‖ / 2) :=
        div_le_div₀ (norm_nonneg _) le_rfl (by positivity) (by linarith)
    _ = 2 * (‖f τ - fInf‖ / ‖(τ : ℂ) - ((t : ℂ) + Complex.I)‖) := by ring

/-- Upper non-tangential limit of the Cauchy transform along $t + i\varepsilon$ as
$\varepsilon \to 0^+$ (`Proposition prop:SP`):
$$F_+(t) = \lim_{\varepsilon \to 0^+} F(t + i\varepsilon)
= \frac{1}{2} f(t) + \frac{1}{2\pi i}\,\mathrm{p.v.}
\int_{\mathbb{R}} \frac{f(\tau)}{\tau - t}\,d\tau.$$ -/
theorem tendsto_cauchyTransform_above {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ cauchyTransform f fInf ((t : ℂ) + Complex.I * (ε : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t)) := by
  obtain ⟨L, _, hloc⟩ := hf.uniform_unit_holder hμ
  have hlocal_lim : Tendsto (fun ε : ℝ ↦
      ∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ L * |τ - t| ^ (μ - 1)) ?_ ?_
      (integrable_unit_rpow_sub L μ t hμ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - f t)
        (hf.1.sub continuous_const) _).restrict
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with τ hτ (hτ_ne : τ ≠ t)
      have hden_ge : |τ - t| ≤ ‖(τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))‖ := by
        simpa [Complex.sub_re] using
          Complex.abs_re_le_norm ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))
      rw [norm_div]
      calc ‖f τ - f t‖ / ‖(τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))‖
        _ ≤ (L * |τ - t| ^ μ) / |τ - t| :=
            div_le_div₀ (by positivity) (hloc t τ hτ) (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden_ge
        _ = L * |τ - t| ^ (μ - 1) := holder_rpow_div_abs_eq hτ_ne
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with
        τ (hτ_ne : τ ≠ t)
      have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (f τ - f t) / ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))) 0 :=
        continuousAt_const.div (continuousAt_const.sub
          (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)))
          (by simpa using hsub_ne)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have houter_lim : Tendsto (fun ε : ℝ ↦
      ∫ τ in (Ioo (t - 1) (t + 1))ᶜ,
        (f τ - fInf) / ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ ‖(f τ - fInf) / ((τ : ℂ) - (t : ℂ))‖) ?_ ?_
      (integrableOn_outer_diff hμ hf hfInf t).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - fInf)
        (hf.1.sub continuous_const) _).restrict
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have hge1 : 1 ≤ |τ - t| := by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hden_ge : |τ - t| ≤ ‖(τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))‖ := by
        simpa [Complex.sub_re] using
          Complex.abs_re_le_norm ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))
      rw [norm_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (norm_nonneg _) le_rfl (by linarith) hden_ge
    · filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have hτ_ne : τ ≠ t := fun h0 ↦ hτ ⟨by linarith, by linarith⟩
      have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))) 0 :=
        continuousAt_const.div (continuousAt_const.sub
          (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)))
          (by simpa using hsub_ne)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hjump_ker : Tendsto (fun ε : ℝ ↦
      ∫ τ in Ioo (t - 1) (t + 1), Complex.sokhotskiKernelSub ε (τ - t))
      (𝓝[>] 0) (𝓝 (Complex.I * Real.pi)) := by
    have heval : ∀ ε : ℝ, 0 < ε →
        (∫ τ in Ioo (t - 1) (t + 1), Complex.sokhotskiKernelSub ε (τ - t)) =
          Complex.I * ((2 * Real.arctan (1 / ε) : ℝ) : ℂ) := by
      intro ε hε
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t + 1)]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := Complex.sokhotskiKernelSub ε) (a := t - 1) (b := t + 1) t
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at hcomp
      rw [hcomp]
      have h1 : Continuous fun ω : ℝ ↦ (Real.sokhotskiRealKernel ε ω : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hε.ne')
      have h2 : Continuous fun ω : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sokhotskiDeltaKernel hε.ne'))
      have hodd : (∫ ω in (-1 : ℝ)..1, Real.sokhotskiRealKernel ε ω) = 0 := by
        have h1' := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (Real.sokhotskiRealKernel ε)
        have hneg_fn : (fun x : ℝ ↦ Real.sokhotskiRealKernel ε (-x)) =
            fun x : ℝ ↦ -Real.sokhotskiRealKernel ε x := by
          ext x; simp [Real.sokhotskiRealKernel_def]; ring
        rw [neg_neg, hneg_fn, intervalIntegral.integral_neg] at h1'
        linarith
      rw [intervalIntegral.integral_congr fun ω _ ↦ Complex.sokhotskiKernelSub_eq_add ε ω,
        intervalIntegral.integral_add (h1.intervalIntegrable (-1) 1) (h2.intervalIntegrable (-1) 1),
        intervalIntegral.integral_ofReal, hodd,
        Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, Real.integral_sokhotskiDeltaKernel hε (-1) 1,
        neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
    have hlim_atan : Tendsto (fun ε : ℝ ↦ 2 * Real.arctan (1 / ε)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        tendsto_inv_nhdsGT_zero
      simpa [one_div, two_mul, add_halves] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    refine ((Complex.continuous_ofReal.tendsto Real.pi).comp hlim_atan |>.const_mul
      Complex.I).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heval ε hε).symm
  have hcomb := ((tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul
    ((hlocal_lim.add ((tendsto_const_nhds (x := f t - fInf)).mul hjump_ker)).add houter_lim)).add
    (tendsto_const_nhds (x := (1 / 2 : ℂ) * fInf))
  have htarget : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (((∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        (f t - fInf) * (Complex.I * Real.pi)) +
        (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) +
      (1 / 2 : ℂ) * fInf =
      (1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t := by
    unfold cauchyPrincipalValue
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsplit : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((f t - fInf) * (Complex.I * Real.pi)) +
        (1 / 2 : ℂ) * fInf = (1 / 2 : ℂ) * f t := by
      field_simp [hpi, Complex.I_ne_zero]
      ring
    linear_combination hsplit
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hzim : ((t : ℂ) + Complex.I * (ε : ℂ)).im = ε := by simp
  unfold cauchyTransform
  rw [hzim, ite_eq_left hε]
  congr 2
  have hint_full := integrable_sub_limit_div_sub hμ hf hfInf
    (z := (t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne'])
  rw [← integral_add_compl measurableSet_Ioo hint_full]
  congr 1
  have hint_ker : IntegrableOn
      (fun τ : ℝ ↦ (f t - fInf) * Complex.sokhotskiKernelSub ε (τ - t))
      (Ioo (t - 1) (t + 1)) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := f t - fInf)).mul_continuousOn
      ((Complex.continuous_sokhotskiKernelSub hε.ne').comp
        (continuous_id.sub continuous_const)).continuousOn
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_loc : IntegrableOn
      (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))))
      (Ioo (t - 1) (t + 1)) := by
    refine (hint_full.integrableOn.sub hint_ker).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]
    rw [Complex.sokhotskiKernelSub_def]
    have hden_eq : ((τ - t : ℝ) : ℂ) - Complex.I * (ε : ℂ) =
        (τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)) := by push_cast; ring
    rw [hden_eq, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [← integral_const_mul, ← integral_add hint_loc hint_ker]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [Complex.sokhotskiKernelSub_def]
  have hden_eq : ((τ - t : ℝ) : ℂ) - Complex.I * (ε : ℂ) =
      (τ : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)) := by push_cast; ring
  rw [hden_eq, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Lower non-tangential limit of the Cauchy transform along $t - i\varepsilon$ as
$\varepsilon \to 0^+$ (`Proposition prop:SP`):
$$F_-(t) = \lim_{\varepsilon \to 0^+} F(t - i\varepsilon)
= -\frac{1}{2} f(t) + \frac{1}{2\pi i}\,\mathrm{p.v.}
\int_{\mathbb{R}} \frac{f(\tau)}{\tau - t}\,d\tau.$$ -/
theorem tendsto_cauchyTransform_below {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ cauchyTransform f fInf ((t : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0)
      (𝓝 (-(1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t)) := by
  obtain ⟨L, _, hloc⟩ := hf.uniform_unit_holder hμ
  have hlocal_lim : Tendsto (fun ε : ℝ ↦
      ∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ L * |τ - t| ^ (μ - 1)) ?_ ?_
      (integrable_unit_rpow_sub L μ t hμ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - f t)
        (hf.1.sub continuous_const) _).restrict
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with τ hτ (hτ_ne : τ ≠ t)
      have hden_ge : |τ - t| ≤ ‖(τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))‖ := by
        simpa [Complex.sub_re] using
          Complex.abs_re_le_norm ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)))
      rw [norm_div]
      calc ‖f τ - f t‖ / ‖(τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))‖
        _ ≤ (L * |τ - t| ^ μ) / |τ - t| :=
            div_le_div₀ (by positivity) (hloc t τ hτ) (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden_ge
        _ = L * |τ - t| ^ (μ - 1) := holder_rpow_div_abs_eq hτ_ne
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with
        τ (hτ_ne : τ ≠ t)
      have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (f τ - f t) / ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)))) 0 :=
        continuousAt_const.div (continuousAt_const.sub
          (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)))
          (by simpa using hsub_ne)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have houter_lim : Tendsto (fun ε : ℝ ↦
      ∫ τ in (Ioo (t - 1) (t + 1))ᶜ,
        (f τ - fInf) / ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ ‖(f τ - fInf) / ((τ : ℂ) - (t : ℂ))‖) ?_ ?_
      (integrableOn_outer_diff hμ hf hfInf t).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - fInf)
        (hf.1.sub continuous_const) _).restrict
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have hge1 : 1 ≤ |τ - t| := by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hden_ge : |τ - t| ≤ ‖(τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))‖ := by
        simpa [Complex.sub_re] using
          Complex.abs_re_le_norm ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)))
      rw [norm_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (norm_nonneg _) le_rfl (by linarith) hden_ge
    · filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have hτ_ne : τ ≠ t := fun h0 ↦ hτ ⟨by linarith, by linarith⟩
      have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)))) 0 :=
        continuousAt_const.div (continuousAt_const.sub
          (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)))
          (by simpa using hsub_ne)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hjump_ker : Tendsto (fun ε : ℝ ↦
      ∫ τ in Ioo (t - 1) (t + 1), Complex.sokhotskiKernelAdd ε (τ - t))
      (𝓝[>] 0) (𝓝 (-(Complex.I * Real.pi))) := by
    have heval : ∀ ε : ℝ, 0 < ε →
        (∫ τ in Ioo (t - 1) (t + 1), Complex.sokhotskiKernelAdd ε (τ - t)) =
          -(Complex.I * ((2 * Real.arctan (1 / ε) : ℝ) : ℂ)) := by
      intro ε hε
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t + 1)]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := Complex.sokhotskiKernelAdd ε) (a := t - 1) (b := t + 1) t
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at hcomp
      rw [hcomp]
      have h1 : Continuous fun ω : ℝ ↦ (Real.sokhotskiRealKernel ε ω : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hε.ne')
      have h2 : Continuous fun ω : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sokhotskiDeltaKernel hε.ne'))
      have hodd : (∫ ω in (-1 : ℝ)..1, Real.sokhotskiRealKernel ε ω) = 0 := by
        have h1' := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (Real.sokhotskiRealKernel ε)
        have hneg_fn : (fun x : ℝ ↦ Real.sokhotskiRealKernel ε (-x)) =
            fun x : ℝ ↦ -Real.sokhotskiRealKernel ε x := by
          ext x; simp [Real.sokhotskiRealKernel_def]; ring
        rw [neg_neg, hneg_fn, intervalIntegral.integral_neg] at h1'
        linarith
      rw [intervalIntegral.integral_congr fun ω _ ↦ Complex.sokhotskiKernelAdd_eq_sub ε ω,
        intervalIntegral.integral_sub (h1.intervalIntegrable (-1) 1) (h2.intervalIntegrable (-1) 1),
        intervalIntegral.integral_ofReal, hodd,
        Complex.ofReal_zero, zero_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, Real.integral_sokhotskiDeltaKernel hε (-1) 1,
        neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
    have hlim_atan : Tendsto (fun ε : ℝ ↦ 2 * Real.arctan (1 / ε)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        tendsto_inv_nhdsGT_zero
      simpa [one_div, two_mul, add_halves] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    refine ((Complex.continuous_ofReal.tendsto Real.pi).comp hlim_atan
      |>.const_mul Complex.I).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heval ε hε).symm
  have hcomb := ((tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul
    ((hlocal_lim.add ((tendsto_const_nhds (x := f t - fInf)).mul hjump_ker)).add houter_lim)).add
    (tendsto_const_nhds (x := -(1 / 2 : ℂ) * fInf))
  have htarget : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (((∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        (f t - fInf) * (-(Complex.I * Real.pi))) +
        (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) +
      -(1 / 2 : ℂ) * fInf =
      -(1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t := by
    unfold cauchyPrincipalValue
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsplit : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((f t - fInf) * (-(Complex.I * Real.pi))) +
        -(1 / 2 : ℂ) * fInf = -(1 / 2 : ℂ) * f t := by
      field_simp [hpi, Complex.I_ne_zero]
      ring
    linear_combination hsplit
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hzim : ((t : ℂ) - Complex.I * (ε : ℂ)).im = -ε := by simp
  have hnot : ¬ (0 < ((t : ℂ) - Complex.I * (ε : ℂ)).im) := by rw [hzim]; linarith
  have hneg : ((t : ℂ) - Complex.I * (ε : ℂ)).im < 0 := by rw [hzim]; linarith
  unfold cauchyTransform
  rw [ite_eq_right hnot, ite_eq_left hneg]
  congr 2
  have hint_full := integrable_sub_limit_div_sub hμ hf hfInf
    (z := (t : ℂ) - Complex.I * (ε : ℂ)) (by simp [hε.ne'])
  rw [← integral_add_compl measurableSet_Ioo hint_full]
  congr 1
  have hint_ker : IntegrableOn
      (fun τ : ℝ ↦ (f t - fInf) * Complex.sokhotskiKernelAdd ε (τ - t))
      (Ioo (t - 1) (t + 1)) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := f t - fInf)).mul_continuousOn
      ((Complex.continuous_sokhotskiKernelAdd hε.ne').comp
        (continuous_id.sub continuous_const)).continuousOn
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_loc : IntegrableOn
      (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ))))
      (Ioo (t - 1) (t + 1)) := by
    refine (hint_full.integrableOn.sub hint_ker).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]
    rw [Complex.sokhotskiKernelAdd_def]
    have hden_eq : ((τ - t : ℝ) : ℂ) + Complex.I * (ε : ℂ) =
        (τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)) := by push_cast; ring
    rw [hden_eq, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [← integral_const_mul, ← integral_add hint_loc hint_ker]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [Complex.sokhotskiKernelAdd_def]
  have hden_eq : ((τ - t : ℝ) : ℂ) + Complex.I * (ε : ℂ) =
      (τ : ℂ) - ((t : ℂ) - Complex.I * (ε : ℂ)) := by push_cast; ring
  rw [hden_eq, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Proposition `prop:SP`, Equation `eq:jump_cond` (1): Sokhotski--Plemelj jump formula
$F_+(t) - F_-(t) = f(t)$ for all $t \in \mathbb{R}$. -/
theorem sokhotski_plemelj_jump {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        cauchyTransform f fInf ((t : ℂ) + Complex.I * (ε : ℂ)) -
          cauchyTransform f fInf ((t : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (f t)) := by
  have h := (tendsto_cauchyTransform_above hμ hf hfInf t).sub
    (tendsto_cauchyTransform_below hμ hf hfInf t)
  convert h using 2
  ring

/-- Proposition `prop:SP`, Equation `eq:jump_cond` (2): Sokhotski--Plemelj principal-value
sum formula
$$F_+(t) + F_-(t) = \frac{1}{\pi i}\,\mathrm{p.v.}\int_{\mathbb{R}}\frac{f(\tau)}{\tau - t}\,d\tau$$
for all $t \in \mathbb{R}$. -/
theorem sokhotski_plemelj_pv {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        cauchyTransform f fInf ((t : ℂ) + Complex.I * (ε : ℂ)) +
          cauchyTransform f fInf ((t : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 ((Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t)) := by
  have h := (tendsto_cauchyTransform_above hμ hf hfInf t).add
    (tendsto_cauchyTransform_below hμ hf hfInf t)
  convert h using 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- Proposition `prop:SP`: `cauchyPrincipalValue` equals the symmetric Cauchy principal value
limit $\lim_{\varepsilon \to 0^+, R \to +\infty}\left(
\int_{t-R}^{t-\varepsilon} \frac{f(\tau)}{\tau - t}\,d\tau
+ \int_{t+\varepsilon}^{t+R} \frac{f(\tau)}{\tau - t}\,d\tau\right)$. -/
theorem cauchyPrincipalValue_eq_tendsto {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        (∫ τ in (t - p.2)..(t - p.1), f τ / ((τ : ℂ) - (t : ℂ))) +
        (∫ τ in (t + p.1)..(t + p.2), f τ / ((τ : ℂ) - (t : ℂ))))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (cauchyPrincipalValue f fInf t)) := by
  have hint_loc := integrableOn_local_diff hμ hf t
  have hint_out := integrableOn_outer_diff hμ hf hfInf t
  have h_inner : Tendsto (fun ε : ℝ ↦
      ∫ τ in Ioo (t - 1) (t + 1),
        (Ioc ε 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - f t) / ((τ : ℂ) - (t : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ ‖(f τ - f t) / ((τ : ℂ) - (t : ℂ))‖) ?_ ?_ hint_loc.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine AEStronglyMeasurable.mul ?_ hint_loc.aestronglyMeasurable
      exact (Measurable.indicator measurable_const measurableSet_Ioc |>.comp
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with τ
      rw [norm_mul]
      by_cases hmem : |τ - t| ∈ Ioc ε 1
      · simp [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, norm_zero, zero_mul]
        exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with
        τ (hτ : τ ∈ Ioo (t - 1) (t + 1)) (hτ_ne : τ ≠ t)
      have habs_pos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hτ_ne)
      have habs_le1 : |τ - t| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsGT habs_pos] with ε (hε : ε ∈ Ioo 0 |τ - t|)
      simp [Set.indicator_of_mem (show |τ - t| ∈ Ioc ε 1 from ⟨hε.2, habs_le1⟩)]
  have h_outer : Tendsto (fun R : ℝ ↦
      ∫ τ in (Ioo (t - 1) (t + 1))ᶜ,
        (Ico 1 R).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - fInf) / ((τ : ℂ) - (t : ℂ))))
      atTop
      (𝓝 (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ ↦ ‖(f τ - fInf) / ((τ : ℂ) - (t : ℂ))‖) ?_ ?_ hint_out.norm ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R _
      refine AEStronglyMeasurable.mul ?_ hint_out.aestronglyMeasurable
      exact (Measurable.indicator measurable_const measurableSet_Ico |>.comp
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R _
      filter_upwards with τ
      rw [norm_mul]
      by_cases hmem : |τ - t| ∈ Ico 1 R
      · simp [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, norm_zero, zero_mul]
        exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have habs_ge1 : 1 ≤ |τ - t| := by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (|τ - t|)] with R hR
      simp [Set.indicator_of_mem (show |τ - t| ∈ Ico 1 R from ⟨habs_ge1, hR⟩)]
  have hprod_lim := (h_inner.comp tendsto_fst).add (h_outer.comp tendsto_snd)
  refine hprod_lim.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_gt_atTop (1 : ℝ))] with
    p ⟨(hε : p.1 ∈ Ioo 0 1), (hR : 1 < p.2)⟩
  dsimp only [Function.comp_apply]
  have hcont_on : ∀ a b : ℝ, t ∉ Icc a b →
      ContinuousOn (fun τ : ℝ ↦ f τ / ((τ : ℂ) - (t : ℂ))) (Icc a b) := by
    intro a b ht_not
    refine hf.1.continuousOn.div (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
    intro τ hτ h0
    have h1 : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
    exact ht_not (h1 ▸ hτ)
  have hinv_odd : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ τ in (t - b)..(t - a), ((τ : ℂ) - (t : ℂ))⁻¹) +
      (∫ τ in (t + a)..(t + b), ((τ : ℂ) - (t : ℂ))⁻¹) = 0 := by
    intro a b ha _
    have hcomp1 := intervalIntegral.integral_comp_sub_right
      (f := fun ω : ℝ ↦ ((ω : ℂ))⁻¹) (a := t - b) (b := t - a) t
    have hcomp2 := intervalIntegral.integral_comp_sub_right
      (f := fun ω : ℝ ↦ ((ω : ℂ))⁻¹) (a := t + a) (b := t + b) t
    simp only [sub_sub_cancel_left, add_sub_cancel_left, Complex.ofReal_sub] at hcomp1 hcomp2
    rw [hcomp1, hcomp2]
    have hneg := intervalIntegral.integral_comp_neg (a := a) (b := b) (fun ω : ℝ ↦ ((ω : ℂ))⁻¹)
    have hcongr : (∫ x in a..b, ((-x : ℝ) : ℂ)⁻¹) = -∫ x in a..b, ((x : ℂ))⁻¹ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      simp
    rw [← hneg, hcongr, neg_add_cancel]
  -- Split `Ioo (t - 1) (t + 1)` into `Ioo (t - 1) (t - ε)` and `Ioo (t + ε) (t + 1)`
  have h_in_split :
      (∫ τ in Ioo (t - 1) (t + 1),
        (Ioc p.1 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - f t) / ((τ : ℂ) - (t : ℂ)))) =
      (∫ τ in (t - 1)..(t - p.1), f τ / ((τ : ℂ) - (t : ℂ))) +
      (∫ τ in (t + p.1)..(t + 1), f τ / ((τ : ℂ) - (t : ℂ))) := by
    have hsub1 : Ioo (t - 1) (t - p.1) ⊆ Ioo (t - 1) (t + 1) := by
      intro τ hτ; exact ⟨hτ.1, by linarith [hτ.2, hε.1, hε.2]⟩
    have hsub2 : Ioo (t + p.1) (t + 1) ⊆ Ioo (t - 1) (t + 1) := by
      intro τ hτ; exact ⟨by linarith [hτ.1, hε.1, hε.2], hτ.2⟩
    have hdisj : Disjoint (Ioo (t - 1) (t - p.1)) (Ioo (t + p.1) (t + 1)) := by
      rw [Set.disjoint_left]; intro τ h1 h2; linarith [h1.2, h2.1, hε.1]
    have hae_eq :
        (fun τ : ℝ ↦ (Ioc p.1 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - f t) / ((τ : ℂ) - (t : ℂ)))) =ᶠ[ae (volume.restrict (Ioo (t - 1) (t + 1)))]
        (Ioo (t - 1) (t - p.1) ∪ Ioo (t + p.1) (t + 1)).indicator
          (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [mem_Ioo] at hτ
      set ε := p.1
      have hiff : |τ - t| ∈ Ioc ε 1 ↔ τ ∈ Ioo (t - 1) (t - ε) ∪ Ioo (t + ε) (t + 1) := by
        simp only [mem_Ioc, mem_Ioo, mem_union]
        by_cases hle : τ ≤ t
        · rw [abs_of_nonpos (by linarith)]
          constructor
          · rintro ⟨h1, _⟩; left; exact ⟨hτ.1, by linarith⟩
          · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact ⟨by linarith, by linarith [hτ.1]⟩
            · linarith [hε.1]
        · rw [abs_of_pos (by linarith)]
          constructor
          · rintro ⟨h1, _⟩; right; exact ⟨by linarith, hτ.2⟩
          · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · linarith [hε.1]
            · exact ⟨by linarith, by linarith [hτ.2]⟩
      by_cases hmem : |τ - t| ∈ Ioc ε 1
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), one_mul]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem), zero_mul]
    rw [integral_congr_ae hae_eq,
      setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
      inter_eq_self_of_subset_right (union_subset hsub1 hsub2),
      setIntegral_union hdisj measurableSet_Ioo
        (hint_loc.mono_set hsub1) (hint_loc.mono_set hsub2),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [hε.2] : t - 1 ≤ t - p.1),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [hε.2] : t + p.1 ≤ t + 1)]
    have hc1 : ContinuousOn (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
        (Icc (t - 1) (t - p.1)) := by
      refine (hf.1.sub continuous_const).continuousOn.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.2, hε.1]
    have hc2 : ContinuousOn (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
        (Icc (t + p.1) (t + 1)) := by
      refine (hf.1.sub continuous_const).continuousOn.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.1, hε.1]
    have hinv_c1 : ContinuousOn (fun τ : ℝ ↦ f t * ((τ : ℂ) - (t : ℂ))⁻¹)
        (Icc (t - 1) (t - p.1)) := by
      refine continuousOn_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ ?_)
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.2, hε.1]
    have hinv_c2 : ContinuousOn (fun τ : ℝ ↦ f t * ((τ : ℂ) - (t : ℂ))⁻¹)
        (Icc (t + p.1) (t + 1)) := by
      refine continuousOn_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ ?_)
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.1, hε.1]
    have hs1 : (∫ τ in (t - 1)..(t - p.1), f τ / ((τ : ℂ) - (t : ℂ))) =
        (∫ τ in (t - 1)..(t - p.1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        f t * ∫ τ in (t - 1)..(t - p.1), ((τ : ℂ) - (t : ℂ))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (by linarith [hε.2]))
          (hinv_c1.intervalIntegrable_of_Icc (by linarith [hε.2]))]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    have hs2 : (∫ τ in (t + p.1)..(t + 1), f τ / ((τ : ℂ) - (t : ℂ))) =
        (∫ τ in (t + p.1)..(t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        f t * ∫ τ in (t + p.1)..(t + 1), ((τ : ℂ) - (t : ℂ))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc (by linarith [hε.2]))
          (hinv_c2.intervalIntegrable_of_Icc (by linarith [hε.2]))]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    rw [hs1, hs2]
    have h0 := hinv_odd p.1 1 hε.1 hε.2.le
    linear_combination -(f t) * h0
  -- Split `(Ioo (t - 1) (t + 1))ᶜ` into `Ioc (t - R) (t - 1)` and `Ico (t + 1) (t + R)`
  have h_out_split :
      (∫ τ in (Ioo (t - 1) (t + 1))ᶜ,
        (Ico 1 p.2).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) =
      (∫ τ in (t - p.2)..(t - 1), f τ / ((τ : ℂ) - (t : ℂ))) +
      (∫ τ in (t + 1)..(t + p.2), f τ / ((τ : ℂ) - (t : ℂ))) := by
    have hsub1 : Ioc (t - p.2) (t - 1) ⊆ (Ioo (t - 1) (t + 1))ᶜ := by
      intro τ hτ hmem; linarith [hτ.2, hmem.1]
    have hsub2 : Ico (t + 1) (t + p.2) ⊆ (Ioo (t - 1) (t + 1))ᶜ := by
      intro τ hτ hmem; linarith [hτ.1, hmem.2]
    have hdisj : Disjoint (Ioc (t - p.2) (t - 1)) (Ico (t + 1) (t + p.2)) := by
      rw [Set.disjoint_left]; intro τ h1 h2; linarith [h1.2, h2.1]
    have hae_eq :
        (fun τ : ℝ ↦ (Ico 1 p.2).indicator (fun _ : ℝ ↦ (1 : ℂ)) |τ - t| *
          ((f τ - fInf) / ((τ : ℂ) - (t : ℂ)))) =ᶠ[ae (volume.restrict (Ioo (t - 1) (t + 1))ᶜ)]
        (Ioc (t - p.2) (t - 1) ∪ Ico (t + 1) (t + p.2)).indicator
          (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - (t : ℂ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ (hτ : τ ∉ Ioo (t - 1) (t + 1))
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτ
      have hiff : |τ - t| ∈ Ico 1 p.2 ↔ τ ∈ Ioc (t - p.2) (t - 1) ∪ Ico (t + 1) (t + p.2) := by
        simp only [mem_Ico, mem_union, mem_Ioc]
        rcases hτ with hle | hge
        · rw [abs_of_nonpos (by linarith)]
          constructor
          · rintro ⟨h1, h2⟩; left; exact ⟨by linarith, by linarith⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
            · exact ⟨by linarith, by linarith⟩
            · linarith
        · rw [abs_of_nonneg (by linarith)]
          constructor
          · rintro ⟨h1, h2⟩; right; exact ⟨by linarith, by linarith⟩
          · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
            · linarith
            · exact ⟨by linarith, by linarith⟩
      by_cases hmem : |τ - t| ∈ Ico 1 p.2
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), one_mul]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem), zero_mul]
    rw [integral_congr_ae hae_eq,
      setIntegral_indicator (measurableSet_Ioc.union measurableSet_Ico),
      inter_eq_self_of_subset_right (union_subset hsub1 hsub2),
      setIntegral_union hdisj measurableSet_Ico
        (hint_out.mono_set hsub1) (hint_out.mono_set hsub2),
      MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : t - p.2 ≤ t - 1),
      ← intervalIntegral.integral_of_le (by linarith : t + 1 ≤ t + p.2)]
    have hc1 : ContinuousOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))
        (Icc (t - p.2) (t - 1)) := by
      refine (hf.1.sub continuous_const).continuousOn.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.2]
    have hc2 : ContinuousOn (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - (t : ℂ)))
        (Icc (t + 1) (t + p.2)) := by
      refine (hf.1.sub continuous_const).continuousOn.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.1]
    have hinv_c1 : ContinuousOn (fun τ : ℝ ↦ fInf * ((τ : ℂ) - (t : ℂ))⁻¹)
        (Icc (t - p.2) (t - 1)) := by
      refine continuousOn_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ ?_)
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.2]
    have hinv_c2 : ContinuousOn (fun τ : ℝ ↦ fInf * ((τ : ℂ) - (t : ℂ))⁻¹)
        (Icc (t + 1) (t + p.2)) := by
      refine continuousOn_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ ?_)
      intro τ hτ h0
      have : τ = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      linarith [hτ.1]
    have hs1 : (∫ τ in (t - p.2)..(t - 1), f τ / ((τ : ℂ) - (t : ℂ))) =
        (∫ τ in (t - p.2)..(t - 1), (f τ - fInf) / ((τ : ℂ) - (t : ℂ))) +
        fInf * ∫ τ in (t - p.2)..(t - 1), ((τ : ℂ) - (t : ℂ))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (by linarith))
          (hinv_c1.intervalIntegrable_of_Icc (by linarith))]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    have hs2 : (∫ τ in (t + 1)..(t + p.2), f τ / ((τ : ℂ) - (t : ℂ))) =
        (∫ τ in (t + 1)..(t + p.2), (f τ - fInf) / ((τ : ℂ) - (t : ℂ))) +
        fInf * ∫ τ in (t + 1)..(t + p.2), ((τ : ℂ) - (t : ℂ))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc (by linarith))
          (hinv_c2.intervalIntegrable_of_Icc (by linarith))]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    rw [hs1, hs2]
    have h0 := hinv_odd 1 p.2 zero_lt_one hR.le
    linear_combination -fInf * h0
  rw [h_in_split, h_out_split]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_on (t - p.2) (t - 1) (fun h ↦ by linarith [h.2])).intervalIntegrable_of_Icc
      (by linarith))
    ((hcont_on (t - 1) (t - p.1) (fun h ↦ by linarith [h.2, hε.1])).intervalIntegrable_of_Icc
      (by linarith [hε.2]))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_on (t + p.1) (t + 1) (fun h ↦ by linarith [h.1, hε.1])).intervalIntegrable_of_Icc
      (by linarith [hε.2]))
    ((hcont_on (t + 1) (t + p.2) (fun h ↦ by linarith [h.1])).intervalIntegrable_of_Icc
      (by linarith))
  rw [← hadj1, ← hadj2]
  ring

/-- Proposition `prop:SP`: sectional analyticity of `cauchyTransform` on
$\mathbb{C} \setminus \mathbb{R}$. -/
theorem differentiableOn_cauchyTransform {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) :
    DifferentiableOn ℂ (cauchyTransform f fInf) {z : ℂ | z.im ≠ 0} := by
  intro z₀ (hz₀ : z₀.im ≠ 0)
  have hint0 := integrable_sub_limit_div_sub hμ hf hfInf hz₀
  let r : ℝ := |z₀.im| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hz₀)
  have hball_mem : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z : ℂ ↦ fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z))
    (F' := fun z : ℂ ↦ fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z) ^ 2)
    hball_mem
    (Eventually.of_forall fun z ↦
      aestronglyMeasurable_div_ofReal_sub (fun τ ↦ f τ - fInf) (hf.1.sub continuous_const) z)
    hint0
    (by
      simp only [div_eq_mul_inv]
      exact (hf.1.sub continuous_const).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.sub continuous_const).pow
          2).measurable.inv.aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun τ z (hz : dist z z₀ < r) ↦ ?_
      rw [dist_eq_norm] at hz
      have hden_pos : r ≤ ‖(τ : ℂ) - z‖ := by
        have h1 : |z.im| ≤ ‖(τ : ℂ) - z‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm ((τ : ℂ) - z)
        have h2 : |z₀.im| - |z.im| ≤ |z₀.im - z.im| := abs_sub_abs_le_abs_sub _ _
        have h3 : |z₀.im - z.im| ≤ ‖z₀ - z‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (z₀ - z)
        rw [norm_sub_rev] at h3
        simp only [r] at hz ⊢
        linarith
      have hcmp : ‖(τ : ℂ) - z₀‖ ≤ 2 * ‖(τ : ℂ) - z‖ := by
        calc ‖(τ : ℂ) - z₀‖
          _ ≤ ‖(τ : ℂ) - z‖ + ‖z - z₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le ((τ : ℂ) - z) (z - z₀)
          _ ≤ ‖(τ : ℂ) - z‖ + r := add_le_add_right hz.le _
          _ ≤ 2 * ‖(τ : ℂ) - z‖ := by linarith
      rw [norm_div, norm_pow, norm_div]
      have hz0_pos : 0 < ‖(τ : ℂ) - z₀‖ := by
        rw [norm_pos_iff]
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
        exact hz₀ him
      calc ‖f τ - fInf‖ / ‖(τ : ℂ) - z‖ ^ 2
        _ ≤ ‖f τ - fInf‖ / (r * (‖(τ : ℂ) - z₀‖ / 2)) := by
            gcongr
            nlinarith
        _ = (2 / r) * (‖f τ - fInf‖ / ‖(τ : ℂ) - z₀‖) := by ring)
    (hint0.norm.const_mul (2 / r))
    (Eventually.of_forall fun τ z (hz : dist z z₀ < r) ↦ by
      rw [dist_eq_norm] at hz
      have hden_ne : (τ : ℂ) - z ≠ 0 := by
        intro h0
        have him : z.im = 0 := by
          have := congrArg Complex.im h0; simp at this; linarith
        have h1 : |z₀.im| ≤ ‖z - z₀‖ := by
          simpa [him, Complex.sub_im, zero_sub, abs_neg] using Complex.abs_im_le_norm (z - z₀)
        have hpos_im : 0 < |z₀.im| := abs_pos.mpr hz₀
        simp only [r] at hz; linarith
      have h1 : HasDerivAt (fun w : ℂ ↦ (τ : ℂ) - w) (-1) z := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h : ∀ᶠ h : ℂ in 𝓝[≠] 0,
            h⁻¹ • (((τ : ℂ) - (z + h)) - ((τ : ℂ) - z)) = (-1 : ℂ) := by
          filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
          rw [smul_eq_mul, show ((τ : ℂ) - (z + h)) - ((τ : ℂ) - z) = -h by ring,
            mul_neg, inv_mul_cancel₀ hh]
        exact tendsto_const_nhds.congr' (h.mono fun _ hh ↦ hh.symm)
      have h2 := h1.inv hden_ne
      have h3 := h2.const_mul (f τ - fInf)
      exact h3.congr_deriv (by field_simp [hden_ne]))
  have hconst_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ if 0 < z.im then (1 / 2 : ℂ) * fInf
        else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0) z₀ := by
    rcases lt_or_gt_of_ne hz₀ with hneg | hpos
    · have hev : ∀ᶠ z : ℂ in 𝓝 z₀,
          (if 0 < z.im then (1 / 2 : ℂ) * fInf else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0) =
          -(1 / 2 : ℂ) * fInf := by
        filter_upwards [Complex.continuous_im.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)]
          with z (hz : z.im < 0)
        rw [ite_eq_right (not_lt.mpr hz.le), ite_eq_left hz]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
    · have hev : ∀ᶠ z : ℂ in 𝓝 z₀,
          (if 0 < z.im then (1 / 2 : ℂ) * fInf else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0) =
          (1 / 2 : ℂ) * fInf := by
        filter_upwards [Complex.continuous_im.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)]
          with z (hz : 0 < z.im)
        rw [ite_eq_left hz]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
  exact (((differentiableAt_const _).mul hderiv.2.differentiableAt).add
    hconst_diff).differentiableWithinAt

private lemma integrableOn_abs_rpow_compl_Ioo {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    IntegrableOn (fun ω : ℝ ↦ |ω| ^ (-1 - μ)) (Ioo (-r) r)ᶜ := by
  have hp : IntegrableOn (fun ω : ℝ ↦ ω ^ (-1 - μ)) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hr
  have hn : IntegrableOn (fun ω : ℝ ↦ (-ω) ^ (-1 - μ)) (Iio (-r)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Ioi r = Iio (-r) := by
      ext ω; simp [mem_Iio]
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hp
  have hunion : Iio (-r) ∪ {-r} ∪ {r} ∪ Ioi r = (Ioo (-r) r)ᶜ := by
    ext ω
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_compl_iff, mem_Ioo,
      not_and_or, not_lt]
    constructor
    · rintro (((h | rfl) | rfl) | h)
      · left; exact h.le
      · left; exact le_rfl
      · right; exact le_rfl
      · right; exact h.le
    · rintro (h | h)
      · rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inl (Or.inl (Or.inl hlt))
        · exact Or.inl (Or.inl (Or.inr heq))
      · rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Or.inr heq.symm)
  rw [← hunion]
  refine (((hn.congr_fun (fun ω (hω : ω < -r) ↦ by simp [abs_of_nonpos (by linarith : ω ≤ 0)])
      measurableSet_Iio).union
    (integrableOn_singleton (hx := by simp))).union
    (integrableOn_singleton (hx := by simp))).union
    (hp.congr_fun (fun ω (hω : r < ω) ↦ by simp [abs_of_pos (by linarith : 0 < ω)])
      measurableSet_Ioi)

/-- Proposition `prop:SP`: uniform boundedness of `cauchyTransform` on
$\mathbb{C} \setminus \mathbb{R}$ (and in particular at infinity). -/
theorem cauchyTransform_bounded {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.im ≠ 0 → ‖cauchyTransform f fInf z‖ ≤ C := by
  obtain ⟨fInf', hfInf'_top, _, a, b, κ', ha, hb, hκ', hdecay⟩ := hf.exists_limit_at_infinity hμ
  have hInf_eq : fInf = fInf' := tendsto_nhds_unique hfInf hfInf'_top
  subst hInf_eq
  obtain ⟨L, hL, hloc⟩ := hf.uniform_unit_holder hμ
  obtain ⟨M, hM, hbound⟩ := hf.bounded hμ
  let m0 : ℝ := min (-a) b
  have hm0 : 0 < m0 := lt_min (neg_pos.mpr ha) hb
  let I_loc : ℝ := ∫ ω : ℝ in Ioo (-1) 1, L * |ω| ^ (μ - 1)
  let I_out : ℝ := ∫ ω : ℝ in (Ioo (-1) 1)ᶜ, |ω| ^ (-1 - μ)
  have hint_out_0 : IntegrableOn (fun ω : ℝ ↦ |ω| ^ (-1 - μ)) (Ioo (-1) 1)ᶜ :=
    integrableOn_abs_rpow_compl_Ioo hμ zero_lt_one
  have hint_out_ab : IntegrableOn (fun ω : ℝ ↦ |ω| ^ (-1 - μ)) (Icc a b)ᶜ := by
    have hsub : (Icc a b)ᶜ ⊆ (Ioo (-m0) m0)ᶜ := by
      intro τ hτ hmem; apply hτ
      have h1 : a ≤ -m0 := by
        have := min_le_left (-a) b; dsimp [m0]; linarith
      have h2 : m0 ≤ b := min_le_right (-a) b
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact (integrableOn_abs_rpow_compl_Ioo hμ hm0).mono_set hsub
  let I_out_ab : ℝ := ∫ ω : ℝ in (Icc a b)ᶜ, |ω| ^ (-1 - μ)
  let C : ℝ := (2 * Real.pi)⁻¹ *
    (I_loc + 2 * M * Real.pi + (2 * M * (b - a) + κ' * (I_out_ab + I_out))) + ‖fInf‖ + 1
  have hI_loc_nn : 0 ≤ I_loc := setIntegral_nonneg measurableSet_Ioo fun ω _ ↦ by positivity
  have hI_out_nn : 0 ≤ I_out := setIntegral_nonneg measurableSet_Ioo.compl fun ω _ ↦ by positivity
  have hI_out_ab_nn : 0 ≤ I_out_ab :=
    setIntegral_nonneg measurableSet_Icc.compl fun ω _ ↦ by positivity
  have hba_nn : 0 ≤ b - a := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hint_full := integrable_sub_limit_div_sub hμ hf hfInf hz
  have hsplit : (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z)) =
      (∫ τ in Ioo (x - 1) (x + 1), (f τ - fInf) / ((τ : ℂ) - z)) +
      (∫ τ in (Ioo (x - 1) (x + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - z)) :=
    (integral_add_compl measurableSet_Ioo hint_full).symm
  have hloc_bound :
      ‖∫ τ in Ioo (x - 1) (x + 1), (f τ - fInf) / ((τ : ℂ) - z)‖ ≤ I_loc + 2 * M * Real.pi := by
    have hint_k : IntegrableOn (fun τ : ℝ ↦ (f x - fInf) * ((τ : ℂ) - z)⁻¹)
        (Ioo (x - 1) (x + 1)) := by
      refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := f x - fInf)).mul_continuousOn
        (Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const)
          fun τ h0 ↦ ?_).continuousOn
        isCompact_Icc).mono_set Ioo_subset_Icc_self
      have him := congrArg Complex.im h0
      simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, Complex.zero_im,
        zero_sub, neg_eq_zero] at him
      exact hz him
    have hint_d : IntegrableOn (fun τ : ℝ ↦ (f τ - f x) / ((τ : ℂ) - z))
        (Ioo (x - 1) (x + 1)) := by
      refine (hint_full.integrableOn.sub hint_k).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      simp only [div_eq_mul_inv, sub_eq_add_neg]; ring
    have heq_in : (∫ τ in Ioo (x - 1) (x + 1), (f τ - fInf) / ((τ : ℂ) - z)) =
        (∫ τ in Ioo (x - 1) (x + 1), (f τ - f x) / ((τ : ℂ) - z)) +
        (f x - fInf) * (∫ τ in Ioo (x - 1) (x + 1), ((τ : ℂ) - z)⁻¹) := by
      rw [← integral_const_mul, ← integral_add hint_d hint_k]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    have hb1 : ‖∫ τ in Ioo (x - 1) (x + 1), (f τ - f x) / ((τ : ℂ) - z)‖ ≤ I_loc := by
      have hdom_int := integrable_unit_rpow_sub L μ x hμ
      calc ‖∫ τ in Ioo (x - 1) (x + 1), (f τ - f x) / ((τ : ℂ) - z)‖
        _ ≤ ∫ τ in Ioo (x - 1) (x + 1), L * |τ - x| ^ (μ - 1) := by
            refine norm_integral_le_of_norm_le hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with
              τ hτ (hτ_ne : τ ≠ x)
            have hden : |τ - x| ≤ ‖(τ : ℂ) - z‖ := by
              simpa [Complex.sub_re, x] using Complex.abs_re_le_norm ((τ : ℂ) - z)
            rw [norm_div]
            calc ‖f τ - f x‖ / ‖(τ : ℂ) - z‖
              _ ≤ (L * |τ - x| ^ μ) / |τ - x| :=
                  div_le_div₀ (by positivity) (hloc x τ hτ)
                    (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden
              _ = L * |τ - x| ^ (μ - 1) := by
                  conv_lhs => rw [show μ = (μ - 1) + 1 by ring]
                  rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)), Real.rpow_one,
                    ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)).ne']
        _ = I_loc := by
            have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x)
            have hemb := (Homeomorph.addRight (-x)).measurableEmbedding
            have hpre : (fun τ : ℝ ↦ τ + -x) ⁻¹' Ioo (-1) 1 = Ioo (x - 1) (x + 1) := by
              ext τ; simp only [mem_preimage, mem_Ioo]
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
            rw [← hpre]
            convert hmp.setIntegral_preimage_emb hemb (fun ω : ℝ ↦ L * |ω| ^ (μ - 1))
              (Ioo (-1) 1) using 2
    have hb2 : ‖(f x - fInf) * (∫ τ in Ioo (x - 1) (x + 1), ((τ : ℂ) - z)⁻¹)‖ ≤
        2 * M * Real.pi := by
      have hfx : ‖f x - fInf‖ ≤ 2 * M := by
        have hInf_le : ‖fInf‖ ≤ M :=
          le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hfInf)
            tendsto_const_nhds (Eventually.of_forall hbound)
        calc ‖f x - fInf‖ ≤ ‖f x‖ + ‖fInf‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound x) hInf_le
          _ = 2 * M := by ring
      have hker : ‖∫ τ in Ioo (x - 1) (x + 1), ((τ : ℂ) - z)⁻¹‖ ≤ Real.pi := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1)]
        have hcomp := intervalIntegral.integral_comp_sub_right
          (f := fun ω : ℝ ↦ ((ω : ℂ) - Complex.I * (y : ℂ))⁻¹) (a := x - 1) (b := x + 1) x
        simp only [sub_sub_cancel_left, add_sub_cancel_left] at hcomp
        have hcongr_in : (∫ τ in (x - 1)..(x + 1), ((τ : ℂ) - z)⁻¹) =
            ∫ τ in (x - 1)..(x + 1), (((τ - x : ℝ) : ℂ) - Complex.I * (y : ℂ))⁻¹ := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          congr 1; rw [← Complex.re_add_im z]; dsimp [y]; push_cast; ring
        rw [hcongr_in, hcomp]
        have h1 : Continuous fun ω : ℝ ↦ (Real.sokhotskiRealKernel y ω : ℂ) :=
          Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hz)
        have h2 : Continuous fun ω : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel y ω : ℂ) :=
          continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_sokhotskiDeltaKernel hz))
        have hodd : (∫ ω in (-1 : ℝ)..1, Real.sokhotskiRealKernel y ω) = 0 := by
          have h1' := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
            (Real.sokhotskiRealKernel y)
          have hneg_fn : (fun u : ℝ ↦ Real.sokhotskiRealKernel y (-u)) =
              fun u : ℝ ↦ -Real.sokhotskiRealKernel y u := by
            ext u; simp [Real.sokhotskiRealKernel_def]; ring
          rw [neg_neg, hneg_fn, intervalIntegral.integral_neg] at h1'
          linarith
        rw [intervalIntegral.integral_congr fun ω _ ↦
              (Complex.sokhotskiKernelSub_def y ω).symm.trans
                (Complex.sokhotskiKernelSub_eq_add y ω),
          intervalIntegral.integral_add
            (h1.intervalIntegrable (-1) 1) (h2.intervalIntegrable (-1) 1),
          intervalIntegral.integral_ofReal, hodd,
          Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hz with hy_neg | hy_pos
        · have hpos := neg_pos.mpr hy_neg
          rw [show (∫ ω in (-1 : ℝ)..1, Real.sokhotskiDeltaKernel y ω) =
              -(∫ ω in (-1 : ℝ)..1, Real.sokhotskiDeltaKernel (-y) ω) by
              simp [Real.sokhotskiDeltaKernel_neg_left],
            abs_neg, Real.integral_sokhotskiDeltaKernel hpos (-1) 1,
            neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [(abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
            (Real.arctan_lt_pi_div_two _).le⟩ : |Real.arctan (1 / (-y))| ≤ Real.pi / 2)]
        · rw [Real.integral_sokhotskiDeltaKernel hy_pos (-1) 1,
            neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [(abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
            (Real.arctan_lt_pi_div_two _).le⟩ : |Real.arctan (1 / y)| ≤ Real.pi / 2)]
      rw [norm_mul]
      exact mul_le_mul hfx hker (norm_nonneg _) (by positivity)
    rw [heq_in]
    linarith [norm_add_le (∫ τ in Ioo (x - 1) (x + 1), (f τ - f x) / ((τ : ℂ) - z))
      ((f x - fInf) * (∫ τ in Ioo (x - 1) (x + 1), ((τ : ℂ) - z)⁻¹))]
  have hout_bound :
      ‖∫ τ in (Ioo (x - 1) (x + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - z)‖ ≤
        2 * M * (b - a) + κ' * (I_out_ab + I_out) := by
    let g1 : ℝ → ℝ := (Icc a b).indicator (fun _ : ℝ ↦ 2 * M)
    let g2 : ℝ → ℝ :=
      (Icc a b)ᶜ.indicator (fun τ : ℝ ↦ κ' * (|τ| ^ (-1 - μ) + |τ - x| ^ (-1 - μ)))
    have hint_g1 : IntegrableOn g1 (Ioo (x - 1) (x + 1))ᶜ := by
      have h1 : Integrable g1 volume :=
        (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne)
          (C := 2 * M)).integrable_indicator measurableSet_Icc
      exact h1.integrableOn
    have hint_b : IntegrableOn (fun τ : ℝ ↦ |τ - x| ^ (-1 - μ)) (Ioo (x - 1) (x + 1))ᶜ := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x)
      have hemb := (Homeomorph.addRight (-x)).measurableEmbedding
      have hpre : (fun τ : ℝ ↦ τ + -x) ⁻¹' (Ioo (-1) 1)ᶜ = (Ioo (x - 1) (x + 1))ᶜ := by
        ext τ; simp only [mem_preimage, mem_compl_iff, mem_Ioo]
        constructor <;> intro h hmem <;> apply h <;>
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [← hpre]
      convert (hmp.integrableOn_comp_preimage hemb).mpr hint_out_0 using 2
      simp [sub_eq_add_neg]
    have hint_g2 : IntegrableOn g2 (Ioo (x - 1) (x + 1))ᶜ := by
      have hmeas_ab : MeasurableSet (Icc a b)ᶜ := measurableSet_Icc.compl
      have hmeas_in : MeasurableSet (Ioo (x - 1) (x + 1))ᶜ := measurableSet_Ioo.compl
      have hint_sum : IntegrableOn (fun τ : ℝ ↦ κ' * (|τ| ^ (-1 - μ) + |τ - x| ^ (-1 - μ)))
          ((Icc a b)ᶜ ∩ (Ioo (x - 1) (x + 1))ᶜ) :=
        ((hint_out_ab.mono_set inter_subset_left).add
          (hint_b.mono_set inter_subset_right)).const_mul κ'
      have h1 : Integrable
          (((Icc a b)ᶜ ∩ (Ioo (x - 1) (x + 1))ᶜ).indicator
            (fun τ : ℝ ↦ κ' * (|τ| ^ (-1 - μ) + |τ - x| ^ (-1 - μ)))) volume :=
        hint_sum.integrable_indicator (hmeas_ab.inter hmeas_in)
      refine h1.integrableOn.congr_fun (fun τ (hτ : τ ∈ (Ioo (x - 1) (x + 1))ᶜ) ↦ ?_) hmeas_in
      dsimp [g2]
      by_cases hmem : τ ∈ (Icc a b)ᶜ
      · rw [Set.indicator_of_mem (s := (Icc a b)ᶜ ∩ (Ioo (x - 1) (x + 1))ᶜ) ⟨hmem, hτ⟩,
          Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (s := (Icc a b)ᶜ ∩ (Ioo (x - 1) (x + 1))ᶜ)
          (fun h ↦ hmem h.1), Set.indicator_of_notMem hmem]
    have hdom_ae : ∀ᵐ τ ∂volume.restrict (Ioo (x - 1) (x + 1))ᶜ,
        ‖(f τ - fInf) / ((τ : ℂ) - z)‖ ≤ g1 τ + g2 τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with τ hτ
      have hge1 : 1 ≤ |τ - x| := by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hden : |τ - x| ≤ ‖(τ : ℂ) - z‖ := by
        simpa [Complex.sub_re, x] using Complex.abs_re_le_norm ((τ : ℂ) - z)
      rw [norm_div]
      dsimp [g1, g2]
      by_cases hmem : τ ∈ Icc a b
      · rw [Set.indicator_of_mem hmem,
          Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero]
        have hInf_le : ‖fInf‖ ≤ M :=
          le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hfInf)
            tendsto_const_nhds (Eventually.of_forall hbound)
        calc ‖f τ - fInf‖ / ‖(τ : ℂ) - z‖
          _ ≤ (2 * M) / 1 := div_le_div₀ (by positivity)
              (by linarith [norm_sub_le (f τ) fInf, hbound τ, hInf_le]) zero_lt_one (by linarith)
          _ = 2 * M := div_one _
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem, zero_add]
        have hτ_ne : τ ≠ 0 := fun h0 ↦ hmem ⟨by linarith, by linarith⟩
        have hyoung : |τ| ^ (-μ) * |τ - x| ^ (-1 : ℝ) ≤ |τ| ^ (-1 - μ) + |τ - x| ^ (-1 - μ) := by
          rcases le_total (|τ|⁻¹) (|τ - x|⁻¹) with hle | hle
          · have hle' : |τ - x| ≤ |τ| :=
              (inv_le_inv₀ (abs_pos.mpr hτ_ne) (by linarith)).mp hle
            have h1 : |τ| ^ (-μ) ≤ |τ - x| ^ (-μ) := by
              rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) μ)
                (Real.rpow_le_rpow (abs_nonneg _) hle' hμ.le)
            have h2 : |τ - x| ^ (-μ) * |τ - x| ^ (-1 : ℝ) = |τ - x| ^ (-1 - μ) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
            nlinarith [Real.rpow_nonneg (abs_nonneg (τ - x)) (-1 : ℝ),
              Real.rpow_nonneg (abs_nonneg τ) (-1 - μ)]
          · have h1 : |τ - x| ^ (-1 : ℝ) ≤ |τ| ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact hle
            have h2 : |τ| ^ (-μ) * |τ| ^ (-1 : ℝ) = |τ| ^ (-1 - μ) := by
              rw [← Real.rpow_add (abs_pos.mpr hτ_ne)]; congr 1; ring
            nlinarith [Real.rpow_nonneg (abs_nonneg τ) (-μ),
              Real.rpow_nonneg (abs_nonneg (τ - x)) (-1 - μ)]
        calc ‖f τ - fInf‖ / ‖(τ : ℂ) - z‖
          _ ≤ (κ' * |τ⁻¹| ^ μ) / |τ - x| :=
              div_le_div₀ (by positivity) (hdecay τ hmem) (by linarith) hden
          _ = κ' * (|τ| ^ (-μ) * |τ - x| ^ (-1 : ℝ)) := by
              rw [abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _),
                Real.rpow_neg_one]; ring
          _ ≤ κ' * (|τ| ^ (-1 - μ) + |τ - x| ^ (-1 - μ)) :=
              mul_le_mul_of_nonneg_left hyoung hκ'.le
    have hg1_int : (∫ τ in (Ioo (x - 1) (x + 1))ᶜ, g1 τ) ≤ 2 * M * (b - a) := by
      dsimp [g1]
      rw [setIntegral_indicator measurableSet_Icc]
      calc (∫ τ in (Ioo (x - 1) (x + 1))ᶜ ∩ Icc a b, (2 * M : ℝ))
        _ ≤ ∫ τ in Icc a b, (2 * M : ℝ) :=
            setIntegral_mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (Eventually.of_forall fun _ ↦ by positivity) (ae_of_all _ inter_subset_right)
        _ = 2 * M * (b - a) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ b - a), smul_eq_mul, mul_comm]
    have hg2_int : (∫ τ in (Ioo (x - 1) (x + 1))ᶜ, g2 τ) ≤ κ' * (I_out_ab + I_out) := by
      dsimp [g2]
      rw [setIntegral_indicator (MeasurableSet.compl measurableSet_Icc), integral_const_mul,
        integral_add (hint_out_ab.mono_set inter_subset_right) (hint_b.mono_set inter_subset_left)]
      have h1 : (∫ τ in (Ioo (x - 1) (x + 1))ᶜ ∩ (Icc a b)ᶜ, |τ| ^ (-1 - μ)) ≤ I_out_ab :=
        setIntegral_mono_set hint_out_ab (Eventually.of_forall fun _ ↦ by positivity)
          (ae_of_all _ inter_subset_right)
      have h2 : (∫ τ in (Ioo (x - 1) (x + 1))ᶜ ∩ (Icc a b)ᶜ, |τ - x| ^ (-1 - μ)) ≤ I_out := by
        calc (∫ τ in (Ioo (x - 1) (x + 1))ᶜ ∩ (Icc a b)ᶜ, |τ - x| ^ (-1 - μ))
          _ ≤ ∫ τ in (Ioo (x - 1) (x + 1))ᶜ, |τ - x| ^ (-1 - μ) :=
              setIntegral_mono_set hint_b (Eventually.of_forall fun _ ↦ by positivity)
                (ae_of_all _ inter_subset_left)
          _ = I_out := by
              have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x)
              have hemb := (Homeomorph.addRight (-x)).measurableEmbedding
              have hpre : (fun τ : ℝ ↦ τ + -x) ⁻¹' (Ioo (-1) 1)ᶜ = (Ioo (x - 1) (x + 1))ᶜ := by
                ext τ; simp only [mem_preimage, mem_compl_iff, mem_Ioo]
                constructor <;> intro h hmem <;> apply h <;>
                  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              rw [← hpre]
              convert hmp.setIntegral_preimage_emb hemb (fun ω : ℝ ↦ |ω| ^ (-1 - μ))
                (Ioo (-1) 1)ᶜ using 2
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hκ'.le
    calc ‖∫ τ in (Ioo (x - 1) (x + 1))ᶜ, (f τ - fInf) / ((τ : ℂ) - z)‖
      _ ≤ ∫ τ in (Ioo (x - 1) (x + 1))ᶜ, (g1 τ + g2 τ) :=
          norm_integral_le_of_norm_le (hint_g1.add hint_g2) hdom_ae
      _ = (∫ τ in (Ioo (x - 1) (x + 1))ᶜ, g1 τ) + (∫ τ in (Ioo (x - 1) (x + 1))ᶜ, g2 τ) :=
          integral_add hint_g1 hint_g2
      _ ≤ 2 * M * (b - a) + κ' * (I_out_ab + I_out) := add_le_add hg1_int hg2_int
  unfold cauchyTransform
  have hterm1 : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z))‖ ≤
      (2 * Real.pi)⁻¹ *
        (I_loc + 2 * M * Real.pi + (2 * M * (b - a) + κ' * (I_out_ab + I_out))) := by
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, hsplit]
    exact mul_le_mul_of_nonneg_left
      (le_trans (norm_add_le _ _) (add_le_add hloc_bound hout_bound)) (by positivity)
  have hterm2 : ‖if 0 < z.im then (1 / 2 : ℂ) * fInf
      else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0‖ ≤ ‖fInf‖ := by
    split_ifs <;> simp <;> linarith [norm_nonneg fInf]
  dsimp [C]
  linarith [norm_add_le
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∫ τ : ℝ, (f τ - fInf) / ((τ : ℂ) - z)))
    (if 0 < z.im then (1 / 2 : ℂ) * fInf else if z.im < 0 then -(1 / 2 : ℂ) * fInf else 0)]

end SokhotskiPlemelj

end Papers.arxiv_2604_27951
