module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2610_07404.RadialPolynomialDensity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial Counterexample via a Polynomial Perturbation

This module formalizes Proposition 8 of Olivier Guéant,
*Convex Order Beyond Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures*
(`arXiv:2610.07404`), building on `Papers.«arxiv-2610.07404».RadialPolynomialDensity`:

1. **Planar stop-loss kernel and integration by parts**: exact formula
   $\mathbb{E}[(s|V_2| - t)_+] = \frac{2}{\pi}(\sqrt{s^2 - t^2} - t \arccos(t/s))$ for
   $0 < t < s$, derivative $\frac{\partial}{\partial s}\mathbb{E}[(s|V_2| - t)_+] =
   \frac{2}{\pi}\sqrt{1 - t^2/s^2}$, and exact Beta-type polynomial integration yielding
   $$\mathbb{E}[(S|V_2| - t)_+] - \mathbb{E}[(R|V_2| - t)_+] =
     \frac{32}{315\pi}(1 - t^2)^{5/2}\left(t^2 - \frac{1}{4}\right)^2 \ge 0$$
   on $[0, 1]$, hence $R|V_2| \lesssim_{\mathrm{icx}} S|V_2|$.
2. **Survival function and 1D stop-loss failure at $t = 1/2$**:
   $\mathbb{P}(S > s) - \mathbb{P}(R > s) = P(s)$ on $[0, 1]$ and
   $$\mathbb{E}[(S - 1/2)_+] - \mathbb{E}[(R - 1/2)_+] = -\frac{29}{161280} < 0.$$
3. **Counterexample in every dimension $d \ge 2$ (Proposition 8)**: for $R \sim \mathrm{Unif}[0, 1]$
   and $S$ with density $f_S(s) = (1 - P'(s))\mathbf{1}_{(0,1)}(s)$ independent of
   $U_d \sim \mathrm{Unif}(\mathbb{S}^{d-1})$,
   $R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d$ while $\neg(R U_d \lesssim_{\mathrm{cx}} S U_d)$.

## Main declarations

* `Papers.«arxiv-2610.07404».stopLoss_planar_radialPolynomial_sub_uniform`: exact planar stop-loss
  identity on $[0, 1]$.
* `Papers.«arxiv-2610.07404».increasingConvexOrderRV_planar_uniform_radialPolynomial`:
  $R|V_2| \lesssim_{\mathrm{icx}} S|V_2|$ in dimension $d = 2$.
* `Papers.«arxiv-2610.07404».prob_gt_radialPolynomialRadiusMeasure_sub_uniform`: survival-function
  difference $\mathbb{P}(S > s) - \mathbb{P}(R > s) = P(s)$ on $[0, 1]$.
* `Papers.«arxiv-2610.07404».stopLoss_half_radialPolynomialRadiusMeasure_sub_uniform`: explicit
  negative stop-loss gap $-29/161280$ at $t = 1/2$.
* `Papers.«arxiv-2610.07404».radial_polynomial_counterexample`: Proposition 8 separating
  1-dimensional projected convex order from convex order in every dimension $d \ge 2$.

## Source correspondence

* Section 2.3.3, Proposition 8:
  `stopLoss_planar_radialPolynomial_sub_uniform`,
  `increasingConvexOrderRV_planar_uniform_radialPolynomial`,
  `prob_gt_radialPolynomialRadiusMeasure_sub_uniform`,
  `stopLoss_half_radialPolynomialRadiusMeasure_sub_uniform`,
  `radial_polynomial_counterexample`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### Closed-form planar stop-loss calculations and Proposition 8 -/

section RadialPolynomialCounterexample

private lemma isProbabilityMeasure_planar_laws :
    IsProbabilityMeasure radialPolynomialRadiusMeasure ∧
      IsProbabilityMeasure uniformUnitIntervalMeasure ∧
      IsProbabilityMeasure (firstCoordSphereLaw 2 (by omega)) :=
  ⟨isProbabilityMeasure_radialPolynomialRadiusMeasure,
    isProbabilityMeasure_uniformUnitIntervalMeasure,
    isProbabilityMeasure_firstCoordSphereLaw (by omega : 1 ≤ 2)⟩

private def planarStopLossKernel (t s : ℝ) : ℝ :=
  ∫ v : ℝ, max (s * |v| - t) 0 ∂(firstCoordSphereLaw 2 (by omega))

private lemma planarStopLossKernel_eq_integral_sin {t s : ℝ} (hs : 0 ≤ s) :
    planarStopLossKernel t s =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), max (s * Real.sin θ - t) 0 := by
  have h2 := firstCoordSphereLaw_abs_two_density
  have hprob : IsProbabilityMeasure ((firstCoordSphereLaw 2 (by omega)).map abs) := by
    have := isProbabilityMeasure_firstCoordSphereLaw (by omega : 1 ≤ 2)
    exact (Measure.isProbabilityMeasure_map_iff continuous_abs.aemeasurable).mpr inferInstance
  let f₂ : ℝ → ℝ := fun v ↦ if 0 < v ∧ v < 1 then 2 / (Real.pi * Real.sqrt (1 - v ^ 2)) else 0
  have hf₂_nn : ∀ v : ℝ, 0 ≤ f₂ v := fun v ↦ by
    dsimp only [f₂]; split_ifs with hv
    · have : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      positivity
    · exact le_rfl
  have hf₂_meas : Measurable f₂ :=
    Measurable.ite measurableSet_Ioo
      (measurable_const.div (measurable_const.mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))))
      measurable_const
  have hf₂_int : Integrable f₂ volume := by
    refine ⟨hf₂_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae : (fun v : ℝ ↦ ‖f₂ v‖ₑ) = fun v ↦ ENNReal.ofReal (f₂ v) := funext fun v ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf₂_nn v)]
    have h1 : (∫⁻ v : ℝ, ENNReal.ofReal (f₂ v)) = 1 := by
      have hu := hprob.measure_univ
      rw [h2, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hu
      exact hu
    rw [hae, h1]
    exact ENNReal.one_lt_top
  have hK_int : planarStopLossKernel t s = ∫ v in (0 : ℝ)..1, max (s * v - t) 0 * f₂ v := by
    have hmap := integral_map (μ := firstCoordSphereLaw 2 (by omega))
      (φ := abs) (f := fun v : ℝ ↦ max (s * v - t) 0) continuous_abs.aemeasurable
      (((continuous_const.mul continuous_id).sub continuous_const).max continuous_const
        |>.aestronglyMeasurable)
    rw [planarStopLossKernel, ← hmap, h2,
      show (fun v ↦ ENNReal.ofReal (if 0 < v ∧ v < 1 then 2 / (Real.pi * Real.sqrt (1 - v ^ 2))
        else 0)) = fun v ↦ ((f₂ v).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul hf₂_meas.real_toNNReal]
    simp_rw [NNReal.smul_def, Real.coe_toNNReal _ (hf₂_nn _)]
    have hsplit : (∫ v : ℝ, f₂ v • max (s * v - t) 0) =
        ∫ v in Set.Ioc (0 : ℝ) 1, max (s * v - t) 0 * f₂ v := by
      have hae : (fun v : ℝ ↦ f₂ v • max (s * v - t) 0) =
          (Set.Ioc (0 : ℝ) 1).indicator (fun v ↦ max (s * v - t) 0 * f₂ v) := by
        ext v
        by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hv, smul_eq_mul, mul_comm]
        · rw [Set.indicator_of_notMem hv]
          have hnot : ¬ (0 < v ∧ v < 1) := fun h ↦ hv ⟨h.1, h.2.le⟩
          simp [f₂, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
      rw [hae, integral_indicator measurableSet_Ioc]
    rw [hsplit, intervalIntegral.integral_of_le zero_le_one]
  rw [hK_int]
  let b_n : ℕ → ℝ := fun n ↦ Real.pi / 2 - (Real.pi / 4) / ((n : ℝ) + 1)
  have hb_pos (n : ℕ) : 0 < b_n n := by
    dsimp only [b_n]
    have : (Real.pi / 4) / ((n : ℝ) + 1) ≤ Real.pi / 4 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Real.pi_div_two_pos]
  have hb_lt (n : ℕ) : b_n n < Real.pi / 2 := by
    dsimp only [b_n]; have : 0 < (Real.pi / 4) / ((n : ℝ) + 1) := by positivity
    linarith
  have hsin_lt_one (n : ℕ) : Real.sin (b_n n) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hb_pos n, Real.pi_pos]) le_rfl (hb_lt n)
  have hb_tendsto : Tendsto b_n atTop (𝓝 (Real.pi / 2)) := by
    have ht : Tendsto (fun n : ℕ ↦ (Real.pi / 4) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa [b_n] using tendsto_const_nhds.sub ht
  have hsub_n (n : ℕ) :
      (∫ v in (0 : ℝ)..(Real.sin (b_n n)), max (s * v - t) 0 * f₂ v) =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..(b_n n), max (s * Real.sin θ - t) 0 := by
    let δ : ℝ := 1 - Real.sin (b_n n) ^ 2
    have hδ_pos : 0 < δ := by
      have h1 := hsin_lt_one n
      have h0 : -1 < Real.sin (b_n n) := by
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (hb_pos n).le
          (by linarith [hb_lt n, Real.pi_pos])]
      dsimp only [δ]; nlinarith
    let g : ℝ → ℝ := fun v ↦
      max (s * v - t) 0 * (2 / (Real.pi * Real.sqrt (max (1 - v ^ 2) δ)))
    have hg_cont : Continuous g :=
      ((continuous_const.mul continuous_id).sub continuous_const |>.max continuous_const).mul
        (continuous_const.div (continuous_const.mul
          (Real.continuous_sqrt.comp ((continuous_const.sub (continuous_id.pow 2)).max
            continuous_const))) fun v ↦ mul_ne_zero Real.pi_ne_zero
          (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos (le_max_right _ _))).ne')
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := Real.sin) (f' := Real.cos) (a := 0) (b := b_n n)
      (fun θ _ ↦ Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn hg_cont
    rw [Real.sin_zero] at hcomp
    have hlhs_eq : (∫ v in (0 : ℝ)..(Real.sin (b_n n)), max (s * v - t) 0 * f₂ v) =
        ∫ v in (0 : ℝ)..(Real.sin (b_n n)), g v := by
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (hb_pos n).le
        (by linarith [hb_lt n, Real.pi_pos])
      rw [intervalIntegral.integral_of_le hsin_nn, intervalIntegral.integral_of_le hsin_nn]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      have hmax_eq : max (1 - v ^ 2) δ = 1 - v ^ 2 :=
        max_eq_left (by dsimp only [δ]; nlinarith [hv.1, hv.2])
      dsimp only [f₂, g]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hv.1, lt_of_le_of_lt hv.2 (hsin_lt_one n)⟩),
        hmax_eq]
    rw [hlhs_eq, ← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (hb_pos n).le] at hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], lt_of_le_of_lt hθ.2 (hb_lt n)⟩
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hθ.1, Real.pi_pos]) (hb_lt n).le hθ.2
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (by linarith [hθ.2, hb_lt n, Real.pi_pos])
    have hmax_eq : max (1 - Real.sin θ ^ 2) δ = 1 - Real.sin θ ^ 2 :=
      max_eq_left (by dsimp only [δ]; nlinarith)
    have hsqrt : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [← Real.cos_sq', Real.sqrt_sq hcos_pos.le]
    dsimp only [g, Function.comp_apply]; rw [hmax_eq, hsqrt]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcos0 : Real.cos θ ≠ 0 := hcos_pos.ne'
    field_simp [hpi0, hcos0]
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ (2 / Real.pi) * ∫ θ in (0 : ℝ)..(b_n n), max (s * Real.sin θ - t) 0)
        atTop (𝓝 ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), max (s * Real.sin θ - t) 0)) := by
    have hcont_int : Continuous (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, max (s * Real.sin θ - t) 0) :=
      intervalIntegral.continuous_primitive (fun a b ↦
        (((continuous_const.mul Real.continuous_sin).sub continuous_const).max
          continuous_const).intervalIntegrable a b) 0
    exact tendsto_const_nhds.mul (hcont_int.continuousAt.tendsto.comp hb_tendsto)
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦ ∫ v in (0 : ℝ)..(Real.sin (b_n n)), max (s * v - t) 0 * f₂ v)
        atTop (𝓝 (∫ v in (0 : ℝ)..1, max (s * v - t) 0 * f₂ v)) := by
    have h_ae_bound : ∀ n : ℕ, ∀ᵐ v ∂volume,
        ‖(Set.Ioc (0 : ℝ) (Real.sin (b_n n))).indicator (fun v ↦ max (s * v - t) 0 * f₂ v) v‖ ≤
          (s + |t|) * f₂ v := fun n ↦ ae_of_all _ fun v ↦ by
      rw [norm_indicator_eq_indicator_norm]
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) (Real.sin (b_n n))
      · rw [Set.indicator_of_mem hv,
          Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hf₂_nn v))]
        have hmax_le : max (s * v - t) 0 ≤ s + |t| := by
          have := mul_le_of_le_one_right hs (hv.2.trans (Real.sin_le_one _))
          exact max_le (by linarith [neg_abs_le t]) (by positivity)
        exact mul_le_mul_of_nonneg_right hmax_le (hf₂_nn v)
      · rw [Set.indicator_of_notMem hv]; exact mul_nonneg (by positivity) (hf₂_nn v)
    have h_ae_lim : ∀ᵐ v ∂volume,
        Tendsto (fun n : ℕ ↦
          (Set.Ioc (0 : ℝ) (Real.sin (b_n n))).indicator (fun v ↦ max (s * v - t) 0 * f₂ v) v)
          atTop (𝓝 ((Set.Ioc (0 : ℝ) 1).indicator (fun v ↦ max (s * v - t) 0 * f₂ v) v)) := by
      have hsin_tend : Tendsto (fun n : ℕ ↦ Real.sin (b_n n)) atTop (𝓝 1) := by
        have h := Real.continuous_sin.continuousAt.tendsto.comp hb_tendsto
        rwa [Real.sin_pi_div_two] at h
      refine ae_of_all _ fun v ↦ ?_
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
      · by_cases hv1 : v = 1
        · have hnot (n : ℕ) : v ∉ Set.Ioc (0 : ℝ) (Real.sin (b_n n)) := by
            simp only [hv1, Set.mem_Ioc, not_and, not_le]; exact fun _ ↦ hsin_lt_one n
          have hf₂1 : f₂ v = 0 := by simp [f₂, hv1]
          simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_mem hv, hf₂1, mul_zero]
          exact tendsto_const_nhds
        · have hev : ∀ᶠ n : ℕ in atTop, v ∈ Set.Ioc (0 : ℝ) (Real.sin (b_n n)) :=
            (hsin_tend.eventually (Ioi_mem_nhds (lt_of_le_of_ne hv.2 hv1))).mono
              fun _ hn ↦ ⟨hv.1, hn.le⟩
          rw [Set.indicator_of_mem hv]
          exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
      · have hnot (n : ℕ) : v ∉ Set.Ioc (0 : ℝ) (Real.sin (b_n n)) := fun h ↦
          hv ⟨h.1, h.2.trans (Real.sin_le_one _)⟩
        simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hv]
        exact tendsto_const_nhds
    have hdom := tendsto_integral_of_dominated_convergence (fun v ↦ (s + |t|) * f₂ v)
      (fun n ↦ (((((continuous_const.mul continuous_id).sub continuous_const).max
        continuous_const).measurable.mul hf₂_meas).indicator
        measurableSet_Ioc).aestronglyMeasurable)
      (hf₂_int.const_mul (s + |t|)) h_ae_bound h_ae_lim
    have heq_n (n : ℕ) :
        (∫ v in (0 : ℝ)..(Real.sin (b_n n)), max (s * v - t) 0 * f₂ v) =
          ∫ v : ℝ, (Set.Ioc (0 : ℝ) (Real.sin (b_n n))).indicator
            (fun v ↦ max (s * v - t) 0 * f₂ v) v := by
      rw [intervalIntegral.integral_of_le
        (Real.sin_nonneg_of_nonneg_of_le_pi (hb_pos n).le
          (by linarith [hb_lt n, Real.pi_pos])),
        integral_indicator measurableSet_Ioc]
    have heq_lim :
        (∫ v in (0 : ℝ)..1, max (s * v - t) 0 * f₂ v) =
          ∫ v : ℝ, (Set.Ioc (0 : ℝ) 1).indicator (fun v ↦ max (s * v - t) 0 * f₂ v) v := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioc]
    simp_rw [heq_n, heq_lim]
    exact hdom
  rw [show (fun n : ℕ ↦ ∫ v in (0 : ℝ)..(Real.sin (b_n n)), max (s * v - t) 0 * f₂ v) =
    fun n : ℕ ↦ (2 / Real.pi) * ∫ θ in (0 : ℝ)..(b_n n), max (s * Real.sin θ - t) 0 from
    funext hsub_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma planarStopLossKernel_of_le {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    planarStopLossKernel t s = 0 := by
  rw [planarStopLossKernel_eq_integral_sin hs,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_, mul_zero]
  have h1 := mul_le_of_le_one_right hs (Real.sin_le_one θ)
  exact max_eq_right (by linarith)

private def planarStopLossClosedForm (t s : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.sqrt (s ^ 2 - t ^ 2) - t * Real.arccos (t / s))

private lemma planarStopLossKernel_of_lt {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    planarStopLossKernel t s = planarStopLossClosedForm t s := by
  have hs_pos : 0 < s := ht.trans hts
  rw [planarStopLossKernel_eq_integral_sin hs_pos.le]
  let θ₀ : ℝ := Real.arcsin (t / s)
  have hts_pos : 0 < t / s := div_pos ht hs_pos
  have hts_lt_one : t / s < 1 := (div_lt_one hs_pos).mpr hts
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr hts_pos
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hts_lt_one
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ max (s * Real.sin θ - t) 0) volume a b :=
    fun a b ↦ (((continuous_const.mul Real.continuous_sin).sub continuous_const).max
      continuous_const).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 θ₀) (hint θ₀ (Real.pi / 2))]
  have hpart1 : ∫ θ in (0 : ℝ)..θ₀, max (s * Real.sin θ - t) 0 = 0 := by
    rw [intervalIntegral.integral_of_le hθ₀_pos.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hθ₀_lt.le hθ.2
    rw [Real.sin_arcsin (by linarith) hts_lt_one.le] at hsin_le
    exact max_eq_right (by linarith [(le_div_iff₀' hs_pos).mp hsin_le])
  have hpart2 : ∫ θ in θ₀..(Real.pi / 2), max (s * Real.sin θ - t) 0 =
      ∫ θ in θ₀..(Real.pi / 2), (s * Real.sin θ - t) := by
    rw [intervalIntegral.integral_of_le hθ₀_lt.le, intervalIntegral.integral_of_le hθ₀_lt.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₀_pos])
      (by linarith [hθ.2]) hθ.1.le
    rw [Real.sin_arcsin (by linarith) hts_lt_one.le] at hsin_ge
    exact max_eq_left (by linarith [(div_le_iff₀' hs_pos).mp hsin_ge])
  rw [hpart1, zero_add, hpart2]
  have hderiv : ∀ θ ∈ Set.uIcc θ₀ (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ -s * Real.cos x - t * x) (s * Real.sin θ - t) θ := fun θ _ ↦ by
    have hc : HasDerivAt (fun x : ℝ ↦ -s * Real.cos x) (s * Real.sin θ) θ := by
      convert (Real.hasDerivAt_cos θ).const_mul (-s) using 1; ring
    exact hc.sub (by simpa using (hasDerivAt_id θ).const_mul t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul Real.continuous_sin).sub continuous_const |>.intervalIntegrable _ _),
    Real.cos_pi_div_two]
  have hcos_θ₀ : s * Real.cos θ₀ = Real.sqrt (s ^ 2 - t ^ 2) := by
    dsimp only [θ₀]; rw [Real.cos_arcsin]
    have h1 : 1 - (t / s) ^ 2 = (s ^ 2 - t ^ 2) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hs_pos.le, mul_div_cancel₀ _ hs_pos.ne']
  have harccos : Real.pi / 2 - θ₀ = Real.arccos (t / s) := by
    dsimp only [θ₀]; rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  dsimp only [planarStopLossClosedForm]; congr 1
  calc (-s * 0 - t * (Real.pi / 2)) - (-s * Real.cos θ₀ - t * θ₀)
      = s * Real.cos θ₀ - t * (Real.pi / 2 - θ₀) := by ring
    _ = Real.sqrt (s ^ 2 - t ^ 2) - t * Real.arccos (t / s) := by rw [hcos_θ₀, harccos]

private lemma hasDerivAt_planarStopLossClosedForm {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    HasDerivAt (planarStopLossClosedForm t) ((2 / Real.pi) * Real.sqrt (1 - t ^ 2 / s ^ 2)) s := by
  have hs_pos : 0 < s := ht.trans hts
  have hdiff_pos : 0 < s ^ 2 - t ^ 2 := by nlinarith
  have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - t ^ 2) (2 * s ^ (2 - 1)) s :=
    (hasDerivAt_pow 2 s).sub_const (t ^ 2)
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - t ^ 2))
      (1 / (2 * Real.sqrt (s ^ 2 - t ^ 2)) * (2 * s ^ (2 - 1))) s :=
    (Real.hasDerivAt_sqrt hdiff_pos.ne').comp s hd_sq
  have hd_div : HasDerivAt (fun x : ℝ ↦ t / x) (-t / s ^ 2) s :=
    ((hasDerivAt_inv hs_pos.ne').const_mul t).congr_deriv (by field_simp [hs_pos.ne'])
  have hd_arccos := (Real.hasDerivAt_arccos (by have := div_pos ht hs_pos; linarith)
    ((div_lt_one hs_pos).mpr hts).ne).comp s hd_div
  have hd_all := (hd_sqrt.sub (hd_arccos.const_mul t)).const_mul (2 / Real.pi)
  refine hd_all.congr_deriv ?_
  have hsqrt_rel : Real.sqrt (1 - (t / s) ^ 2) = Real.sqrt (s ^ 2 - t ^ 2) / s := by
    have h1 : 1 - (t / s) ^ 2 = (s ^ 2 - t ^ 2) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [h1, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hs_pos.le]
  have hsqrt_rhs : Real.sqrt (1 - t ^ 2 / s ^ 2) = Real.sqrt (s ^ 2 - t ^ 2) / s := by
    have h1 : 1 - t ^ 2 / s ^ 2 = (s ^ 2 - t ^ 2) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [h1, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hs_pos.le]
  rw [hsqrt_rel, hsqrt_rhs]
  have hsqrt_ne : Real.sqrt (s ^ 2 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  norm_num
  field_simp [hsqrt_ne, hs_ne]
  rw [Real.sq_sqrt hdiff_pos.le]
  ring

private lemma integral_poly_sqrt_sq_sub_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ s in t..1, s * (1 - s ^ 2) * perturbationPolyQ s * Real.sqrt (s ^ 2 - t ^ 2)) =
      (16 / 315) * (1 - t ^ 2) ^ ((5 : ℝ) / 2) * (t ^ 2 - 1 / 4) ^ 2 := by
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := t ^ 2 - 1 / 2
  let c0 : ℝ := a * (b ^ 2 - 1 / 28)
  let c1 : ℝ := 2 * a * b - b ^ 2 + 1 / 28
  let c2 : ℝ := a - 2 * b
  let F : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 - t ^ 2) *
    ((1 / 3) * c0 * (s ^ 2 - t ^ 2) + (1 / 5) * c1 * (s ^ 2 - t ^ 2) ^ 2 +
      (1 / 7) * c2 * (s ^ 2 - t ^ 2) ^ 3 - (1 / 9) * (s ^ 2 - t ^ 2) ^ 4)
  have hF_cont : Continuous F :=
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).mul (by fun_prop)
  have hF_deriv : ∀ s ∈ Set.Ioo t 1,
      HasDerivAt F (s * (1 - s ^ 2) * perturbationPolyQ s * Real.sqrt (s ^ 2 - t ^ 2)) s := by
    intro s hs
    have hdiff_pos : 0 < s ^ 2 - t ^ 2 := by nlinarith [lt_of_le_of_lt ht0 hs.1, hs.1]
    have hd_diff : HasDerivAt (fun x : ℝ ↦ x ^ 2 - t ^ 2) (2 * s ^ (2 - 1)) s :=
      (hasDerivAt_pow 2 s).sub_const (t ^ 2)
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - t ^ 2))
        (1 / (2 * Real.sqrt (s ^ 2 - t ^ 2)) * (2 * s ^ (2 - 1))) s :=
      (Real.hasDerivAt_sqrt hdiff_pos.ne').comp s hd_diff
    have hp1 := hd_diff.const_mul ((1 / 3) * c0)
    have hp2 := ((hasDerivAt_pow 2 (s ^ 2 - t ^ 2)).comp s hd_diff).const_mul ((1 / 5) * c1)
    have hp3 := ((hasDerivAt_pow 3 (s ^ 2 - t ^ 2)).comp s hd_diff).const_mul ((1 / 7) * c2)
    have hp4 := ((hasDerivAt_pow 4 (s ^ 2 - t ^ 2)).comp s hd_diff).const_mul (1 / 9)
    refine (hd_sqrt.mul (((hp1.add hp2).add hp3).sub hp4)).congr_deriv ?_
    have hsqrt_ne : Real.sqrt (s ^ 2 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
    rw [perturbationPolyQ_def]
    dsimp only [c0, c1, c2, a, b]
    norm_num
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt hdiff_pos.le]
    ring
  have hQ_cont : Continuous perturbationPolyQ := by
    have heq : perturbationPolyQ = fun s : ℝ ↦ (s ^ 2 - 1 / 2) ^ 2 - 1 / 28 :=
      funext perturbationPolyQ_def
    rw [heq]; fun_prop
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ s * (1 - s ^ 2) * perturbationPolyQ s * Real.sqrt (s ^ 2 - t ^ 2))
      volume t 1 :=
    (((continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).mul hQ_cont).mul
      (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const))).intervalIntegrable
      t 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hF_cont.continuousOn hF_deriv hint]
  have hFt : F t = 0 := by simp [F]
  rw [hFt, sub_zero]
  have ha_nn : 0 ≤ a := by dsimp only [a]; nlinarith
  have hrpow : (1 - t ^ 2) ^ ((5 : ℝ) / 2) = Real.sqrt a * a ^ 2 := by
    change a ^ ((5 : ℝ) / 2) = Real.sqrt a * a ^ 2
    rw [show (5 : ℝ) / 2 = (1 / 2 : ℝ) + (2 : ℕ) by norm_num,
      Real.rpow_add_of_nonneg ha_nn (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hrpow]
  dsimp only [F]
  rw [show (1 : ℝ) ^ 2 - t ^ 2 = a by dsimp only [a]; ring]
  dsimp only [c0, c1, c2, a, b]
  ring

/-- **Proposition 8, exact planar stop-loss identity**:
for every $t \in [0, 1]$,
$$\mathbb{E}[(S|V_2| - t)_+] - \mathbb{E}[(R|V_2| - t)_+] =
  \frac{32}{315\pi}(1 - t^2)^{5/2}\left(t^2 - \frac{1}{4}\right)^2 \ge 0.$$ -/
theorem stopLoss_planar_radialPolynomial_sub_uniform {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ p : ℝ × ℝ, max (p.1 * |p.2| - t) 0
        ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
      (∫ p : ℝ × ℝ, max (p.1 * |p.2| - t) 0
        ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))) =
      32 / (315 * Real.pi) * (1 - t ^ 2) ^ ((5 : ℝ) / 2) * (t ^ 2 - 1 / 4) ^ 2 := by
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_planar_laws
  have hint_prod : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ},
      (∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1) →
      Integrable (fun p : ℝ × ℝ ↦ max (p.1 * |p.2| - u) 0)
        (μ.prod (firstCoordSphereLaw 2 (by omega))) := by
    intro μ _ u hμ_ae
    refine (integrable_const (1 + |u|)).mono'
      ((((continuous_fst.mul (continuous_abs.comp continuous_snd)).sub continuous_const).max
        continuous_const).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ_ae,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_abs_lt_one_firstCoordSphereLaw (by omega : 2 ≤ 2))] with p hs hv
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hmul : p.1 * |p.2| ≤ 1 :=
      (mul_le_mul hs.2.le hv.le (abs_nonneg p.2) zero_le_one).trans_eq (mul_one 1)
    exact max_le (by linarith [neg_abs_le u]) (by positivity)
  let lhs : ℝ → ℝ := fun u ↦
    (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
        ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
      (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
        ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega))))
  let rhs : ℝ → ℝ := fun u ↦
    32 / (315 * Real.pi) * (1 - u ^ 2) ^ ((5 : ℝ) / 2) * (u ^ 2 - 1 / 4) ^ 2
  change lhs t = rhs t
  have h_interior : ∀ u ∈ Set.Ioo (0 : ℝ) 1, lhs u = rhs u := by
    intro u hu
    have hK_cont : Continuous (planarStopLossKernel u) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      refine continuousAt_of_dominated (bound := fun _ ↦ (|s₀| + 1) + |u|)
        (Eventually.of_forall fun s ↦
          (((continuous_const.mul continuous_abs).sub continuous_const).max
            continuous_const).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs ↦ ?_)
        (integrable_const _)
        (ae_of_all _ fun v ↦
          (((continuous_id.mul continuous_const).sub continuous_const).max
            continuous_const).continuousAt)
      filter_upwards [ae_abs_lt_one_firstCoordSphereLaw (by omega : 2 ≤ 2)] with v hv
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      have hd : |s - s₀| < 1 := by simpa [Real.dist_eq] using hs
      have htri : |s| ≤ |s - s₀| + |s₀| := by
        simpa [sub_add_cancel] using abs_add_le (s - s₀) s₀
      have hs_abs : |s| ≤ |s₀| + 1 := by linarith
      have hmul : s * |v| ≤ |s₀| + 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self s) (abs_nonneg v)).trans
          ((mul_le_mul hs_abs hv.le (abs_nonneg v) (by positivity)).trans_eq (mul_one _))
      exact max_le (by linarith [neg_abs_le u]) (by positivity)
    have hfS_u :
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
            ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) =
          ∫ s in (0 : ℝ)..1, (1 - deriv perturbationPolyP s) * planarStopLossKernel u s := by
      rw [integral_prod _ (hint_prod ae_mem_Ioo_radialPolynomialRadiusMeasure)]
      exact integral_radialPolynomialRadiusMeasure_eq (planarStopLossKernel u)
    have hfR_u :
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
            ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))) =
          ∫ s in (0 : ℝ)..1, planarStopLossKernel u s := by
      rw [integral_prod _ (hint_prod ae_mem_Ioo_uniformUnitIntervalMeasure)]
      exact integral_uniformUnitIntervalMeasure_eq (planarStopLossKernel u)
    have h1_sub_P' : Continuous (fun s : ℝ ↦ 1 - deriv perturbationPolyP s) :=
      continuous_const.sub continuous_deriv_perturbationPolyP
    have hint_S :
        IntervalIntegrable (fun s : ℝ ↦ (1 - deriv perturbationPolyP s) * planarStopLossKernel u s)
          volume 0 1 :=
      (h1_sub_P'.mul hK_cont).intervalIntegrable 0 1
    have hint_R : IntervalIntegrable (fun s : ℝ ↦ planarStopLossKernel u s) volume 0 1 :=
      hK_cont.intervalIntegrable 0 1
    have hdiff_eq : lhs u =
        -(∫ s in (0 : ℝ)..1, planarStopLossKernel u s * deriv perturbationPolyP s) := by
      dsimp only [lhs]
      rw [hfS_u, hfR_u, ← intervalIntegral.integral_sub hint_S hint_R,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
    have hint_prod_int : ∀ a b : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ planarStopLossKernel u s * deriv perturbationPolyP s) volume a b :=
      fun a b ↦ (hK_cont.mul continuous_deriv_perturbationPolyP).intervalIntegrable a b
    have hsplit_u : (∫ s in (0 : ℝ)..1, planarStopLossKernel u s * deriv perturbationPolyP s) =
        ∫ s in u..1, planarStopLossKernel u s * deriv perturbationPolyP s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_prod_int 0 u) (hint_prod_int u 1)]
      have h0u : ∫ s in (0 : ℝ)..u, planarStopLossKernel u s * deriv perturbationPolyP s = 0 := by
        rw [intervalIntegral.integral_of_le hu.1.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          rw [planarStopLossKernel_of_le hs.1.le hs.2, zero_mul]
      rw [h0u, zero_add]
    have hcf_cont : ContinuousOn (planarStopLossClosedForm u) (Set.Icc u 1) :=
      continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_id.pow 2).sub continuousOn_const)).sub
        (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun s hs ↦
            (lt_of_lt_of_le hu.1 (Set.mem_Icc.mp hs).1).ne'))))
    have hcf_u : planarStopLossClosedForm u u = 0 := by
      dsimp only [planarStopLossClosedForm]
      rw [sub_self, Real.sqrt_zero, div_self hu.1.ne', Real.arccos_one]; ring
    have hcont_g1 : ContinuousOn
        (fun s : ℝ ↦ ((2 / Real.pi) * Real.sqrt (1 - u ^ 2 / s ^ 2)) * perturbationPolyP s)
        (Set.Icc u 1) :=
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
          fun s hs ↦ pow_ne_zero 2 (lt_of_lt_of_le hu.1 (Set.mem_Icc.mp hs).1).ne')))).mul
        continuous_perturbationPolyP.continuousOn
    have hcont_g2 : ContinuousOn
        (fun s : ℝ ↦ planarStopLossClosedForm u s * deriv perturbationPolyP s) (Set.Icc u 1) :=
      hcf_cont.mul continuous_deriv_perturbationPolyP.continuousOn
    have hprod_cont : ContinuousOn
        (fun s : ℝ ↦ planarStopLossClosedForm u s * perturbationPolyP s) (Set.Icc u 1) :=
      hcf_cont.mul continuous_perturbationPolyP.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2.le
      hprod_cont
      (fun s hs ↦ by
        simp only [Pi.add_apply]
        rw [deriv_perturbationPolyP]
        exact (hasDerivAt_planarStopLossClosedForm hu.1 hs.1).mul (hasDerivAt_perturbationPolyP s))
      ((hcont_g1.add hcont_g2).intervalIntegrable_of_Icc hu.2.le)
    simp only [Pi.add_apply] at hftc
    rw [perturbationPolyP_one, mul_zero, hcf_u, zero_mul, sub_zero,
      intervalIntegral.integral_add (hcont_g1.intervalIntegrable_of_Icc hu.2.le)
        (hcont_g2.intervalIntegrable_of_Icc hu.2.le)] at hftc
    have heq_cf : (∫ s in u..1, planarStopLossKernel u s * deriv perturbationPolyP s) =
        ∫ s in u..1, planarStopLossClosedForm u s * deriv perturbationPolyP s := by
      rw [intervalIntegral.integral_of_le hu.2.le, intervalIntegral.integral_of_le hu.2.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [planarStopLossKernel_of_lt hu.1 hs.1]
    have hrew_int :
        (∫ s in u..1, ((2 / Real.pi) * Real.sqrt (1 - u ^ 2 / s ^ 2)) * perturbationPolyP s) =
          (2 / Real.pi) *
            ∫ s in u..1, s * (1 - s ^ 2) * perturbationPolyQ s * Real.sqrt (s ^ 2 - u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.2.le, intervalIntegral.integral_of_le hu.2.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_pos : 0 < s := hu.1.trans hs.1
      have h1 : 1 - u ^ 2 / s ^ 2 = (s ^ 2 - u ^ 2) / s ^ 2 := by field_simp [hs_pos.ne']
      rw [h1, Real.sqrt_div (by nlinarith [hu.1, hs.1]), Real.sqrt_sq hs_pos.le,
        perturbationPolyP_def]
      field_simp [hs_pos.ne']
    rw [hdiff_eq, hsplit_u, heq_cf, show -(∫ s in u..1,
      planarStopLossClosedForm u s * deriv perturbationPolyP s) =
      ∫ s in u..1, ((2 / Real.pi) * Real.sqrt (1 - u ^ 2 / s ^ 2)) * perturbationPolyP s by
        linarith,
      hrew_int, integral_poly_sqrt_sq_sub_eq hu.1.le hu.2.le]
    dsimp only [rhs]; ring
  have hlhs_cont : Continuous lhs := by
    rw [continuous_iff_continuousAt]
    intro u₀
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 3, by positivity, fun {u} hu ↦ ?_⟩
    have hdiff_bound : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
        (∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1) →
        |(∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
            ∂(μ.prod (firstCoordSphereLaw 2 (by omega)))) -
          (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
            ∂(μ.prod (firstCoordSphereLaw 2 (by omega))))| ≤ |u - u₀| := by
      intro μ _ hμ_ae
      rw [← integral_sub (hint_prod hμ_ae) (hint_prod hμ_ae)]
      calc |∫ p : ℝ × ℝ, (max (p.1 * |p.2| - u) 0 - max (p.1 * |p.2| - u₀) 0)
              ∂(μ.prod (firstCoordSphereLaw 2 (by omega)))|
          ≤ ∫ p : ℝ × ℝ, |max (p.1 * |p.2| - u) 0 - max (p.1 * |p.2| - u₀) 0|
              ∂(μ.prod (firstCoordSphereLaw 2 (by omega))) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ × ℝ, |u - u₀|
              ∂(μ.prod (firstCoordSphereLaw 2 (by omega))) := by
            refine integral_mono_ae ((hint_prod hμ_ae).sub (hint_prod hμ_ae)).abs
              (integrable_const (|u - u₀|)) (ae_of_all _ fun p ↦ ?_)
            have h1 := abs_max_sub_max_le_abs (p.1 * |p.2| - u) (p.1 * |p.2| - u₀) 0
            simpa [sub_sub_sub_cancel_left, abs_sub_comm] using h1
        _ = |u - u₀| := by rw [integral_const, probReal_univ, one_smul]
    have hb1 := hdiff_bound ae_mem_Ioo_radialPolynomialRadiusMeasure
    have hb2 := hdiff_bound ae_mem_Ioo_uniformUnitIntervalMeasure
    rw [Real.dist_eq] at hu ⊢
    dsimp only [lhs]
    have htri := abs_sub_le
      ((∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))))
      0
      ((∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have hrew : (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        ((∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega))))) =
        ((∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega))))) -
        ((∫ p : ℝ × ℝ, max (p.1 * |p.2| - u) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))) -
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - u₀) 0
          ∂(uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega))))) := by ring
    rw [hrew]
    linarith
  have hrhs_cont : Continuous rhs :=
    (continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ ↦ Or.inr (by norm_num)))).mul (((continuous_id.pow 2).sub continuous_const).pow 2)
  have heq_closed := Set.EqOn.closure h_interior hlhs_cont hrhs_cont
  rw [closure_Ioo zero_ne_one] at heq_closed
  exact heq_closed ⟨ht0, ht1⟩

/-- In dimension $d = 2$, $R|V_2| \lesssim_{\mathrm{icx}} S|V_2|$ for $R \sim \mathrm{Unif}(0, 1)$
and $S \sim \mathrm{radialPolynomialRadiusMeasure}$. -/
theorem increasingConvexOrderRV_planar_uniform_radialPolynomial :
    IncreasingConvexOrderRV
      (uniformUnitIntervalMeasure.prod (firstCoordSphereLaw 2 (by omega)))
      (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
      (radialPolynomialRadiusMeasure.prod (firstCoordSphereLaw 2 (by omega)))
      (fun p : ℝ × ℝ ↦ p.1 * |p.2|) := by
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_planar_laws
  have hint_prod : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      (∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1) →
      Integrable (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
        (μ.prod (firstCoordSphereLaw 2 (by omega))) := by
    intro μ _ hμ_ae
    refine (integrable_const (1 : ℝ)).mono'
      ((continuous_fst.mul (continuous_abs.comp continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ_ae,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_abs_lt_one_firstCoordSphereLaw (by omega : 2 ≤ 2))] with p hs hv
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hs.1]
    exact (mul_le_mul hs.2.le hv.le (abs_nonneg p.2) zero_le_one).trans_eq (mul_one 1)
  have hnn_prod : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      (∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ᵐ p ∂(μ.prod (firstCoordSphereLaw 2 (by omega))), 0 ≤ p.1 * |p.2| := fun hμ_ae ↦
    (Measure.quasiMeasurePreserving_fst.ae hμ_ae).mono fun _ hs ↦ mul_nonneg hs.1.le (abs_nonneg _)
  rw [increasingConvexOrderRV_iff_stopLoss_nonneg
    (hint_prod ae_mem_Ioo_uniformUnitIntervalMeasure)
    (hint_prod ae_mem_Ioo_radialPolynomialRadiusMeasure)
    (hnn_prod ae_mem_Ioo_uniformUnitIntervalMeasure)
    (hnn_prod ae_mem_Ioo_radialPolynomialRadiusMeasure)]
  intro t ht
  by_cases ht1 : t ≤ 1
  · have hid := stopLoss_planar_radialPolynomial_sub_uniform ht ht1
    have hnonneg :
        0 ≤ 32 / (315 * Real.pi) * (1 - t ^ 2) ^ ((5 : ℝ) / 2) * (t ^ 2 - 1 / 4) ^ 2 := by
      have : 0 ≤ 1 - t ^ 2 := by nlinarith
      positivity
    linarith
  · push Not at ht1
    have hzero : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
        (∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1) →
        (∫ p : ℝ × ℝ, max (p.1 * |p.2| - t) 0
          ∂(μ.prod (firstCoordSphereLaw 2 (by omega)))) = 0 := by
      intro μ _ hμ_ae
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ_ae,
        Measure.quasiMeasurePreserving_snd.ae
          (ae_abs_lt_one_firstCoordSphereLaw (by omega : 2 ≤ 2))] with p hs hv
      have hmul : p.1 * |p.2| ≤ 1 :=
        (mul_le_mul hs.2.le hv.le (abs_nonneg p.2) zero_le_one).trans_eq (mul_one 1)
      exact max_eq_right (by linarith)
    rw [hzero ae_mem_Ioo_uniformUnitIntervalMeasure, hzero ae_mem_Ioo_radialPolynomialRadiusMeasure]

/-- Survival-function difference on `[0, 1]`:
$\mathbb{P}(S > s) - \mathbb{P}(R > s) = P(s)$ for all $s \in [0, 1]$. -/
theorem prob_gt_radialPolynomialRadiusMeasure_sub_uniform {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    radialPolynomialRadiusMeasure.real (Set.Ioi s) -
      uniformUnitIntervalMeasure.real (Set.Ioi s) = perturbationPolyP s := by
  have hS_real : radialPolynomialRadiusMeasure.real (Set.Ioi s) =
      ∫ u in s..1, (1 - deriv perturbationPolyP u) := by
    rw [Measure.real, radialPolynomialRadiusMeasure_def, withDensity_apply _ measurableSet_Ioi]
    have hae : (Set.Ioi s).indicator (fun u ↦ ENNReal.ofReal (radialPolynomialDensity u)) =ᵐ[volume]
        (Set.Ioc s 1).indicator (fun u ↦ ENNReal.ofReal (1 - deriv perturbationPolyP u)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
      by_cases hx1 : x = 1
      · exact hx1
      · exfalso; apply hx
        by_cases hxs : s < x
        · by_cases hxl : x < 1
          · simp [hxs, hxl, hxl.le, lt_of_le_of_lt hs0 hxs]
          · have hnot : ¬ x ≤ 1 := fun hle ↦ hx1 (le_antisymm hle (not_lt.mp hxl))
            simp [hxs, hxl, hnot]
        · simp [hxs]
    have hnn : ∀ u ∈ Set.Ioc s 1, 0 ≤ 1 - deriv perturbationPolyP u := fun u hu ↦ by
      linarith [(abs_le.mp (abs_deriv_perturbationPolyP_le ⟨le_trans hs0 hu.1.le, hu.2⟩)).2]
    rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr_ae hae,
      lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun u : ℝ ↦ 1 - deriv perturbationPolyP u)
        (continuous_const.sub continuous_deriv_perturbationPolyP).integrableOn_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnn)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnn),
      intervalIntegral.integral_of_le hs1]
  have hS_val : ∫ u in s..1, (1 - deriv perturbationPolyP u) = 1 - s + perturbationPolyP s := by
    have hderiv : ∀ u ∈ Set.uIcc s 1,
        HasDerivAt (fun x : ℝ ↦ x - perturbationPolyP x) (1 - deriv perturbationPolyP u) u := by
      intro u _
      rw [deriv_perturbationPolyP]
      exact (hasDerivAt_id u).sub (hasDerivAt_perturbationPolyP u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_deriv_perturbationPolyP).intervalIntegrable s 1),
      perturbationPolyP_one]
    ring
  have hR_real : uniformUnitIntervalMeasure.real (Set.Ioi s) = 1 - s := by
    rw [Measure.real, uniformUnitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, lt_of_le_of_lt hs0 h1, h3⟩⟩
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  rw [hS_real, hS_val, hR_real]
  ring

/-- **Proposition 8, stop-loss failure at $t = 1/2$**:
$$\mathbb{E}[(S - 1/2)_+] - \mathbb{E}[(R - 1/2)_+] = -\frac{29}{161280} < 0.$$ -/
theorem stopLoss_half_radialPolynomialRadiusMeasure_sub_uniform :
    (∫ s : ℝ, max (s - 1 / 2) 0 ∂radialPolynomialRadiusMeasure) -
      (∫ r : ℝ, max (r - 1 / 2) 0 ∂uniformUnitIntervalMeasure) = -(29 : ℝ) / 161280 := by
  have hcont_pay : Continuous (fun s : ℝ ↦ max (s - 1 / 2) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have h1_sub_P' : Continuous (fun s : ℝ ↦ 1 - deriv perturbationPolyP s) :=
    continuous_const.sub continuous_deriv_perturbationPolyP
  rw [integral_radialPolynomialRadiusMeasure_eq,
    integral_uniformUnitIntervalMeasure_eq]
  have hint_S :
      IntervalIntegrable (fun s : ℝ ↦ (1 - deriv perturbationPolyP s) * max (s - 1 / 2) 0)
        volume 0 1 :=
    (h1_sub_P'.mul hcont_pay).intervalIntegrable 0 1
  have hint_R : IntervalIntegrable (fun s : ℝ ↦ max (s - 1 / 2) 0) volume 0 1 :=
    hcont_pay.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint_S hint_R]
  have hint_full : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ (1 - deriv perturbationPolyP s) * max (s - 1 / 2) 0 - max (s - 1 / 2) 0)
      volume a b :=
    fun a b ↦ ((h1_sub_P'.mul hcont_pay).sub hcont_pay).intervalIntegrable a b
  have hsplit : (∫ s in (0 : ℝ)..1,
      ((1 - deriv perturbationPolyP s) * max (s - 1 / 2) 0 - max (s - 1 / 2) 0)) =
      ∫ s in (1 / 2 : ℝ)..1, -((s - 1 / 2) * deriv perturbationPolyP s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_full 0 (1 / 2)) (hint_full (1 / 2) 1)]
    have h0 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
        ((1 - deriv perturbationPolyP s) * max (s - 1 / 2) 0 - max (s - 1 / 2) 0) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [max_eq_right (by linarith [hs.2] : s - 1 / 2 ≤ 0)]
        ring
    have h1 : ∫ s in (1 / 2 : ℝ)..1,
        ((1 - deriv perturbationPolyP s) * max (s - 1 / 2) 0 - max (s - 1 / 2) 0) =
        ∫ s in (1 / 2 : ℝ)..1, -((s - 1 / 2) * deriv perturbationPolyP s) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [max_eq_left (by linarith [hs.1] : 0 ≤ s - 1 / 2)]
      ring
    rw [h0, zero_add, h1]
  have hibp : (∫ s in (1 / 2 : ℝ)..1, -((s - 1 / 2) * deriv perturbationPolyP s)) =
      ∫ s in (1 / 2 : ℝ)..1, perturbationPolyP s := by
    have hderiv : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) * perturbationPolyP x)
          (1 * perturbationPolyP s + (s - 1 / 2) * deriv perturbationPolyP s) s := fun s _ ↦ by
      rw [deriv_perturbationPolyP]
      exact ((hasDerivAt_id s).sub_const (1 / 2)).mul (hasDerivAt_perturbationPolyP s)
    have hint1 : IntervalIntegrable perturbationPolyP volume (1 / 2) 1 :=
      continuous_perturbationPolyP.intervalIntegrable (1 / 2) 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (s - 1 / 2) * deriv perturbationPolyP s)
        volume (1 / 2) 1 :=
      ((continuous_id.sub continuous_const).mul
        continuous_deriv_perturbationPolyP).intervalIntegrable (1 / 2) 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hint1.const_mul 1).add hint2)
    rw [intervalIntegral.integral_add (hint1.const_mul 1) hint2, perturbationPolyP_one] at hftc
    rw [intervalIntegral.integral_neg]
    simp only [one_mul, mul_zero, sub_self, zero_mul] at hftc
    linarith
  have hint_P : (∫ s in (1 / 2 : ℝ)..1, perturbationPolyP s) = -(29 : ℝ) / 161280 := by
    let A : ℝ → ℝ := fun s ↦ 1 / 14 * s ^ 3 - 17 / 70 * s ^ 5 + 2 / 7 * s ^ 7 - 1 / 9 * s ^ 9
    have hderiv : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt A (perturbationPolyP s) s := by
      intro s _
      have hd3 := (hasDerivAt_pow 3 s).const_mul (1 / 14)
      have hd5 := (hasDerivAt_pow 5 s).const_mul (17 / 70)
      have hd7 := (hasDerivAt_pow 7 s).const_mul (2 / 7)
      have hd9 := (hasDerivAt_pow 9 s).const_mul (1 / 9)
      convert ((hd3.sub hd5).add hd7).sub hd9 using 1
      rw [perturbationPolyP_eq_expanded]; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_perturbationPolyP.intervalIntegrable _ _)]
    dsimp only [A]; norm_num
  rw [hsplit, hibp, hint_P]

/-- **Proposition 8**: in every dimension $d \ge 2$, if
$R \sim \mathrm{Unif}[0, 1]$ (`uniformUnitIntervalMeasure`) and $S$ has density
$f_S(s) = (1 - P'(s))\mathbf{1}_{(0,1)}(s)$ (`radialPolynomialRadiusMeasure`), independent of
$U_d \sim \mathrm{Unif}(\mathbb{S}^{d-1})$, then
$$R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d \quad\text{and}\quad
  \neg(R U_d \lesssim_{\mathrm{cx}} S U_d).$$ -/
theorem radial_polynomial_counterexample {d : ℕ} (hd : 2 ≤ d)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {R : Ω₁ → ℝ} (hR_law : P₁.map R = uniformUnitIntervalMeasure)
    {U_d : Ω₁ → EuclideanSpace ℝ (Fin d)} (hRU_indep : ProbabilityTheory.IndepFun R U_d P₁)
    (hUd_law : P₁.map U_d = uniformSphereMeasure d)
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {S : Ω₂ → ℝ} (hS_law : P₂.map S = radialPolynomialRadiusMeasure)
    {U_d' : Ω₂ → EuclideanSpace ℝ (Fin d)} (hSU_indep : ProbabilityTheory.IndepFun S U_d' P₂)
    (hUd'_law : P₂.map U_d' = uniformSphereMeasure d) :
    ProjectedConvexOrderRV P₁ (fun ω ↦ R ω • U_d ω) P₂ (fun ω ↦ S ω • U_d' ω) ∧
      ¬ ConvexOrderRV P₁ (fun ω ↦ R ω • U_d ω) P₂ (fun ω ↦ S ω • U_d' ω) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_planar_laws
  have : IsProbabilityMeasure (firstCoordSphereLaw d hd1) :=
    isProbabilityMeasure_firstCoordSphereLaw hd1
  have hR_meas : AEMeasurable R P₁ := aemeasurable_of_map_eq_uniformUnitIntervalMeasure hR_law
  have hS_meas : AEMeasurable S P₂ := aemeasurable_of_map_eq_radialPolynomialRadiusMeasure hS_law
  have hR_ident : ProbabilityTheory.IdentDistrib R id P₁ uniformUnitIntervalMeasure :=
    ⟨hR_meas, aemeasurable_id, by simpa using hR_law⟩
  have hS_ident : ProbabilityTheory.IdentDistrib S id P₂ radialPolynomialRadiusMeasure :=
    ⟨hS_meas, aemeasurable_id, by simpa using hS_law⟩
  have hR_id_int : Integrable (id : ℝ → ℝ) uniformUnitIntervalMeasure :=
    (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id
      (ae_mem_Ioo_uniformUnitIntervalMeasure.mono fun r hr ↦ by
        rw [id_eq, Real.norm_of_nonneg hr.1.le]; exact hr.2.le)
  have hS_id_int : Integrable (id : ℝ → ℝ) radialPolynomialRadiusMeasure :=
    (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id
      (ae_mem_Ioo_radialPolynomialRadiusMeasure.mono fun s hs ↦ by
        rw [id_eq, Real.norm_of_nonneg hs.1.le]; exact hs.2.le)
  have hR_nn : ∀ᵐ ω ∂P₁, 0 ≤ R ω := by
    have hae := ae_mem_Ioo_uniformUnitIntervalMeasure
    rw [← hR_law, ae_map_iff (p := fun r : ℝ ↦ r ∈ Set.Ioo (0 : ℝ) 1) hR_meas
      measurableSet_Ioo] at hae
    exact hae.mono fun _ h ↦ h.1.le
  have hS_nn : ∀ᵐ ω ∂P₂, 0 ≤ S ω := by
    have hae := ae_mem_Ioo_radialPolynomialRadiusMeasure
    rw [← hS_law, ae_map_iff (p := fun s : ℝ ↦ s ∈ Set.Ioo (0 : ℝ) 1) hS_meas
      measurableSet_Ioo] at hae
    exact hae.mono fun _ h ↦ h.1.le
  have hindep_prod : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod ν) := fun {μ ν} _ _ ↦
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr
      (by simp [Measure.map_fst_prod, Measure.map_snd_prod])
  have hfst_ident : ∀ {μ ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ProbabilityTheory.IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ)
        (μ.prod ν₁) (μ.prod ν₂) := fun {μ ν₁ ν₂} _ _ _ ↦
    ⟨measurable_fst.aemeasurable, measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hicx_d : IncreasingConvexOrderRV
      ((P₁.map R).prod (firstCoordSphereLaw d hd1)) (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
      ((P₂.map S).prod (firstCoordSphereLaw d hd1)) (fun p : ℝ × ℝ ↦ p.1 * |p.2|) := by
    rw [hR_law, hS_law]
    rcases eq_or_lt_of_le hd with rfl | hd_gt2
    · exact increasingConvexOrderRV_planar_uniform_radialPolynomial
    · exact radial_angular_factor_reduction hd_gt2
        (hR_id_int.comp_fst _)
        (Measure.quasiMeasurePreserving_fst.ae
          (ae_mem_Ioo_uniformUnitIntervalMeasure.mono fun _ h ↦ h.1.le))
        hindep_prod (by simp [Measure.map_snd_prod])
        (hS_id_int.comp_fst _)
        (Measure.quasiMeasurePreserving_fst.ae
          (ae_mem_Ioo_radialPolynomialRadiusMeasure.mono fun _ h ↦ h.1.le))
        hindep_prod (by simp [Measure.map_snd_prod])
        hfst_ident hindep_prod (by simp [Measure.map_snd_prod])
        hfst_ident hindep_prod (by simp [Measure.map_snd_prod])
        increasingConvexOrderRV_planar_uniform_radialPolynomial
  refine ⟨projectedConvexOrderRV_smul_sphere_of_increasingConvexOrderRV_abs_firstCoord
    hd (hR_ident.integrable_iff.mpr hR_id_int) hR_nn hRU_indep hUd_law
    (hS_ident.integrable_iff.mpr hS_id_int) hS_nn hSU_indep hUd'_law hicx_d, fun hcx ↦ ?_⟩
  have hicx_id := (IdentDistrib.increasingConvexOrderRV_iff hR_ident hS_ident).mp
    (increasingConvexOrderRV_of_convexOrderRV_smul_sphere hd1 hR_nn hUd_law hS_nn hUd'_law hcx)
  have hsl := (increasingConvexOrderRV_iff_stopLoss hR_id_int hS_id_int).mp hicx_id (1 / 2)
  have hfail := stopLoss_half_radialPolynomialRadiusMeasure_sub_uniform
  simp only [id_eq] at hsl
  linarith

end RadialPolynomialCounterexample

end Papers.arxiv_2610_07404
