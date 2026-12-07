module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Gamma.Basic
import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tail, Frullani--Laplace, and Order Representations for Logarithmic Moments

This module formalizes Section 5 ("Logarithmic moments") and the logarithmic-moment finiteness
row of Section 6 (Table 2) of Roberto Vila, Eduardo Nakano, and Cecilia Castro,
*Tail representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`), under standard Lean axioms.

## Main definitions and results

* `lintegral_max_log_zero_eq`, `lintegral_max_neg_log_zero_eq_leftLim`,
  `lintegral_max_neg_log_zero_eq_cdf`, `lintegral_abs_log_eq_add`,
  `integrable_log_iff_integrableOn_leftLim`, `integrable_log_iff_integrableOn_cdf`,
  `integral_log_eq_sub_leftLim`, `integral_log_eq_sub_cdf`: Corollary 5.1 pointwise and `[0, ∞]`
  distribution-function identities, finiteness criteria (also summarized in Table 2), and signed
  integral representations of `$\mathbb{E}[\log X]$`.
* `laplaceTransform`, `laplaceTransform_eq_mgf`, `frullani_log_integrableOn`,
  `frullani_log_eq_integral`, `frullani_abs_log_eq_integral`,
  `integral_log_eq_integral_laplaceTransform`: Theorem 5.2 Frullani--Laplace representation
  `$\mathbb{E}[\log X] = \int_0^\infty \frac{\exp(-s) - \mathcal{L}_X(s)}{s}\,\mathrm{d}s$`.
* `integral_log_le_of_laplaceTransform_ge`: Corollary 5.3 monotonicity of logarithmic moments
  under the Laplace-transform order `$\mathcal{L}_X(s) \ge \mathcal{L}_Y(s)$`.
* `integral_id_gammaMeasure_one_one`, `integral_id_gammaMeasure_two_two`,
  `laplaceTransform_gammaMeasure_one_one`, `laplaceTransform_gammaMeasure_two_two`,
  `laplaceTransform_gammaMeasure_one_one_sub_two_two`,
  `integral_log_gammaMeasure_one_one`, `integral_log_gammaMeasure_two_two`,
  `integral_log_gammaMeasure_one_one_lt_two_two`: Example 5.4 comparison of
  `$\mathrm{Gamma}(1, 1)$` and `$\mathrm{Gamma}(2, 2)$`, with exact evaluations `$-\gamma$` and
  `$1 - \gamma - \log 2$` confirming the strict inequality.
* `abs_rpow_mul_log_le`, `abs_log_le_two_div_mul_rpow_add`, `abs_rpow_sub_one_div_le`,
  `abs_rpow_sub_one_div_or_log_le`, `hasDerivAt_integral_rpow_zero`: Remark 5.5 dominated
  differentiation of `$\mathbb{E}[X^r]$` at `$r = 0$`.
* `reciprocalTwoPointMeasure`, `integral_one_sub_cdf_div_reciprocalTwoPointMeasure`,
  `integral_leftLim_cdf_div_reciprocalTwoPointMeasure`, `integral_log_reciprocalTwoPointMeasure`,
  `direct_log_mean_reciprocalTwoPoint`: Example 5.6 reciprocal two-point distribution.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14019

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory Topology

/-! ### Section 5.1: Pointwise logarithmic identities and Corollary 5.1 -/

private lemma integral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Ioo a b, (1 / t : ℝ) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  simpa [one_div] using integral_inv_of_pos ha hb

private lemma integrableOn_inv_Ioo {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (1 / t : ℝ)) (Ioo a b) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioo]
  refine ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id fun t ht ↦ ?_)
  exact (lt_of_lt_of_le ha ht.1).ne'

/-- Pointwise integral representation of the positive part `$(\log x)_+ = \max(\log x, 0)$`
for `$x > 0$`. -/
theorem max_log_zero_eq_integral_Ioi {x : ℝ} (hx : 0 < x) :
    max (Real.log x) 0 =
      ∫ t in Ioi (1 : ℝ), (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [max_eq_right hlog]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : x ∉ Ioi t := not_lt.mpr (hx1.trans ht.le)
    simp [indicator_of_notMem hnot]
  · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [max_eq_left hlog]
    have hcongr : EqOn (fun t : ℝ ↦ (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t)
        ((Iio x).indicator (fun t : ℝ ↦ 1 / t)) (Ioi 1) := by
      intro t _
      by_cases htx : t < x
      · have hx_mem : x ∈ Ioi t := htx
        have ht_mem : t ∈ Iio x := htx
        simp [indicator_of_mem hx_mem, indicator_of_mem ht_mem]
      · have hx_nmem : x ∉ Ioi t := htx
        have ht_nmem : t ∉ Iio x := htx
        simp [indicator_of_notMem hx_nmem, indicator_of_notMem ht_nmem]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio]
    have hset : Ioi (1 : ℝ) ∩ Iio x = Ioo 1 x := Ioi_inter_Iio
    rw [hset, integral_inv_Ioo one_pos hx1.le, div_one]

/-- Integrability of the upper indicator kernel `$t \mapsto \mathbf{1}_{\{x > t\}} / t$` on
`$(1, \infty)$`. -/
theorem integrableOn_indicator_Ioi_div (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t) (Ioi 1) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hnot : x ∉ Ioi t := not_lt.mpr (hx1.trans ht.le)
    simp [indicator_of_notMem hnot]
  · have hcongr : EqOn ((Iio x).indicator (fun t : ℝ ↦ 1 / t))
        (fun t : ℝ ↦ (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t) (Ioi 1) := by
      intro t _
      by_cases htx : t < x
      · have hx_mem : x ∈ Ioi t := htx
        have ht_mem : t ∈ Iio x := htx
        simp [indicator_of_mem hx_mem, indicator_of_mem ht_mem]
      · have hx_nmem : x ∉ Ioi t := htx
        have ht_nmem : t ∉ Iio x := htx
        simp [indicator_of_notMem hx_nmem, indicator_of_notMem ht_nmem]
    refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioi
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact integrableOn_inv_Ioo one_pos

/-- Nonnegative Lebesgue integral form of `$(\log x)_+$` for `$x > 0$`. -/
theorem ofReal_max_log_zero_eq_lintegral_Ioi {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (max (Real.log x) 0) =
      ∫⁻ t in Ioi (1 : ℝ),
        ENNReal.ofReal ((Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t) := by
  rw [max_log_zero_eq_integral_Ioi hx,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_indicator_Ioi_div x)]
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  refine div_nonneg ?_ (zero_lt_one.trans ht).le
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Pointwise integral representation of the negative part `$(\log x)_- = \max(-\log x, 0)$`
for `$x > 0$`. -/
theorem max_neg_log_zero_eq_integral_Ioo {x : ℝ} (hx : 0 < x) :
    max (-Real.log x) 0 =
      ∫ t in Ioo (0 : ℝ) 1, (Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le hx1.le)
    rw [max_eq_left hlog]
    have hcongr : EqOn (fun t : ℝ ↦ (Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t)
        ((Ioi x).indicator (fun t : ℝ ↦ 1 / t)) (Ioo 0 1) := by
      intro t _
      by_cases hxt : x < t
      · have hx_mem : x ∈ Iio t := hxt
        have ht_mem : t ∈ Ioi x := hxt
        simp [indicator_of_mem hx_mem, indicator_of_mem ht_mem]
      · have hx_nmem : x ∉ Iio t := hxt
        have ht_nmem : t ∉ Ioi x := hxt
        simp [indicator_of_notMem hx_nmem, indicator_of_notMem ht_nmem]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioi]
    have hset : Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx.trans h.1, h.2⟩, h.1⟩⟩
    rw [hset, integral_inv_Ioo hx hx1.le, one_div, Real.log_inv]
  · have hlog : -Real.log x ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hx1)
    rw [max_eq_right hlog]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : x ∉ Iio t := not_lt.mpr (ht.2.le.trans hx1)
    simp [indicator_of_notMem hnot]

/-- Integrability of the lower indicator kernel `$t \mapsto \mathbf{1}_{\{x < t\}} / t$` on
`$(0, 1)$` for `$x > 0$`. -/
theorem integrableOn_indicator_Iio_div {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t) (Ioo 0 1) := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hcongr : EqOn ((Ioi x).indicator (fun t : ℝ ↦ 1 / t))
        (fun t : ℝ ↦ (Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t) (Ioo 0 1) := by
      intro t _
      by_cases hxt : x < t
      · have hx_mem : x ∈ Iio t := hxt
        have ht_mem : t ∈ Ioi x := hxt
        simp [indicator_of_mem hx_mem, indicator_of_mem ht_mem]
      · have hx_nmem : x ∉ Iio t := hxt
        have ht_nmem : t ∉ Ioi x := hxt
        simp [indicator_of_notMem hx_nmem, indicator_of_notMem ht_nmem]
    refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioo
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi x ∩ Ioo (0 : ℝ) 1 = Ioo x 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.trans h.1, h.2⟩⟩
    rw [hset]
    exact integrableOn_inv_Ioo hx
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hnot : x ∉ Iio t := not_lt.mpr (ht.2.le.trans hx1)
    simp [indicator_of_notMem hnot]

/-- Nonnegative Lebesgue integral form of `$(\log x)_-$` for `$x > 0$`. -/
theorem ofReal_max_neg_log_zero_eq_lintegral_Ioo {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (max (-Real.log x) 0) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t) := by
  rw [max_neg_log_zero_eq_integral_Ioo hx,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_indicator_Iio_div hx)]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  refine div_nonneg ?_ ht.1.le
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Pointwise decomposition of `$\log x$` as the difference of its upper and lower indicator
integrals for `$x > 0$`. -/
theorem log_eq_integral_Ioi_sub_integral_Ioo {x : ℝ} (hx : 0 < x) :
    Real.log x =
      (∫ t in Ioi (1 : ℝ), (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t) -
        (∫ t in Ioo (0 : ℝ) 1, (Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t) := by
  rw [← max_log_zero_eq_integral_Ioi hx, ← max_neg_log_zero_eq_integral_Ioo hx]
  rcases le_total 0 (Real.log x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma ae_leftLim_cdf_eq (ν : Measure ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), leftLim (cdf ν) t = cdf ν t := by
  filter_upwards [(monotone_cdf ν).countable_not_continuousAt.ae_notMem volume] with t ht
  exact (monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq.mp
    (not_not.mp ht).continuousWithinAt

private lemma measurable_indicator_Ioi_div :
    Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 / p.2) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
    have heq : (fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) p.1) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨x, t⟩
      by_cases h : t < x
      · have h1 : x ∈ Ioi t := h
        have h2 : (x, t) ∈ {p : ℝ × ℝ | p.2 < p.1} := h
        simp [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : x ∉ Ioi t := h
        have h2 : (x, t) ∉ {p : ℝ × ℝ | p.2 < p.1} := h
        simp [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [heq]
    exact measurable_const.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  exact ENNReal.measurable_ofReal.comp (h1.div measurable_snd)

private lemma measurable_indicator_Iio_div :
    Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Iio p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 / p.2) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦ (Iio p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
    have heq : (fun p : ℝ × ℝ ↦ (Iio p.2).indicator (fun _ ↦ (1 : ℝ)) p.1) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨x, t⟩
      by_cases h : x < t
      · have h1 : x ∈ Iio t := h
        have h2 : (x, t) ∈ {p : ℝ × ℝ | p.1 < p.2} := h
        simp [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : x ∉ Iio t := h
        have h2 : (x, t) ∉ {p : ℝ × ℝ | p.1 < p.2} := h
        simp [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [heq]
    exact measurable_const.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  exact ENNReal.measurable_ofReal.comp (h1.div measurable_snd)

/-- Positive-part logarithmic moment identity in `$[0, \infty]$` for a positive random variable. -/
theorem lintegral_max_log_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    ∫⁻ ω, ENNReal.ofReal (max (Real.log (X ω)) 0) ∂P =
      ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 - cdf (P.map X) t) / t) := by
  have hcongr : ∫⁻ ω, ENNReal.ofReal (max (Real.log (X ω)) 0) ∂P =
      ∫⁻ ω, (∫⁻ t in Ioi (1 : ℝ),
        ENNReal.ofReal ((Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X ω) / t)) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    exact ofReal_max_log_zero_eq_lintegral_Ioi hω
  rw [hcongr]
  have hae : AEMeasurable
      (fun p : Ω × ℝ ↦ ENNReal.ofReal ((Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) (X p.1) / p.2))
      (P.prod (volume.restrict (Ioi 1))) :=
    measurable_indicator_Ioi_div.comp_aemeasurable
      ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  rw [lintegral_lintegral_swap hae]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hmap : ∫⁻ ω, ENNReal.ofReal ((Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X ω) / t) ∂P =
      ∫⁻ x, ENNReal.ofReal ((Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t) ∂P.map X := by
    symm
    exact lintegral_map'
      (measurable_indicator_Ioi_div.comp (measurable_id.prodMk measurable_const)).aemeasurable hX
  rw [hmap]
  have hind : (fun x : ℝ ↦ ENNReal.ofReal ((Ioi t).indicator (fun _ ↦ (1 : ℝ)) x / t)) =
      (Ioi t).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
    ext x
    by_cases hx : x ∈ Ioi t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [hind, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
    ← Measure.measureReal_Ioi_eq_one_sub_cdf (P.map X) t, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr ht0.le),
    ofReal_measureReal]

/-- Negative-part logarithmic moment identity in `$[0, \infty]$` using the left limit of the
cumulative distribution function. -/
theorem lintegral_max_neg_log_zero_eq_leftLim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    ∫⁻ ω, ENNReal.ofReal (max (-Real.log (X ω)) 0) ∂P =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (leftLim (cdf (P.map X)) t / t) := by
  have hcongr : ∫⁻ ω, ENNReal.ofReal (max (-Real.log (X ω)) 0) ∂P =
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Iio t).indicator (fun _ ↦ (1 : ℝ)) (X ω) / t)) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    exact ofReal_max_neg_log_zero_eq_lintegral_Ioo hω
  rw [hcongr]
  have hae : AEMeasurable
      (fun p : Ω × ℝ ↦ ENNReal.ofReal ((Iio p.2).indicator (fun _ ↦ (1 : ℝ)) (X p.1) / p.2))
      (P.prod (volume.restrict (Ioo 0 1))) :=
    measurable_indicator_Iio_div.comp_aemeasurable
      ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  rw [lintegral_lintegral_swap hae]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmap : ∫⁻ ω, ENNReal.ofReal ((Iio t).indicator (fun _ ↦ (1 : ℝ)) (X ω) / t) ∂P =
      ∫⁻ x, ENNReal.ofReal ((Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t) ∂P.map X := by
    symm
    exact lintegral_map'
      (measurable_indicator_Iio_div.comp (measurable_id.prodMk measurable_const)).aemeasurable hX
  rw [hmap]
  have hind : (fun x : ℝ ↦ ENNReal.ofReal ((Iio t).indicator (fun _ ↦ (1 : ℝ)) x / t)) =
      (Iio t).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
    ext x
    by_cases hx : x ∈ Iio t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [hind, lintegral_indicator measurableSet_Iio, setLIntegral_const,
    Measure.leftLim_cdf (P.map X) t, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le),
    ofReal_measureReal]

/-- Negative-part logarithmic moment identity in `$[0, \infty]$` with `$F_X(t^-)$` replaced by
`$F_X(t)$`. -/
theorem lintegral_max_neg_log_zero_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    ∫⁻ ω, ENNReal.ofReal (max (-Real.log (X ω)) 0) ∂P =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (cdf (P.map X) t / t) := by
  rw [lintegral_max_neg_log_zero_eq_leftLim hX hpos]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_leftLim_cdf_eq (P.map X)] with t ht
  rw [ht]

/-- Extended-valued absolute logarithmic moment identity in `$[0, \infty]$` (Corollary 5.1):
`$\mathbb{E}[|\log X|] = \int_1^\infty \frac{1 - F_X(t)}{t}\,\mathrm{d}t +
  \int_0^1 \frac{F_X(t^-)}{t}\,\mathrm{d}t$`. -/
theorem lintegral_abs_log_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    ∫⁻ ω, ENNReal.ofReal |Real.log (X ω)| ∂P =
      (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 - cdf (P.map X) t) / t)) +
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (leftLim (cdf (P.map X)) t / t) := by
  have habs : ∀ ω, ENNReal.ofReal |Real.log (X ω)| =
      ENNReal.ofReal (max (Real.log (X ω)) 0) + ENNReal.ofReal (max (-Real.log (X ω)) 0) := by
    intro ω
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rcases le_total 0 (Real.log (X ω)) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  simp_rw [habs]
  have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (Real.log (X ω)) 0)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_log.comp_aemeasurable hX).max measurable_const.aemeasurable)
  rw [lintegral_add_left' hm1, lintegral_max_log_zero_eq hX hpos,
    lintegral_max_neg_log_zero_eq_leftLim hX hpos]

/-- The lower logarithmic-moment tail integral with `$F_X(t^-)$` is integrable on `$(0, 1)$` if
and only if the version with `$F_X(t)$` is integrable on `$(0, 1)$`. -/
theorem integrableOn_leftLim_cdf_div_Ioo_iff (ν : Measure ℝ) :
    IntegrableOn (fun t : ℝ ↦ leftLim (cdf ν) t / t) (Ioo 0 1) ↔
      IntegrableOn (fun t : ℝ ↦ cdf ν t / t) (Ioo 0 1) := by
  refine integrable_congr (ae_restrict_of_ae ?_)
  filter_upwards [ae_leftLim_cdf_eq ν] with t ht
  rw [ht]

/-- Replacing `$F_X(t^-)$` by `$F_X(t)$` leaves the lower logarithmic-moment integral over
`$(0, 1)$` unchanged. -/
theorem integral_leftLim_cdf_div_Ioo_eq (ν : Measure ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, leftLim (cdf ν) t / t =
      ∫ t in Ioo (0 : ℝ) 1, cdf ν t / t := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_leftLim_cdf_eq ν] with t ht
  rw [ht]

private lemma integrable_max_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → ℝ) :
    Integrable f P ↔
      Integrable (fun ω ↦ max (f ω) 0) P ∧ Integrable (fun ω ↦ max (-f ω) 0) P := by
  refine ⟨fun h ↦ ⟨h.sup (integrable_zero _ _ _), h.neg.sup (integrable_zero _ _ _)⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  have hsub : f = fun ω ↦ max (f ω) 0 - max (-f ω) 0 := by
    ext ω
    rcases le_total 0 (f ω) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  rw [hsub]
  exact h1.sub h2

/-- Necessary and sufficient finiteness criterion for the logarithmic moment in terms of the
upper tail integral and the left-limit lower tail integral (Corollary 5.1 and Table 2). -/
theorem integrable_log_iff_integrableOn_leftLim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    Integrable (fun ω ↦ Real.log (X ω)) P ↔
      IntegrableOn (fun t : ℝ ↦ (1 - cdf (P.map X) t) / t) (Ioi 1) ∧
        IntegrableOn (fun t : ℝ ↦ leftLim (cdf (P.map X)) t / t) (Ioo 0 1) := by
  have hmeas_log : AEStronglyMeasurable (fun ω ↦ Real.log (X ω)) P :=
    (Real.measurable_log.comp_aemeasurable hX).aestronglyMeasurable
  rw [integrable_max_zero_iff (fun ω ↦ Real.log (X ω))]
  have hpos_nonneg : ∀ ω, 0 ≤ max (Real.log (X ω)) 0 := fun _ ↦ le_max_right _ _
  have hneg_nonneg : ∀ ω, 0 ≤ max (-Real.log (X ω)) 0 := fun _ ↦ le_max_right _ _
  have htail_pos : ∀ᵐ t ∂volume.restrict (Ioi 1), 0 ≤ (1 - cdf (P.map X) t) / t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    exact div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (zero_lt_one.trans ht).le
  have htail_neg : ∀ᵐ t ∂volume.restrict (Ioo 0 1), 0 ≤ leftLim (cdf (P.map X)) t / t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [Measure.leftLim_cdf (P.map X) t]
    exact div_nonneg measureReal_nonneg ht.1.le
  have hmeas_pos : AEStronglyMeasurable (fun ω ↦ max (Real.log (X ω)) 0) P :=
    hmeas_log.sup aestronglyMeasurable_const
  have hmeas_neg : AEStronglyMeasurable (fun ω ↦ max (-Real.log (X ω)) 0) P :=
    hmeas_log.neg.sup aestronglyMeasurable_const
  have hmeas_tail_pos : AEStronglyMeasurable (fun t : ℝ ↦ (1 - cdf (P.map X) t) / t)
      (volume.restrict (Ioi 1)) :=
    ((measurable_const.sub (monotone_cdf _).measurable).div measurable_id).aestronglyMeasurable
  have hmeas_tail_neg : AEStronglyMeasurable (fun t : ℝ ↦ leftLim (cdf (P.map X)) t / t)
      (volume.restrict (Ioo 0 1)) :=
    (((monotone_cdf _).leftLim.measurable).div measurable_id).aestronglyMeasurable
  have hiff1 : Integrable (fun ω ↦ max (Real.log (X ω)) 0) P ↔
      IntegrableOn (fun t : ℝ ↦ (1 - cdf (P.map X) t) / t) (Ioi 1) := by
    rw [Integrable, IntegrableOn, Integrable,
      and_iff_right hmeas_pos,
      and_iff_right hmeas_tail_pos,
      hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos_nonneg),
      hasFiniteIntegral_iff_ofReal htail_pos,
      lintegral_max_log_zero_eq hX hpos]
  have hiff2 : Integrable (fun ω ↦ max (-Real.log (X ω)) 0) P ↔
      IntegrableOn (fun t : ℝ ↦ leftLim (cdf (P.map X)) t / t) (Ioo 0 1) := by
    rw [Integrable, IntegrableOn, Integrable,
      and_iff_right hmeas_neg,
      and_iff_right hmeas_tail_neg,
      hasFiniteIntegral_iff_ofReal (ae_of_all _ hneg_nonneg),
      hasFiniteIntegral_iff_ofReal htail_neg,
      lintegral_max_neg_log_zero_eq_leftLim hX hpos]
  exact and_congr hiff1 hiff2

/-- Necessary and sufficient finiteness criterion for the logarithmic moment in terms of the
upper and lower cumulative distribution function integrals (Corollary 5.1 and Table 2). -/
theorem integrable_log_iff_integrableOn_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    Integrable (fun ω ↦ Real.log (X ω)) P ↔
      IntegrableOn (fun t : ℝ ↦ (1 - cdf (P.map X) t) / t) (Ioi 1) ∧
        IntegrableOn (fun t : ℝ ↦ cdf (P.map X) t / t) (Ioo 0 1) := by
  rw [integrable_log_iff_integrableOn_leftLim hX hpos,
    integrableOn_leftLim_cdf_div_Ioo_iff]

/-- Distribution-function representation of `$\mathbb{E}[\log X]$` using the left limit
`$F_X(t^-)$` on `$(0, 1)$`. -/
theorem integral_log_eq_sub_leftLim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hlog : Integrable (fun ω ↦ Real.log (X ω)) P) :
    ∫ ω, Real.log (X ω) ∂P =
      (∫ t in Ioi (1 : ℝ), (1 - cdf (P.map X) t) / t) -
        (∫ t in Ioo (0 : ℝ) 1, leftLim (cdf (P.map X)) t / t) := by
  obtain ⟨hint_pos, hint_neg⟩ := (integrable_log_iff_integrableOn_leftLim hX hpos).mp hlog
  have h1 : Integrable (fun ω ↦ max (Real.log (X ω)) 0) P :=
    hlog.sup (integrable_zero _ _ _)
  have h2 : Integrable (fun ω ↦ max (-Real.log (X ω)) 0) P :=
    hlog.neg.sup (integrable_zero _ _ _)
  have hsub : (fun ω ↦ Real.log (X ω)) =
      fun ω ↦ max (Real.log (X ω)) 0 - max (-Real.log (X ω)) 0 := by
    ext ω
    rcases le_total 0 (Real.log (X ω)) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  rw [hsub, integral_sub h1 h2]
  have heq1 : ∫ ω, max (Real.log (X ω)) 0 ∂P =
      ∫ t in Ioi (1 : ℝ), (1 - cdf (P.map X) t) / t := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ le_max_right (Real.log (X ω)) (0 : ℝ))
      h1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (zero_lt_one.trans ht).le)
        hint_pos.aestronglyMeasurable,
      lintegral_max_log_zero_eq hX hpos]
  have heq2 : ∫ ω, max (-Real.log (X ω)) 0 ∂P =
      ∫ t in Ioo (0 : ℝ) 1, leftLim (cdf (P.map X)) t / t := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ le_max_right (-Real.log (X ω)) (0 : ℝ))
      h2.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
          rw [Measure.leftLim_cdf (P.map X) t]
          exact div_nonneg measureReal_nonneg ht.1.le)
        hint_neg.aestronglyMeasurable,
      lintegral_max_neg_log_zero_eq_leftLim hX hpos]
  rw [heq1, heq2]

/-- Distribution-function representation of `$\mathbb{E}[\log X]$` with `$F_X(t^-)$` replaced by
`$F_X(t)$` on `$(0, 1)$`. -/
theorem integral_log_eq_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hlog : Integrable (fun ω ↦ Real.log (X ω)) P) :
    ∫ ω, Real.log (X ω) ∂P =
      (∫ t in Ioi (1 : ℝ), (1 - cdf (P.map X) t) / t) -
        (∫ t in Ioo (0 : ℝ) 1, cdf (P.map X) t / t) := by
  rw [integral_log_eq_sub_leftLim hX hpos hlog, integral_leftLim_cdf_div_Ioo_eq]

/-! ### Section 5.2: Laplace transform, Frullani's identity, and Theorem 5.2 -/

/-- The Laplace transform `$\mathcal{L}_X(s) = \mathbb{E}[\exp(-s X)]$` of a real-valued random
variable `$X$` under a measure `$P$`. -/
def laplaceTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s * X ω) ∂P

theorem laplaceTransform_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    laplaceTransform P X s = ∫ ω, Real.exp (-s * X ω) ∂P := by rfl

/-- Connection between `laplaceTransform` and `ProbabilityTheory.mgf`:
`$\mathcal{L}_X(s) = M_X(-s)$`. -/
theorem laplaceTransform_eq_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    laplaceTransform P X s = mgf X P (-s) := by
  rw [laplaceTransform_def, mgf]

/-- Integrability of the Frullani kernel `$s \mapsto (\exp(-s) - \exp(-s x)) / s$` on
`$(0, \infty)$` for `$x > 0$`. -/
theorem frullani_log_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) - Real.exp (-s * x)) / s) (Ioi 0) := by
  simpa using ProbabilityTheory.frullani_integrableOn hx one_pos

/-- Frullani's integral representation of `$\log x$` for `$x > 0$`. -/
theorem frullani_log_eq_integral {x : ℝ} (hx : 0 < x) :
    Real.log x = ∫ s in Ioi (0 : ℝ), (Real.exp (-s) - Real.exp (-s * x)) / s := by
  have h := ProbabilityTheory.frullani_integral_exp hx one_pos
  simpa [div_one] using h.symm

/-- Constant-sign Frullani identity for `$|\log x|$` on `$(0, \infty)$` when `$x > 0$`. -/
theorem frullani_abs_log_eq_integral {x : ℝ} (hx : 0 < x) :
    |Real.log x| = ∫ s in Ioi (0 : ℝ), |Real.exp (-s) - Real.exp (-s * x)| / s := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1), frullani_log_eq_integral hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hle : -s * x ≤ -s := by nlinarith [(show (0 : ℝ) < s from hs), hx1]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
  · rw [abs_of_neg (Real.log_neg hx hx1), frullani_log_eq_integral hx, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hle : -s ≤ -s * x := by nlinarith [(show (0 : ℝ) < s from hs), hx1]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_div]

/-- Nonnegative Lebesgue integral form of the constant-sign Frullani identity for `$|\log x|$`. -/
theorem frullani_ofReal_abs_log_eq_lintegral {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal |Real.log x| =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (|Real.exp (-s) - Real.exp (-s * x)| / s) := by
  have hint : IntegrableOn (fun s : ℝ ↦ |Real.exp (-s) - Real.exp (-s * x)| / s) (Ioi 0) := by
    refine IntegrableOn.congr_fun (frullani_log_integrableOn hx).norm
      (fun s hs ↦ ?_) measurableSet_Ioi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs]
  rw [frullani_abs_log_eq_integral hx, ofReal_integral_eq_lintegral_ofReal hint]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
    div_nonneg (abs_nonneg _) (le_of_lt hs)

private lemma integrable_exp_neg_mul_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * X ω)) P := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp_aemeasurable (hX.const_mul (-s))).aestronglyMeasurable) 1 ?_
  filter_upwards [hpos] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

private lemma integrable_frullani_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hlog : Integrable (fun ω ↦ Real.log (X ω)) P) :
    Integrable (fun p : Ω × ℝ ↦ (Real.exp (-p.2) - Real.exp (-p.2 * X p.1)) / p.2)
      (P.prod (volume.restrict (Ioi 0))) := by
  have hmeas_kernel : Measurable fun q : ℝ × ℝ ↦
      (Real.exp (-q.2) - Real.exp (-q.2 * q.1)) / q.2 :=
    ((Real.measurable_exp.comp measurable_snd.neg).sub
      (Real.measurable_exp.comp (measurable_snd.neg.mul measurable_fst))).div measurable_snd
  have hae : AEMeasurable
      (fun p : Ω × ℝ ↦ (Real.exp (-p.2) - Real.exp (-p.2 * X p.1)) / p.2)
      (P.prod (volume.restrict (Ioi 0))) :=
    hmeas_kernel.comp_aemeasurable
      ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  refine ⟨hae.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hae.eNorm]
  have hcongr : ∫⁻ ω, (∫⁻ s in Ioi (0 : ℝ),
      ‖(Real.exp (-s) - Real.exp (-s * X ω)) / s‖ₑ) ∂P =
      ∫⁻ ω, ‖Real.log (X ω)‖ₑ ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, frullani_ofReal_abs_log_eq_lintegral hω]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hs]
  rw [hcongr]
  exact hlog.2

/-- Integrability of the Frullani--Laplace integrand
`$s \mapsto (\exp(-s) - \mathcal{L}_X(s)) / s$` on `$(0, \infty)$` under Theorem 5.2's
hypotheses. -/
theorem integrableOn_exp_neg_sub_laplaceTransform_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hlog : Integrable (fun ω ↦ Real.log (X ω)) P) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) - laplaceTransform P X s) / s) (Ioi 0) := by
  have hprod := (integrable_frullani_prod hX hpos hlog).integral_prod_right
  refine IntegrableOn.congr_fun hprod (fun s hs ↦ ?_) measurableSet_Ioi
  dsimp only
  have hs0 : 0 < s := hs
  rw [integral_div, integral_sub (integrable_const _)
    (integrable_exp_neg_mul_of_ae_pos hX hpos hs0.le),
    integral_const, probReal_univ, one_smul, laplaceTransform_def]

/-- **Theorem 5.2 (Frullani--Laplace representation)**: For an almost surely positive random
variable `$X$` with `$\mathbb{E}[|\log X|] < \infty$`,
`$\mathbb{E}[\log X] = \int_0^\infty \frac{\exp(-s) - \mathcal{L}_X(s)}{s}\,\mathrm{d}s$`. -/
theorem integral_log_eq_integral_laplaceTransform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hlog : Integrable (fun ω ↦ Real.log (X ω)) P) :
    ∫ ω, Real.log (X ω) ∂P =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-s) - laplaceTransform P X s) / s := by
  have hprod := integrable_frullani_prod hX hpos hlog
  have hleft : ∫ ω, Real.log (X ω) ∂P =
      ∫ ω, (∫ s in Ioi (0 : ℝ), (Real.exp (-s) - Real.exp (-s * X ω)) / s) ∂P := by
    refine integral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    exact frullani_log_eq_integral hω
  rw [hleft, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  dsimp only
  have hs0 : 0 < s := hs
  rw [integral_div, integral_sub (integrable_const _)
    (integrable_exp_neg_mul_of_ae_pos hX hpos hs0.le),
    integral_const, probReal_univ, one_smul, laplaceTransform_def]

/-! ### Section 5.3: Corollary 5.3 (Laplace-transform order) -/

/-- **Corollary 5.3 (Laplace-transform order)**: If `$X$` and `$Y$` are almost surely positive
random variables with integrable logarithms and `$\mathcal{L}_X(s) \ge \mathcal{L}_Y(s)$` for all
`$s > 0$`, then `$\mathbb{E}[\log X] \le \mathbb{E}[\log Y]$`. -/
theorem integral_log_le_of_laplaceTransform_ge
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (hXpos : ∀ᵐ ω ∂P₁, 0 < X ω) (hYpos : ∀ᵐ ω ∂P₂, 0 < Y ω)
    (hXlog : Integrable (fun ω ↦ Real.log (X ω)) P₁)
    (hYlog : Integrable (fun ω ↦ Real.log (Y ω)) P₂)
    (horder : ∀ s > 0, laplaceTransform P₂ Y s ≤ laplaceTransform P₁ X s) :
    ∫ ω, Real.log (X ω) ∂P₁ ≤ ∫ ω, Real.log (Y ω) ∂P₂ := by
  rw [integral_log_eq_integral_laplaceTransform hX hXpos hXlog,
    integral_log_eq_integral_laplaceTransform hY hYpos hYlog]
  refine setIntegral_mono_on
    (integrableOn_exp_neg_sub_laplaceTransform_div hX hXpos hXlog)
    (integrableOn_exp_neg_sub_laplaceTransform_div hY hYpos hYlog)
    measurableSet_Ioi fun s hs ↦ ?_
  exact div_le_div_of_nonneg_right (sub_le_sub_left (horder s hs) _) (le_of_lt hs)

/-! ### Section 5.4: Example 5.4 (Gamma distributions) -/

/-- Both `$\mathrm{Gamma}(1, 1)$` and `$\mathrm{Gamma}(2, 2)$` have mean `$1$`. -/
theorem integral_id_gammaMeasure_one_one :
    ∫ x, x ∂gammaMeasure 1 1 = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos, div_one]

/-- The `$\mathrm{Gamma}(2, 2)$` distribution has mean `$1$`. -/
theorem integral_id_gammaMeasure_two_two :
    ∫ x, x ∂gammaMeasure 2 2 = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure two_pos two_pos, div_self two_ne_zero]

/-- Laplace transform of `$\mathrm{Gamma}(1, 1)$`:
`$\mathcal{L}_X(s) = \frac{1}{1 + s}$` for `$s \ge 0$`. -/
theorem laplaceTransform_gammaMeasure_one_one {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (gammaMeasure 1 1) id s = 1 / (1 + s) := by
  have hlt : -s < (1 : ℝ) := by linarith
  have h := TauCeti.Probability.mgf_id_gammaMeasure one_pos one_pos hlt
  rw [mgf] at h
  have hpos : 0 < 1 + s := by linarith
  calc
    laplaceTransform (gammaMeasure 1 1) id s =
        ∫ x, Real.exp (-s * id x) ∂gammaMeasure 1 1 := laplaceTransform_def _ _ _
    _ = (1 - -s / 1) ^ (-(1 : ℝ)) := h
    _ = (1 + s) ^ (-(1 : ℝ)) := by ring_nf
    _ = 1 / (1 + s) := by rw [Real.rpow_neg hpos.le, Real.rpow_one, one_div]

/-- Laplace transform of `$\mathrm{Gamma}(2, 2)$`:
`$\mathcal{L}_Y(s) = \left(\frac{2}{2 + s}\right)^2$` for `$s \ge 0$`. -/
theorem laplaceTransform_gammaMeasure_two_two {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (gammaMeasure 2 2) id s = (2 / (2 + s)) ^ 2 := by
  have hlt : -s < (2 : ℝ) := by linarith
  have h := TauCeti.Probability.mgf_id_gammaMeasure two_pos two_pos hlt
  rw [mgf] at h
  have hpos : 0 < (2 + s) / 2 := by linarith
  have hne : 2 + s ≠ 0 := by linarith
  calc
    laplaceTransform (gammaMeasure 2 2) id s =
        ∫ x, Real.exp (-s * id x) ∂gammaMeasure 2 2 := laplaceTransform_def _ _ _
    _ = (1 - -s / 2) ^ (-(2 : ℝ)) := h
    _ = ((2 + s) / 2) ^ (-(2 : ℝ)) := by
      congr 1
      ring
    _ = (((2 + s) / 2) ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hpos.le]
      norm_cast
    _ = (2 / (2 + s)) ^ 2 := by
      field_simp

/-- Exact algebraic difference of the Laplace transforms of `$\mathrm{Gamma}(1, 1)$` and
`$\mathrm{Gamma}(2, 2)$` for `$s \ge 0$`. -/
theorem laplaceTransform_gammaMeasure_one_one_sub_two_two {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (gammaMeasure 1 1) id s - laplaceTransform (gammaMeasure 2 2) id s =
      s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
  rw [laplaceTransform_gammaMeasure_one_one hs, laplaceTransform_gammaMeasure_two_two hs]
  have h1 : 1 + s ≠ 0 := by linarith
  have h2 : 2 + s ≠ 0 := by linarith
  field_simp
  ring

/-- The Laplace transform of `$\mathrm{Gamma}(1, 1)$` dominates that of `$\mathrm{Gamma}(2, 2)$`
for all `$s \ge 0$`. -/
theorem laplaceTransform_gammaMeasure_two_two_le_one_one {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (gammaMeasure 2 2) id s ≤ laplaceTransform (gammaMeasure 1 1) id s := by
  rw [← sub_nonneg, laplaceTransform_gammaMeasure_one_one_sub_two_two hs]
  positivity

/-- The logarithm is integrable under `$\mathrm{Gamma}(a, r)$` for all `$a > 0$` and `$r > 0$`. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) := by
  have hint1 : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (gammaMeasure a r) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr 1).mpr (by linarith)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ (-(a / 2))) (gammaMeasure a r) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr (-(a / 2))).mpr (by linarith)
  have hint : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ) + (2 / a) * x ^ (-(a / 2)))
      (gammaMeasure a r) :=
    hint1.add (hint2.const_mul (2 / a))
  refine Integrable.mono' hint Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  rw [Real.norm_eq_abs]
  have hpos1 : 0 ≤ x ^ (1 : ℝ) := Real.rpow_nonneg hx.le 1
  have hpos2 : 0 ≤ (2 / a) * x ^ (-(a / 2)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _)
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have hlog : Real.log x ≤ x ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith [Real.log_le_sub_one_of_pos hx]
    linarith
  · rw [abs_of_neg (Real.log_neg hx hx1)]
    have hpow_pos : 0 < x ^ (-(a / 2)) := Real.rpow_pos_of_pos hx _
    have hlog_pow := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hx] at hlog_pow
    have hbound : -Real.log x ≤ (2 / a) * x ^ (-(a / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : -(a / 2) * Real.log x ≤ x ^ (-(a / 2)))
        (by positivity : 0 ≤ 2 / a)
      have hsimp : (2 / a) * (-(a / 2) * Real.log x) = -Real.log x := by
        field_simp [ha.ne']
      linarith
    exact le_add_of_nonneg_of_le hpos1 hbound

/-- By Corollary 5.3, the logarithmic moment of `$\mathrm{Gamma}(1, 1)$` is at most that of
`$\mathrm{Gamma}(2, 2)$`. -/
theorem integral_log_gammaMeasure_one_one_le_two_two :
    ∫ x, Real.log x ∂gammaMeasure 1 1 ≤ ∫ x, Real.log x ∂gammaMeasure 2 2 := by
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : IsProbabilityMeasure (gammaMeasure 2 2) :=
    isProbabilityMeasure_gammaMeasure two_pos two_pos
  exact integral_log_le_of_laplaceTransform_ge
    measurable_id.aemeasurable measurable_id.aemeasurable
    (TauCeti.Probability.ae_pos_gammaMeasure 1 1)
    (TauCeti.Probability.ae_pos_gammaMeasure 2 2)
    (integrable_log_gammaMeasure one_pos one_pos)
    (integrable_log_gammaMeasure two_pos two_pos)
    (fun _ hs ↦ laplaceTransform_gammaMeasure_two_two_le_one_one hs.le)

/-- Exact evaluation of the logarithmic moment difference between `$\mathrm{Gamma}(2, 2)$` and
`$\mathrm{Gamma}(1, 1)$`:
`$\mathbb{E}[\log Y] - \mathbb{E}[\log X] = 1 - \log 2$`. -/
theorem integral_log_gammaMeasure_two_two_sub_one_one :
    ∫ x, Real.log x ∂gammaMeasure 2 2 - ∫ x, Real.log x ∂gammaMeasure 1 1 =
      1 - Real.log 2 := by
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : IsProbabilityMeasure (gammaMeasure 2 2) :=
    isProbabilityMeasure_gammaMeasure two_pos two_pos
  have h1 := integral_log_eq_integral_laplaceTransform (P := gammaMeasure 1 1) (X := id)
    measurable_id.aemeasurable (TauCeti.Probability.ae_pos_gammaMeasure 1 1)
    (integrable_log_gammaMeasure one_pos one_pos)
  have h2 := integral_log_eq_integral_laplaceTransform (P := gammaMeasure 2 2) (X := id)
    measurable_id.aemeasurable (TauCeti.Probability.ae_pos_gammaMeasure 2 2)
    (integrable_log_gammaMeasure two_pos two_pos)
  have hint1 := integrableOn_exp_neg_sub_laplaceTransform_div (P := gammaMeasure 1 1) (X := id)
    measurable_id.aemeasurable (TauCeti.Probability.ae_pos_gammaMeasure 1 1)
    (integrable_log_gammaMeasure one_pos one_pos)
  have hint2 := integrableOn_exp_neg_sub_laplaceTransform_div (P := gammaMeasure 2 2) (X := id)
    measurable_id.aemeasurable (TauCeti.Probability.ae_pos_gammaMeasure 2 2)
    (integrable_log_gammaMeasure two_pos two_pos)
  simp only [id_eq] at h1 h2
  rw [h2, h1, ← integral_sub hint2 hint1]
  have hcongr : EqOn
      (fun s : ℝ ↦ (Real.exp (-s) - laplaceTransform (gammaMeasure 2 2) id s) / s -
        (Real.exp (-s) - laplaceTransform (gammaMeasure 1 1) id s) / s)
      (fun s : ℝ ↦ s / ((1 + s) * (2 + s) ^ 2)) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hdiff := laplaceTransform_gammaMeasure_one_one_sub_two_two hs0.le
    calc
      (Real.exp (-s) - laplaceTransform (gammaMeasure 2 2) id s) / s -
          (Real.exp (-s) - laplaceTransform (gammaMeasure 1 1) id s) / s =
          (laplaceTransform (gammaMeasure 1 1) id s -
            laplaceTransform (gammaMeasure 2 2) id s) / s := by ring
      _ = (s ^ 2 / ((1 + s) * (2 + s) ^ 2)) / s := by rw [hdiff]
      _ = s / ((1 + s) * (2 + s) ^ 2) := by
        field_simp [hs0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  let G : ℝ → ℝ := fun s ↦ Real.log (2 + s) - Real.log (1 + s) - 2 * (2 + s)⁻¹
  have hG_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt G (s / ((1 + s) * (2 + s) ^ 2)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hs2 : 2 + s ≠ 0 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (2 + t)) (1 / (2 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 2).log hs2
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log hs1
    have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * (2 + t)⁻¹) (-(2 / (2 + s) ^ 2)) s := by
      simpa [neg_div, mul_neg, div_eq_mul_inv] using
        (((hasDerivAt_id s).const_add 2).inv hs2).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp
    ring
  have hG_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s / ((1 + s) * (2 + s) ^ 2) := by
    intro s hs
    have hs0 : 0 < s := hs
    positivity
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlog_eq : ∀ᶠ s : ℝ in atTop,
        Real.log (2 + s) - Real.log (1 + s) = Real.log (1 + 1 / (1 + s)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have h1 : 0 < 1 + s := by linarith
      have h2 : 0 < 2 + s := by linarith
      rw [← Real.log_div h2.ne' h1.ne']
      congr 1
      field_simp
      ring
    have hinv : Tendsto (fun s : ℝ ↦ 1 / (1 + s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hlog_lim : Tendsto (fun s : ℝ ↦ Real.log (2 + s) - Real.log (1 + s)) atTop (𝓝 0) := by
      rw [tendsto_congr' hlog_eq, ← Real.log_one]
      refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
      simpa using tendsto_const_nhds.add hinv
    have hdiv_lim : Tendsto (fun s : ℝ ↦ 2 * (2 + s)⁻¹) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    simpa [G] using hlog_lim.sub hdiv_lim
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG_nonneg hG_lim]
  simp only [G, add_zero, Real.log_one, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

/-- **Example 5.4 (`ex:gamma-order`, exact evaluation for `$\mathrm{Gamma}(1, 1)$`)**:
`$\mathbb{E}[\log X] = -\gamma$`, where `$\gamma$` is Euler's constant. -/
theorem integral_log_gammaMeasure_one_one :
    ∫ x, Real.log x ∂gammaMeasure 1 1 = -Real.eulerMascheroniConstant := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi one_pos one_pos,
    Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul, mul_one,
    smul_eq_mul, mul_comm]

/-- **Example 5.4 (`ex:gamma-order`, exact evaluation for `$\mathrm{Gamma}(2, 2)$`)**:
`$\mathbb{E}[\log Y] = 1 - \gamma - \log 2$`. -/
theorem integral_log_gammaMeasure_two_two :
    ∫ x, Real.log x ∂gammaMeasure 2 2 = 1 - Real.eulerMascheroniConstant - Real.log 2 := by
  linarith [integral_log_gammaMeasure_two_two_sub_one_one, integral_log_gammaMeasure_one_one]

/-- **Example 5.4 (`ex:gamma-order`, strict inequality)**:
`$\mathbb{E}[\log X] < \mathbb{E}[\log Y]$` since `$1 - \log 2 > 0$`. -/
theorem integral_log_gammaMeasure_one_one_lt_two_two :
    ∫ x, Real.log x ∂gammaMeasure 1 1 < ∫ x, Real.log x ∂gammaMeasure 2 2 := by
  linarith [integral_log_gammaMeasure_two_two_sub_one_one, Real.log_two_lt_d9]

/-! ### Section 5.5: Remark 5.5 (Differentiation at order zero) -/

/-- Pointwise derivative bound for `$r \mapsto x^r$` on `$[-\varepsilon/2, \varepsilon/2]$`
when `$x > 0$` and `$\varepsilon > 0$`:
`$|x^r \log x| \le \frac{2}{\varepsilon}(x^\varepsilon + x^{-\varepsilon})$`. -/
theorem abs_rpow_mul_log_le {x ε r : ℝ} (hx : 0 < x) (hε : 0 < ε) (hr : |r| ≤ ε / 2) :
    |x ^ r * Real.log x| ≤ (2 / ε) * (x ^ ε + x ^ (-ε)) := by
  rw [abs_le] at hr
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx r)]
  have hpos_eps : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le ε
  have hpos_neps : 0 ≤ x ^ (-ε) := Real.rpow_nonneg hx.le (-ε)
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have hrpow : x ^ r ≤ x ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hr.2
    have hlog_pow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (ε / 2))
    rw [Real.log_rpow hx] at hlog_pow
    have hlog : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : (ε / 2) * Real.log x ≤ x ^ (ε / 2))
        (by positivity : 0 ≤ 2 / ε)
      have hsimp : (2 / ε) * ((ε / 2) * Real.log x) = Real.log x := by
        field_simp [hε.ne']
      linarith
    have hprod : x ^ r * Real.log x ≤ (2 / ε) * x ^ ε := by
      calc
        x ^ r * Real.log x ≤ x ^ (ε / 2) * ((2 / ε) * x ^ (ε / 2)) :=
          mul_le_mul hrpow hlog (Real.log_nonneg hx1) (Real.rpow_nonneg hx.le _)
        _ = (2 / ε) * (x ^ (ε / 2) * x ^ (ε / 2)) := by ring
        _ = (2 / ε) * x ^ ε := by
          rw [← Real.rpow_add hx, add_halves]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 / ε) hpos_neps]
  · rw [abs_of_neg (Real.log_neg hx hx1)]
    have hrpow : x ^ r ≤ x ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1.le hr.1
    have hlog_pow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(ε / 2)))
    rw [Real.log_rpow hx] at hlog_pow
    have hlog : -Real.log x ≤ (2 / ε) * x ^ (-(ε / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : -(ε / 2) * Real.log x ≤ x ^ (-(ε / 2)))
        (by positivity : 0 ≤ 2 / ε)
      have hsimp : (2 / ε) * (-(ε / 2) * Real.log x) = -Real.log x := by
        field_simp [hε.ne']
      linarith
    have hprod : x ^ r * (-Real.log x) ≤ (2 / ε) * x ^ (-ε) := by
      calc
        x ^ r * (-Real.log x) ≤ x ^ (-(ε / 2)) * ((2 / ε) * x ^ (-(ε / 2))) :=
          mul_le_mul hrpow hlog (neg_nonneg.mpr (Real.log_nonpos hx.le hx1.le))
            (Real.rpow_nonneg hx.le _)
        _ = (2 / ε) * (x ^ (-(ε / 2)) * x ^ (-(ε / 2))) := by ring
        _ = (2 / ε) * x ^ (-ε) := by
          rw [← Real.rpow_add hx]
          congr 2
          ring
    linarith [mul_nonneg (by positivity : 0 ≤ 2 / ε) hpos_eps]

/-- Specialization of `abs_rpow_mul_log_le` at `$r = 0$` (Remark 5.5): for `$x > 0$` and
`$\varepsilon > 0$`, `$|\log x| \le \frac{2}{\varepsilon}(x^\varepsilon + x^{-\varepsilon})$`. -/
theorem abs_log_le_two_div_mul_rpow_add {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    |Real.log x| ≤ (2 / ε) * (x ^ ε + x ^ (-ε)) := by
  have h := abs_rpow_mul_log_le (r := 0) hx hε (by rw [abs_zero]; positivity)
  simpa using h

/-- **Remark 5.5 (Mean-value difference quotient bound for `$r \neq 0$`)**: For `$x > 0$`,
`$\varepsilon > 0$`, `$|r| \le \varepsilon / 2$`, and `$r \neq 0$`,
`$\left|\frac{x^r - 1}{r}\right| \le \frac{2}{\varepsilon}(x^\varepsilon + x^{-\varepsilon})$`. -/
theorem abs_rpow_sub_one_div_le {x ε r : ℝ} (hx : 0 < x) (hε : 0 < ε) (hr : |r| ≤ ε / 2)
    (hr0 : r ≠ 0) :
    |(x ^ r - 1) / r| ≤ (2 / ε) * (x ^ ε + x ^ (-ε)) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ x ^ t) (f' := fun t : ℝ ↦ x ^ t * Real.log x)
    (s := Icc (-(ε / 2)) (ε / 2)) (C := (2 / ε) * (x ^ ε + x ^ (-ε)))
    (x := 0) (y := r)
    (fun t _ ↦ (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact abs_rpow_mul_log_le hx hε (abs_le.mpr ht))
    (convex_Icc _ _)
    ⟨by linarith, by linarith⟩
    (abs_le.mp hr)
  rw [Real.rpow_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hr0)).mpr hmvt

/-- **Remark 5.5 (Difference quotient bound with `$\log x$` at `$r = 0$`)**: For `$x > 0$`,
`$\varepsilon > 0$`, and `$|r| \le \varepsilon / 2$`, the quotient `$(x^r - 1) / r$` interpreted as
`$\log x$` at `$r = 0$` is bounded in magnitude by
`$\frac{2}{\varepsilon}(x^\varepsilon + x^{-\varepsilon})$`. -/
theorem abs_rpow_sub_one_div_or_log_le {x ε r : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hr : |r| ≤ ε / 2) :
    |(if r = 0 then Real.log x else (x ^ r - 1) / r)| ≤
      (2 / ε) * (x ^ ε + x ^ (-ε)) := by
  split_ifs with hr0
  · exact abs_log_le_two_div_mul_rpow_add hx hε
  · exact abs_rpow_sub_one_div_le hx hε hr hr0

/-- **Remark 5.5 (Differentiation at order zero)**: If `$X > 0$` almost surely and
`$\mathbb{E}[X^\varepsilon + X^{-\varepsilon}] < \infty$` for some `$\varepsilon > 0$`, then
`$\log X$` is integrable and `$\left.\frac{\mathrm{d}}{\mathrm{d}r}\mathbb{E}[X^r]\right|_{r=0}
= \mathbb{E}[\log X]$`. -/
theorem hasDerivAt_integral_rpow_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    {ε : ℝ} (hε : 0 < ε) (hbound : Integrable (fun ω ↦ X ω ^ ε + X ω ^ (-ε)) P) :
    Integrable (fun ω ↦ Real.log (X ω)) P ∧
      HasDerivAt (fun r : ℝ ↦ ∫ ω, X ω ^ r ∂P) (∫ ω, Real.log (X ω) ∂P) 0 := by
  have hs : Icc (-(ε / 2)) (ε / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ r : ℝ in 𝓝 0, AEStronglyMeasurable (fun ω ↦ X ω ^ r) P :=
    Eventually.of_forall fun r ↦ (hX.pow_const r).aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ X ω ^ (0 : ℝ)) P := by
    simp only [Real.rpow_zero]
    exact integrable_const 1
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ (0 : ℝ) * Real.log (X ω)) P := by
    simp only [Real.rpow_zero, one_mul]
    exact (Real.measurable_log.comp_aemeasurable hX).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ r ∈ Icc (-(ε / 2)) (ε / 2),
      ‖X ω ^ r * Real.log (X ω)‖ ≤ (2 / ε) * (X ω ^ ε + X ω ^ (-ε)) := by
    filter_upwards [hpos] with ω hω r hr
    rw [Real.norm_eq_abs]
    exact abs_rpow_mul_log_le hω hε (abs_le.mpr hr)
  have h_diff : ∀ᵐ ω ∂P, ∀ r ∈ Icc (-(ε / 2)) (ε / 2),
      HasDerivAt (fun t : ℝ ↦ X ω ^ t) (X ω ^ r * Real.log (X ω)) r := by
    filter_upwards [hpos] with ω hω r _
    exact (Real.hasStrictDerivAt_const_rpow hω r).hasDerivAt
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (hbound.const_mul (2 / ε)) h_diff
  simpa only [Real.rpow_zero, one_mul] using hres

/-! ### Section 5.6: Example 5.6 (A reciprocal two-point distribution) -/

/-- The reciprocal two-point probability measure
`$\frac{1}{2}\delta_{1/2} + \frac{1}{2}\delta_2$` on `$\mathbb{R}$`. -/
def reciprocalTwoPointMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2 : ℝ) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)

theorem reciprocalTwoPointMeasure_def :
    reciprocalTwoPointMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ) := by rfl

private lemma reciprocalTwoPointMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    reciprocalTwoPointMeasure s =
      ENNReal.ofReal (1 / 2) * s.indicator 1 (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2) * s.indicator 1 (2 : ℝ) := by
  rw [reciprocalTwoPointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

instance instIsProbabilityMeasureReciprocalTwoPointMeasure :
    IsProbabilityMeasure reciprocalTwoPointMeasure := by
  constructor
  rw [reciprocalTwoPointMeasure_apply MeasurableSet.univ]
  simp_rw [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma cdf_reciprocalTwoPointMeasure_of_mem {t : ℝ} (h1 : (1 : ℝ) < t) :
    (1 - cdf reciprocalTwoPointMeasure t) / t =
      (Iio (2 : ℝ)).indicator (fun u : ℝ ↦ (1 / 2) * (1 / u)) t := by
  have h12 : (1 / 2 : ℝ) ∈ Iic t := mem_Iic.mpr (by linarith)
  rw [cdf_eq_real, measureReal_def, reciprocalTwoPointMeasure_apply measurableSet_Iic,
    indicator_of_mem h12, Pi.one_apply, mul_one]
  by_cases ht2 : t < 2
  · have h2 : (2 : ℝ) ∉ Iic t := not_le.mpr ht2
    have hmem : t ∈ Iio (2 : ℝ) := ht2
    rw [indicator_of_notMem h2, indicator_of_mem hmem, mul_zero, add_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  · have h2 : (2 : ℝ) ∈ Iic t := mem_Iic.mpr (not_lt.mp ht2)
    have hnmem : t ∉ Iio (2 : ℝ) := ht2
    rw [indicator_of_mem h2, indicator_of_notMem hnmem, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma leftLim_cdf_reciprocalTwoPointMeasure_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftLim (cdf reciprocalTwoPointMeasure) t / t =
      (Ioi (1 / 2 : ℝ)).indicator (fun u : ℝ ↦ (1 / 2) * (1 / u)) t := by
  have h2 : (2 : ℝ) ∉ Iio t := not_lt.mpr (by linarith [ht.2])
  rw [Measure.leftLim_cdf, measureReal_def, reciprocalTwoPointMeasure_apply measurableSet_Iio,
    indicator_of_notMem h2, mul_zero, add_zero]
  by_cases ht12 : (1 / 2 : ℝ) < t
  · have h12 : (1 / 2 : ℝ) ∈ Iio t := ht12
    have hmem : t ∈ Ioi (1 / 2 : ℝ) := ht12
    rw [indicator_of_mem h12, indicator_of_mem hmem, Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  · have h12 : (1 / 2 : ℝ) ∉ Iio t := ht12
    have hnmem : t ∉ Ioi (1 / 2 : ℝ) := ht12
    rw [indicator_of_notMem h12, indicator_of_notMem hnmem, mul_zero,
      ENNReal.toReal_zero, zero_div]

/-- Explicit intermediate integral
`$\frac{1}{2}\int_1^2 \frac{1}{t}\,\mathrm{d}t = \frac{1}{2}\log 2$` in Example 5.6. -/
theorem half_integral_inv_Ioo_one_two :
    (1 / 2 : ℝ) * ∫ t in Ioo (1 : ℝ) 2, (1 / t : ℝ) = (1 / 2) * Real.log 2 := by
  rw [integral_inv_Ioo one_pos (by norm_num), div_one]

/-- Explicit intermediate integral
`$\frac{1}{2}\int_{1/2}^1 \frac{1}{t}\,\mathrm{d}t = \frac{1}{2}\log 2$` in Example 5.6. -/
theorem half_integral_inv_Ioo_half_one :
    (1 / 2 : ℝ) * ∫ t in Ioo (1 / 2 : ℝ) 1, (1 / t : ℝ) = (1 / 2) * Real.log 2 := by
  rw [integral_inv_Ioo (by norm_num) (by norm_num)]
  norm_num

/-- Upper tail logarithmic integral for the reciprocal two-point law (Example 5.6):
`$\int_1^\infty \frac{1 - F_X(t)}{t}\,\mathrm{d}t = \frac{1}{2}\log 2$`. -/
theorem integral_one_sub_cdf_div_reciprocalTwoPointMeasure :
    ∫ t in Ioi (1 : ℝ), (1 - cdf reciprocalTwoPointMeasure t) / t = (1 / 2) * Real.log 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ cdf_reciprocalTwoPointMeasure_of_mem ht),
    setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, integral_const_mul, half_integral_inv_Ioo_one_two]

/-- Lower tail logarithmic integral for the reciprocal two-point law (Example 5.6):
`$\int_0^1 \frac{F_X(t^-)}{t}\,\mathrm{d}t = \frac{1}{2}\log 2$`. -/
theorem integral_leftLim_cdf_div_reciprocalTwoPointMeasure :
    ∫ t in Ioo (0 : ℝ) 1, leftLim (cdf reciprocalTwoPointMeasure) t / t =
      (1 / 2) * Real.log 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioo
    (fun _ ht ↦ leftLim_cdf_reciprocalTwoPointMeasure_of_mem ht),
    setIntegral_indicator measurableSet_Ioi]
  have hset : Ioo (0 : ℝ) 1 ∩ Ioi (1 / 2) = Ioo (1 / 2) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  rw [hset, integral_const_mul, half_integral_inv_Ioo_half_one]

/-- The logarithmic moment of the reciprocal two-point distribution vanishes (Example 5.6). -/
theorem integral_log_reciprocalTwoPointMeasure :
    ∫ x, Real.log x ∂reciprocalTwoPointMeasure = 0 := by
  have hpos : ∀ᵐ x ∂reciprocalTwoPointMeasure, 0 < x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
    rw [hset, reciprocalTwoPointMeasure_apply measurableSet_Iic]
    have h12 : (1 / 2 : ℝ) ∉ Iic (0 : ℝ) := by simp
    have h2 : (2 : ℝ) ∉ Iic (0 : ℝ) := by simp
    rw [indicator_of_notMem h12, indicator_of_notMem h2, mul_zero, add_zero]
  have hint_pos : IntegrableOn
      (fun t : ℝ ↦ (1 - cdf reciprocalTwoPointMeasure t) / t) (Ioi 1) := by
    refine IntegrableOn.congr_fun ?_
      (fun _ ht ↦ (cdf_reciprocalTwoPointMeasure_of_mem ht).symm) measurableSet_Ioi
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio,
      IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact (integrableOn_inv_Ioo one_pos).const_mul _
  have hint_neg : IntegrableOn
      (fun t : ℝ ↦ leftLim (cdf reciprocalTwoPointMeasure) t / t) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun ?_
      (fun _ ht ↦ (leftLim_cdf_reciprocalTwoPointMeasure_of_mem ht).symm) measurableSet_Ioo
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi (1 / 2 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (1 / 2) 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩⟩
    rw [hset]
    exact (integrableOn_inv_Ioo (by norm_num)).const_mul _
  have hlog : Integrable (fun x : ℝ ↦ Real.log (id x)) reciprocalTwoPointMeasure := by
    rw [integrable_log_iff_integrableOn_leftLim measurable_id.aemeasurable hpos, Measure.map_id]
    exact ⟨hint_pos, hint_neg⟩
  have heq := integral_log_eq_sub_leftLim (P := reciprocalTwoPointMeasure) (X := id)
    measurable_id.aemeasurable hpos hlog
  simp only [Measure.map_id, id_eq] at heq
  rw [heq, integral_one_sub_cdf_div_reciprocalTwoPointMeasure,
    integral_leftLim_cdf_div_reciprocalTwoPointMeasure, sub_self]

/-- Direct two-point average calculation `$\{\log(1/2) + \log 2\} / 2 = 0$` in Example 5.6,
agreeing with `integral_log_reciprocalTwoPointMeasure`. -/
theorem direct_log_mean_reciprocalTwoPoint :
    (Real.log (1 / 2 : ℝ) + Real.log 2) / 2 =
      ∫ x, Real.log x ∂reciprocalTwoPointMeasure := by
  rw [integral_log_reciprocalTwoPointMeasure, one_div, Real.log_inv]
  ring

end Papers.arxiv_2606_14019

end
