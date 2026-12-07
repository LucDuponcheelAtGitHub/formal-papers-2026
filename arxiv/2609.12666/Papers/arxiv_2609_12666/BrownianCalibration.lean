module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Vrins, Damiano Brigo, "Exact
   calibration of structural models via time-change", arXiv:2609.12666 (v2),
   https://arxiv.org/abs/2609.12666. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Papers.arxiv_2609_12666.Clock
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Topology.Separation.InvFunOn

/-!
# Exact Calibration via Time-Changed Brownian Motion and Diffusion Volatility

This module formalizes Section 3 and Appendix A.1 of Frédéric Vrins and Damiano Brigo, *Exact
calibration of structural models via time-change* (`arXiv:2609.12666v2`), in Lean with standard
axioms:

1. **Brownian running-infimum survival function**: `bmSurvival k t = 2 Φ(-k / √t) - 1` for
   `t > 0` (`1` at `t ≤ 0`), its identification `fptSurvival_brownian_eq` with the first-passage
   survival probability of standard Brownian motion below `k < 0` via the reflection principle,
   its regularity `isRegularSurvival_bmSurvival`, and its explicit first-passage density
   `bmFirstPassageDensity k t = (-k / t^(3/2)) φ(-k / √t)`.
2. **Closed-form Brownian implied clock**: `bmImpliedClock G k t = (k / Φ⁻¹((1 + G t) / 2)) ^ 2`
   for `t > 0` (`0` at `t ≤ 0`), equality with `impliedClock G (bmSurvival k)`, clock regularity
   `isClock_bmImpliedClock`, and exact calibration `fptSurvival_clockTimeChange_bmImpliedClock`.
3. **Deterministic time-change representation and natural-timescale volatility**: via Paul Lévy's
   martingale characterization applied to deterministic time changes of Brownian Itô integrals
   (`isBrownianReal_itoIntegral_timeChange`), the diffusion martingale
   `S_t = ∫_0^t σ(s) dB_s` with `bmCalibratedVol` satisfies `G^{τ^S}(t) = G(t)` for all `t ≥ 0`
   (`fptSurvival_bmCalibratedDiffusion_eq`).
4. **Local square-integrability and short-end volatility explosion**: local square-integrability
   `integral_bmCalibratedVol_sq_eq_bmImpliedClock` (`∫_0^T σ²(t) dt = Θ_k^{G,W}(T) < ∞` for all
   `T > 0`) for every regular survival curve `G`, and short-end blow-up
   `tendsto_bmCalibratedVol_sq_nhdsGT_zero` when the hazard rate has a strictly positive right
   limit at `0`.

## Main declarations

* `stdNormCdf`, `stdNormPdf`, `stdNormQuantile`
* `bmSurvival`, `fptSurvival_brownian_eq`, `bmFirstPassageDensity`, `isRegularSurvival_bmSurvival`
* `bmImpliedClock`, `bmImpliedClock_eq_impliedClock`, `isClock_bmImpliedClock`,
  `fptSurvival_clockTimeChange_bmImpliedClock`
* `isBrownianReal_itoIntegral_timeChange`, `fptSurvival_itoIntegral_eq`
* `bmCalibratedVol`, `integral_bmCalibratedVol_sq_eq_bmImpliedClock`,
  `integrableOn_bmCalibratedVol_sq`, `fptSurvival_bmCalibratedDiffusion_eq`
* `tendsto_bmCalibratedVol_sq_nhdsGT_zero`
* `exists_bmCalibration_wiener_witness`

## Source correspondence

* Frédéric Vrins and Damiano Brigo, *Exact calibration of structural models via time-change*,
  `arXiv:2609.12666v2`, Section 3 & Appendix A.1:
  * Brownian reflection survival curve (Eq. (9)): `bmSurvival`, `fptSurvival_brownian_eq`,
    `isRegularSurvival_bmSurvival`.
  * Closed-form Brownian implied clock (Theorem 1, Eq. (10)): `bmImpliedClock`,
    `bmImpliedClock_eq_impliedClock`, `isClock_bmImpliedClock`,
    `fptSurvival_clockTimeChange_bmImpliedClock`.
  * Natural-timescale diffusion calibration (Corollary 1, Eq. (11)):
    `isBrownianReal_itoIntegral_timeChange`, `bmCalibratedVol`,
    `fptSurvival_bmCalibratedDiffusion_eq`.
  * Short-end clock-rate explosion (Remark 1): `tendsto_bmCalibratedVol_sq_nhdsGT_zero`.
  * Local square-integrability of `σ` (Appendix Theorem 2):
    `integral_bmCalibratedVol_sq_eq_bmImpliedClock`, `integrableOn_bmCalibratedVol_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_12666

/-! ### 1. Standard Normal CDF, PDF, and Quantile API -/

section StandardNormal

/-- Standard normal cumulative distribution function `Φ(x)`. -/
def stdNormCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Standard normal probability density function `φ(x) = (√(2π))⁻¹ exp(-x² / 2)`. -/
def stdNormPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard normal quantile function `Φ⁻¹(u)` on `(0, 1)`. -/
def stdNormQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional unfolding of `stdNormCdf`. -/
theorem stdNormCdf_def (x : ℝ) : stdNormCdf x = cdf (gaussianReal 0 1) x := rfl

/-- Definitional unfolding of `stdNormPdf`. -/
theorem stdNormPdf_def (x : ℝ) : stdNormPdf x = gaussianPDFReal 0 1 x := rfl

/-- Definitional unfolding of `stdNormQuantile`. -/
theorem stdNormQuantile_def (u : ℝ) : stdNormQuantile u = (gaussianReal 0 1).quantile u := rfl

/-- Closed-form expression `stdNormCdf x = (1 + erf (x / √2)) / 2`. -/
theorem stdNormCdf_eq_erf (x : ℝ) : stdNormCdf x = (1 + Real.erf (x / √2)) / 2 :=
  cdf_gaussianReal_zero_one x

/-- Closed-form expression `stdNormPdf x = (√(2π))⁻¹ * exp (-(x ^ 2 / 2))`. -/
theorem stdNormPdf_eq (x : ℝ) :
    stdNormPdf x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  gaussianPDFReal_zero_one x

/-- Closed-form expression `stdNormQuantile u = √2 * erfInv (2 * u - 1)` for `u ∈ (0, 1)`. -/
theorem stdNormQuantile_eq_erfInv {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdNormQuantile u = √2 * Real.erfInv (2 * u - 1) :=
  quantile_gaussianReal_zero_one hu

/-- `stdNormCdf` is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormCdf : StrictMono stdNormCdf :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Derivative `HasDerivAt stdNormCdf (stdNormPdf x) x`. -/
theorem hasDerivAt_stdNormCdf (x : ℝ) : HasDerivAt stdNormCdf (stdNormPdf x) x :=
  hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- `stdNormCdf` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stdNormCdf : Continuous stdNormCdf :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormCdf x).continuousAt

/-- `stdNormPdf` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stdNormPdf : Continuous stdNormPdf := by
  simp_rw [funext stdNormPdf_eq]
  fun_prop

/-- `stdNormCdf 0 = 1 / 2`. -/
@[simp]
theorem stdNormCdf_zero : stdNormCdf 0 = 1 / 2 :=
  cdf_gaussianReal_self 0 one_ne_zero

/-- Symmetry `stdNormCdf (-x) = 1 - stdNormCdf x`. -/
theorem stdNormCdf_neg (x : ℝ) : stdNormCdf (-x) = 1 - stdNormCdf x :=
  cdf_gaussianReal_zero_one_neg x

/-- `0 < stdNormCdf x` for all `x : ℝ`. -/
theorem stdNormCdf_pos (x : ℝ) : 0 < stdNormCdf x :=
  cdf_gaussianReal_pos 0 one_ne_zero x

/-- `stdNormCdf x < 1` for all `x : ℝ`. -/
theorem stdNormCdf_lt_one (x : ℝ) : stdNormCdf x < 1 :=
  cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- `0 < stdNormPdf x` for all `x : ℝ`. -/
theorem stdNormPdf_pos (x : ℝ) : 0 < stdNormPdf x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `stdNormCdf x → 1` as `x → +∞`. -/
theorem tendsto_stdNormCdf_atTop : Tendsto stdNormCdf atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

/-- `stdNormCdf x → 0` as `x → -∞`. -/
theorem tendsto_stdNormCdf_atBot : Tendsto stdNormCdf atBot (𝓝 0) :=
  tendsto_cdf_atBot (gaussianReal 0 1)

/-- Right-inverse identity `stdNormCdf (stdNormQuantile u) = u` for `u ∈ (0, 1)`. -/
theorem stdNormCdf_stdNormQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdNormCdf (stdNormQuantile u) = u := by
  have hy : 2 * u - 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [stdNormQuantile_eq_erfInv hu, stdNormCdf_eq_erf,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos), Real.erf_erfInv hy]
  ring

/-- Left-inverse identity `stdNormQuantile (stdNormCdf x) = x` for all `x : ℝ`. -/
theorem stdNormQuantile_stdNormCdf (x : ℝ) : stdNormQuantile (stdNormCdf x) = x := by
  have hu : stdNormCdf x ∈ Set.Ioo 0 1 := ⟨stdNormCdf_pos x, stdNormCdf_lt_one x⟩
  rw [stdNormQuantile_eq_erfInv hu, stdNormCdf_eq_erf]
  have harg : 2 * ((1 + Real.erf (x / √2)) / 2) - 1 = Real.erf (x / √2) := by ring
  rw [harg, Real.erfInv_erf, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]

/-- Positivity `0 < stdNormQuantile u` for `u ∈ (1 / 2, 1)`. -/
theorem stdNormQuantile_pos_of_half_lt {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    0 < stdNormQuantile u := by
  have hu : u ∈ Set.Ioo 0 1 := ⟨by linarith, hu2⟩
  refine strictMono_stdNormCdf.lt_iff_lt.mp ?_
  rw [stdNormCdf_zero, stdNormCdf_stdNormQuantile hu]
  exact hu1

/-- Derivative of `stdNormQuantile` at `u ∈ (0, 1)`. -/
theorem hasDerivAt_stdNormQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt stdNormQuantile (1 / stdNormPdf (stdNormQuantile u)) u := by
  have hcdf : HasDerivAt stdNormCdf (stdNormPdf (stdNormQuantile u)) (stdNormQuantile u) :=
    hasDerivAt_stdNormCdf (stdNormQuantile u)
  have hne : stdNormPdf (stdNormQuantile u) ≠ 0 := (stdNormPdf_pos _).ne'
  have hcont : ContinuousAt stdNormQuantile u := by
    have hfun : Set.EqOn stdNormQuantile (fun v ↦ √2 * Real.erfInv (2 * v - 1)) (Set.Ioo 0 1) :=
      fun _ hv ↦ stdNormQuantile_eq_erfInv hv
    have hc_erf : ContinuousAt (fun v : ℝ ↦ √2 * Real.erfInv (2 * v - 1)) u := by
      have h2u : 2 * u - 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hlin : ContinuousAt (fun v : ℝ ↦ 2 * v - 1) u :=
        ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
      exact ContinuousAt.mul continuousAt_const
        ((Real.continuousOn_erfInv.continuousAt (isOpen_Ioo.mem_nhds h2u)).comp_of_eq hlin rfl)
    exact hc_erf.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hv ↦ hfun hv)
  have hleft : ∀ᶠ v in 𝓝 u, stdNormCdf (stdNormQuantile v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact stdNormCdf_stdNormQuantile hv
  exact (hcdf.of_local_left_inverse hcont hne hleft).congr_deriv (one_div _).symm

/-- Continuity of `stdNormQuantile` on `(0, 1)`. -/
theorem continuousOn_stdNormQuantile : ContinuousOn stdNormQuantile (Set.Ioo 0 1) :=
  fun _ hu ↦ (hasDerivAt_stdNormQuantile hu).continuousAt.continuousWithinAt

/-- Divergence `stdNormQuantile u → +∞` as `u → 1⁻`. -/
theorem tendsto_stdNormQuantile_nhdsLT_one :
    Tendsto stdNormQuantile (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  have hmem : Set.Ioo (stdNormCdf M) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (stdNormCdf_lt_one M)
  filter_upwards [hmem] with u hu
  have hu_mem : u ∈ Set.Ioo 0 1 := ⟨(stdNormCdf_pos M).trans hu.1, hu.2⟩
  refine (strictMono_stdNormCdf.le_iff_le).mp ?_
  rw [stdNormCdf_stdNormQuantile hu_mem]
  exact hu.1.le

/-- Rapid exponential decay `u ^ (-(3 / 2 : ℝ)) * stdNormPdf (-k / √u) → 0` as `u → 0⁺` for
`k ≠ 0`. -/
theorem tendsto_rpow_neg_three_halves_mul_stdNormPdf_nhdsGT_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ)) * stdNormPdf (-k / √u)) (𝓝[>] 0) (𝓝 0) := by
  have hk2 : 0 < k ^ 2 / 2 := by positivity
  have hlim_inf := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (k ^ 2 / 2) hk2
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hcomp : Tendsto (fun u : ℝ ↦
      (Real.sqrt (2 * π))⁻¹ * ((u⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(k ^ 2 / 2) * u⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hlim_inf.comp hinv).const_mul (Real.sqrt (2 * π))⁻¹
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := mem_Ioi.mp hu
  rw [stdNormPdf_eq, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
  have harg : -((-k / √u) ^ 2 / 2) = -(k ^ 2 / 2) * u⁻¹ := by
    rw [div_pow, neg_sq, Real.sq_sqrt hu_pos.le]
    field_simp
  rw [harg]
  ring

end StandardNormal

/-! ### 2. Brownian Running-Infimum Survival Curve (Reflection Principle) -/

section BrownianSurvival

/-- **Brownian running-infimum survival function** `G_k^W(t) = 2 Φ(-k / √t) - 1` for `t > 0`
(`1` for `t ≤ 0`). -/
def bmSurvival (k t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else 2 * stdNormCdf (-k / √t) - 1

/-- Evaluation of `bmSurvival` for `t ≤ 0`. -/
@[simp]
theorem bmSurvival_of_nonpos (k : ℝ) {t : ℝ} (ht : t ≤ 0) : bmSurvival k t = 1 :=
  ite_eq_left ht

/-- Evaluation of `bmSurvival` at `t = 0`. -/
theorem bmSurvival_zero (k : ℝ) : bmSurvival k 0 = 1 :=
  bmSurvival_of_nonpos k le_rfl

/-- Evaluation of `bmSurvival` for `0 < t`. -/
theorem bmSurvival_of_pos (k : ℝ) {t : ℝ} (ht : 0 < t) :
    bmSurvival k t = 2 * stdNormCdf (-k / √t) - 1 :=
  ite_eq_right (not_le.mpr ht)

/-- **Brownian first-passage density** `g_k^W(t) = (-k / t^(3/2)) φ(-k / √t)` for `t > 0` (`0` for
`t ≤ 0`). -/
def bmFirstPassageDensity (k t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (-k / t ^ (3 / 2 : ℝ)) * stdNormPdf (-k / √t)

/-- Evaluation of `bmFirstPassageDensity` for `0 < t`. -/
theorem bmFirstPassageDensity_of_pos (k : ℝ) {t : ℝ} (ht : 0 < t) :
    bmFirstPassageDensity k t = (-k / t ^ (3 / 2 : ℝ)) * stdNormPdf (-k / √t) :=
  ite_eq_right (not_le.mpr ht)

/-- Positivity of `bmFirstPassageDensity k t` for `k < 0` and `0 < t`. -/
theorem bmFirstPassageDensity_pos {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 < t) :
    0 < bmFirstPassageDensity k t := by
  rw [bmFirstPassageDensity_of_pos k ht]
  exact mul_pos (div_pos (neg_pos.mpr hk) (Real.rpow_pos_of_pos ht _)) (stdNormPdf_pos _)

/-- Negation of a filtered pre-Brownian motion is a filtered pre-Brownian motion. -/
theorem isFilteredPreBrownianReal_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (fun s ω ↦ -W s ω) P where
  toIsPreBrownianReal := by
    change IsPreBrownianReal (-W) P
    exact hW.toIsPreBrownianReal.neg
  adapted s := (hW.adapted s).neg
  indep_sub s t hst := by
    have hcomp : MeasurableSpace.comap ((fun ω ↦ -W t ω) - fun ω ↦ -W s ω) inferInstance ≤
        MeasurableSpace.comap (W t - W s) inferInstance := by
      have heq : ((fun ω ↦ -W t ω) - fun ω ↦ -W s ω) = (fun x : ℝ ↦ -x) ∘ (W t - W s) := by
        ext ω
        simp only [Function.comp_apply, Pi.sub_apply]
        ring
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_neg.comap_le
    exact indep_of_indep_of_le_left (hW.indep_sub hst) hcomp

/-- **Brownian reflection survival formula**: for a continuous filtered Brownian motion `W`
starting at `0` and any barrier `k < 0`, `fptSurvival P W k t = bmSurvival k t` for all
`t ≥ 0`. -/
theorem fptSurvival_brownian_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P W k t = bmSurvival k t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [bmSurvival_zero]
    exact fptSurvival_zero_eq_one (Eventually.of_forall hcont) (Eventually.of_forall fun ω ↦ by
      rw [h0 ω]; exact hk)
  · rw [bmSurvival_of_pos k ht_pos]
    let Wneg : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
    have hWneg : IsFilteredPreBrownianReal ℱ Wneg P := isFilteredPreBrownianReal_neg hW
    have hcont_neg : ∀ ω, Continuous (Wneg · ω) := fun ω ↦ (hcont ω).neg
    have h0_neg : ∀ ω, Wneg 0 ω = 0 := fun ω ↦ by simp [Wneg, h0 ω]
    let T : ℝ≥0 := ⟨t, ht⟩
    have hT_pos : 0 < T := ht_pos
    have hT_ne : T ≠ 0 := hT_pos.ne'
    have hmeas_tau : Measurable (firstPassageBelow W k) :=
      measurable_firstPassageBelow (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont k
    have hset_compl : {ω | (T : WithTop ℝ≥0) < firstPassageBelow W k ω} =
        {ω | firstPassageBelow W k ω ≤ T}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    have htn : t.toNNReal = T := Real.toNNReal_of_nonneg ht
    rw [fptSurvival_def, survivalProb_def, htn, hset_compl,
      measureReal_compl (measurableSet_le hmeas_tau measurable_const), probReal_univ]
    have htau_eq : {ω | firstPassageBelow W k ω ≤ T} =
        {ω | levelPassageTime Wneg (-k) ω ≤ T} := by
      ext ω; simp [firstPassageBelow_eq_levelPassageTime_neg, Wneg]
    rw [htau_eq, measureReal_def,
      hWneg.measure_levelPassageTime_le_eq_two_mul hcont_neg h0_neg (neg_pos.mpr hk) hT_pos,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hneg_set : {ω | -k ≤ Wneg T ω} = W T ⁻¹' Set.Iic k := by
      ext ω; simp [Wneg]
    have htail : (P {ω | -k ≤ Wneg T ω}).toReal = 1 - stdNormCdf (-k / √t) := by
      change P.real {ω | -k ≤ Wneg T ω} = 1 - stdNormCdf (-k / √t)
      rw [hneg_set, ← map_measureReal_apply ((hW.adapted T).mono (ℱ.le T) le_rfl) measurableSet_Iic,
        (hW.hasLaw_eval T).map_eq, ← cdf_eq_real,
        cdf_gaussianReal_eq_cdf_zero_one 0 hT_ne k, sub_zero,
        show k / √(T : ℝ) = -(-k / √t) by change k / √t = -(-k / √t); ring,
        cdf_gaussianReal_zero_one_neg]
      rfl
    rw [htail]
    ring

/-- Derivative of `bmSurvival k` at `0 < t`. -/
theorem hasDerivAt_bmSurvival (k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bmSurvival k) (-bmFirstPassageDensity k t) t := by
  have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hquot : HasDerivAt (fun s ↦ -k / √s) (k / (2 * t ^ (3 / 2 : ℝ))) t := by
    have hraw := (hasDerivAt_const t (-k)).div hsqrt hsqrt_ne
    convert hraw using 1
    have ht32 : t ^ (3 / 2 : ℝ) = t * √t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [ht32, Real.sq_sqrt ht.le]
    field_simp [hsqrt_ne, ht.ne']
    ring
  have hcomp := (hasDerivAt_stdNormCdf (-k / √t)).comp t hquot
  have h2 := (hcomp.const_mul 2).sub_const 1
  have hev : (fun s ↦ 2 * stdNormCdf (-k / √s) - 1) =ᶠ[𝓝 t] bmSurvival k := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (bmSurvival_of_pos k hs).symm
  refine (h2.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [bmFirstPassageDensity_of_pos k ht]
  ring

/-- Right continuity of `bmSurvival k` at `0` for `k < 0`. -/
theorem continuousWithinAt_bmSurvival_zero {k : ℝ} (hk : k < 0) :
    ContinuousWithinAt (bmSurvival k) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, bmSurvival_zero]
  have hdiv : Tendsto (fun t : ℝ ↦ -k / √t) (𝓝[>] 0) atTop := by
    have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hsqrt_tend).const_mul_atTop (neg_pos.mpr hk)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * stdNormCdf (-k / √t) - 1) (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_stdNormCdf_atTop.comp hdiv).const_mul 2).sub_const 1
    norm_num at h
    exact h
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (bmSurvival_of_pos k ht).symm)

/-- **Regularity of the Brownian running-infimum survival function**: for every `k < 0`,
`bmSurvival k` is a regular survival function (`IsRegularSurvival`). -/
theorem isRegularSurvival_bmSurvival {k : ℝ} (hk : k < 0) :
    IsRegularSurvival (bmSurvival k) := by
  have hcont : ContinuousOn (bmSurvival k) (Set.Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · exact continuousWithinAt_bmSurvival_zero hk
    · exact ((hasDerivAt_bmSurvival k ht_pos).continuousAt.continuousWithinAt)
  have hanti : StrictAntiOn (bmSurvival k) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht ↦ ?_
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hasDerivAt_bmSurvival k ht_pos).deriv]
    exact neg_lt_zero.mpr (bmFirstPassageDensity_pos hk ht_pos)
  refine ⟨fun t ht ↦ ?_, bmSurvival_zero k, ?_, fun T hT ↦ ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · refine ⟨?_, (hanti self_mem_Ici ht ht_pos).le.trans_eq (bmSurvival_zero k)⟩
      rw [bmSurvival_of_pos k ht_pos]
      have hpos : 1 / 2 < stdNormCdf (-k / √t) := by
        rw [← stdNormCdf_zero]
        exact strictMono_stdNormCdf (div_pos (neg_pos.mpr hk) (Real.sqrt_pos.mpr ht_pos))
      linarith
  · have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_sqrt_atTop
    have hquot_zero : Tendsto (fun t : ℝ ↦ -k / √t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hlim : Tendsto (fun t : ℝ ↦ 2 * stdNormCdf (-k / √t) - 1) atTop (𝓝 0) := by
      have h := ((continuous_stdNormCdf.tendsto 0).comp hquot_zero).const_mul 2
      rw [stdNormCdf_zero] at h
      simpa using h.sub_const 1
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun _ ht ↦ (bmSurvival_of_pos k ht).symm)
  · have hcont_u : ContinuousOn (bmSurvival k) (uIcc 0 T) :=
      hcont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
    have hanti_icc : MonotoneOn (fun s ↦ -bmSurvival k s) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact fun _ ha _ hb hab ↦ neg_le_neg (hanti.antitoneOn ha.1 hb.1 hab)
    have hint : IntervalIntegrable (deriv (bmSurvival k)) volume 0 T := by
      convert hanti_icc.intervalIntegrable_deriv.neg using 1
      ext x
      simp
    refine hcont_u.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty (fun t ht ↦ ?_) hint
    have ht_pos : 0 < t := by
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact ht.1.1
    rw [(hasDerivAt_bmSurvival k ht_pos).deriv]
    exact hasDerivAt_bmSurvival k ht_pos
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [(hasDerivAt_bmSurvival k ht).deriv]
    exact neg_lt_zero.mpr (bmFirstPassageDensity_pos hk ht)

end BrownianSurvival

/-! ### 3. Closed-Form Brownian Implied Clock (Theorem 1) -/

section BrownianImpliedClock

/-- **Closed-form Brownian implied clock** (Eq. (10)):
`Θ_k^{G,W}(t) = (k / Φ⁻¹((1 + G(t)) / 2)) ^ 2` for `t > 0` (`0` for `t ≤ 0`). -/
def bmImpliedClock (G : ℝ → ℝ) (k t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (k / stdNormQuantile ((1 + G t) / 2)) ^ 2

/-- Evaluation of `bmImpliedClock` for `t ≤ 0`. -/
@[simp]
theorem bmImpliedClock_of_nonpos (G : ℝ → ℝ) (k : ℝ) {t : ℝ} (ht : t ≤ 0) :
    bmImpliedClock G k t = 0 :=
  ite_eq_left ht

/-- Evaluation of `bmImpliedClock` at `t = 0`. -/
theorem bmImpliedClock_zero (G : ℝ → ℝ) (k : ℝ) : bmImpliedClock G k 0 = 0 :=
  bmImpliedClock_of_nonpos G k le_rfl

/-- Evaluation of `bmImpliedClock` for `0 < t`. -/
theorem bmImpliedClock_of_pos (G : ℝ → ℝ) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    bmImpliedClock G k t = (k / stdNormQuantile ((1 + G t) / 2)) ^ 2 :=
  ite_eq_right (not_le.mpr ht)

/-- **Theorem 1 (closed-form inverse representation)**: for any regular survival function `G`,
barrier `k < 0`, and `t ≥ 0`, `bmImpliedClock G k t` coincides with the general implied clock
`impliedClock G (bmSurvival k) t`. -/
theorem bmImpliedClock_eq_impliedClock {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    bmImpliedClock G k t = impliedClock G (bmSurvival k) t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [bmImpliedClock_zero, impliedClock_zero ⟨hG, isRegularSurvival_bmSurvival hk⟩]
  · rw [bmImpliedClock_of_pos G k ht_pos, impliedClock_def]
    have hGt_pos : 0 < G t := hG.pos ht
    have hGt_lt1 : G t < 1 := hG.lt_one_of_pos ht_pos
    have hu1 : 1 / 2 < (1 + G t) / 2 := by linarith
    have hu2 : (1 + G t) / 2 < 1 := by linarith
    let z := stdNormQuantile ((1 + G t) / 2)
    have hz_pos : 0 < z := stdNormQuantile_pos_of_half_lt hu1 hu2
    let u := (k / z) ^ 2
    have hu_pos : 0 < u := sq_pos_of_ne_zero (div_ne_zero hk.ne hz_pos.ne')
    have hsqrt_u : √u = -k / z := by
      dsimp [u]
      rw [show (k / z) ^ 2 = (-k / z) ^ 2 by ring,
        Real.sqrt_sq (div_nonneg (neg_nonneg.mpr hk.le) hz_pos.le)]
    have hbm_u : bmSurvival k u = G t := by
      rw [bmSurvival_of_pos k hu_pos, hsqrt_u,
        show -k / (-k / z) = z by field_simp [hk.ne, hz_pos.ne'],
        stdNormCdf_stdNormQuantile ⟨by linarith, hu2⟩]
      ring
    change u = survivalInv (bmSurvival k) (G t)
    rw [← hbm_u, (isRegularSurvival_bmSurvival hk).survivalInv_comp hu_pos.le]

/-- **Theorem 1 (clock property)**: for any regular survival function `G` and barrier `k < 0`,
`bmImpliedClock G k` is a deterministic clock (`IsClock`). -/
theorem isClock_bmImpliedClock {G : ℝ → ℝ} (hG : IsRegularSurvival G) {k : ℝ} (hk : k < 0) :
    IsClock (bmImpliedClock G k) := by
  have hImp := impliedClock_isClock ⟨hG, isRegularSurvival_bmSurvival hk⟩
  obtain ⟨θ, hθ_rate, hθ_int⟩ := hImp
  refine ⟨θ, hθ_rate, fun t ht ↦ ?_⟩
  rw [bmImpliedClock_eq_impliedClock hG hk ht, hθ_int t ht]

/-- **Theorem 1 (exact calibration)**: time-changing a continuous filtered Brownian motion `W` by
`bmImpliedClock G k` produces a structural default time whose survival probability matches `G(t)`
at every time `t ≥ 0`. -/
theorem fptSurvival_clockTimeChange_bmImpliedClock {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (clockTimeChange W (bmImpliedClock G k)) k t = G t := by
  have hΘ := isClock_bmImpliedClock hG hk
  rw [fptSurvival_clockTimeChange_eq (Eventually.of_forall hcont) hΘ.isClockWeak.1
      hΘ.continuousOn hΘ.isClockWeak.2.1.monotoneOn k ht,
    fptSurvival_brownian_eq hW hcont h0 hk (hΘ.nonneg ht),
    bmImpliedClock_eq_impliedClock hG hk ht]
  exact impliedClock_isImpliedClock ⟨hG, isRegularSurvival_bmSurvival hk⟩ t ht

end BrownianImpliedClock

/-! ### 4. Deterministic Time-Change Representation (Dambis–Dubins–Schwarz) -/

section DeterministicTimeChange

/-- A deterministic measurable function with locally square-integrable square is Brownian
integrable with respect to any filtration. -/
theorem brownianIntegrable_of_intervalIntegrable_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_sq : ∀ T ≥ 0, IntervalIntegrable (fun s ↦ σ s ^ 2) volume 0 T) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ σ (t : ℝ)) := by
  refine ⟨((hσ_meas.comp measurable_coe_nnreal_real).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hmemLp : MemLp (fun s : ℝ≥0 ↦ σ (s : ℝ)) 2 (timeMeasure T) := by
    have haes : AEStronglyMeasurable (fun s : ℝ≥0 ↦ σ (s : ℝ)) (timeMeasure T) :=
      (hσ_meas.comp measurable_coe_nnreal_real).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq haes, timeMeasure_def]
    change IntegrableOn ((fun x : ℝ ↦ σ x ^ 2) ∘ ((↑) : ℝ≥0 → ℝ)) (Set.Ioc 0 T)
      (Measure.comap ((↑) : ℝ≥0 → ℝ) volume)
    let emb : MeasurableEmbedding NNReal.toReal := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hpre : Set.Ioc (0 : ℝ≥0) T = NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) := by ext x; simp
    have hrange : Set.range NNReal.toReal = Set.Ici (0 : ℝ) := Subtype.range_coe_subtype
    rw [hpre, ← emb.integrableOn_map_iff, emb.map_comap, hrange, IntegrableOn,
      Measure.restrict_restrict_of_subset (fun (_ : ℝ) (h : _ ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ h.1.le)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (hσ_sq (T : ℝ) T.coe_nonneg)
  exact hmemLp.comp_fst P

/-- **Inverse clock** `Θ⁻¹(u) = sSup {t ≥ 0 | Θ t ≤ u}` associated with a deterministic
clock `Θ`. -/
def clockInv (Θ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ Θ t ≤ u}

/-- For a deterministic clock `Θ` and `u ≥ 0`, `0 ≤ clockInv Θ u` and `Θ (clockInv Θ u) = u`. -/
theorem IsClock.clockInv_apply_nonneg {Θ : ℝ → ℝ} (hΘ : IsClock Θ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ clockInv Θ u ∧ Θ (clockInv Θ u) = u := by
  have hΘw := hΘ.isClockWeak
  obtain ⟨T, hT⟩ := ((hΘw.2.2.1.eventually (eventually_gt_atTop u)).and
    (eventually_ge_atTop 0)).exists
  have hmem : u ∈ Set.Icc (Θ 0) (Θ T) := ⟨hΘw.1.symm ▸ hu, hT.1.le⟩
  obtain ⟨t₀, ht₀, hΘt₀⟩ := intermediate_value_Icc hT.2
    (hΘ.continuousOn.mono Icc_subset_Ici_self) hmem
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ Θ t ≤ u}
  have ht₀_mem : t₀ ∈ S := ⟨ht₀.1, hΘt₀.le⟩
  have hS_le : ∀ t ∈ S, t ≤ t₀ := fun t ht ↦ by
    by_contra hgt
    push Not at hgt
    exact (hΘw.2.1 ht₀.1 ht.1 hgt).not_ge (hΘt₀ ▸ ht.2)
  have hsup : sSup S = t₀ := le_antisymm (csSup_le ⟨t₀, ht₀_mem⟩ hS_le)
    (le_csSup ⟨t₀, hS_le⟩ ht₀_mem)
  change 0 ≤ sSup S ∧ Θ (sSup S) = u
  rw [hsup]
  exact ⟨ht₀.1, hΘt₀⟩

/-- Left-inverse identity `clockInv Θ (Θ t) = t` for `t ≥ 0`. -/
theorem IsClock.clockInv_comp {Θ : ℝ → ℝ} (hΘ : IsClock Θ) {t : ℝ} (ht : 0 ≤ t) :
    clockInv Θ (Θ t) = t := by
  obtain ⟨h0, hΘt⟩ := hΘ.clockInv_apply_nonneg (hΘ.nonneg ht)
  exact hΘ.isClockWeak.2.1.injOn h0 ht hΘt

/-- `clockInv Θ 0 = 0`. -/
theorem IsClock.clockInv_zero {Θ : ℝ → ℝ} (hΘ : IsClock Θ) : clockInv Θ 0 = 0 := by
  simpa [hΘ.isClockWeak.1] using hΘ.clockInv_comp le_rfl

/-- Strict monotonicity of `clockInv Θ` on `[0, ∞)`. -/
theorem IsClock.strictMonoOn_clockInv {Θ : ℝ → ℝ} (hΘ : IsClock Θ) :
    StrictMonoOn (clockInv Θ) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  obtain ⟨ht₁, hΘt₁⟩ := hΘ.clockInv_apply_nonneg hu₁
  obtain ⟨ht₂, hΘt₂⟩ := hΘ.clockInv_apply_nonneg hu₂
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · exact hlt.ne (hΘt₁ ▸ hΘt₂ ▸ heq ▸ rfl)
  · exact hlt.not_ge (hΘt₁ ▸ hΘt₂ ▸ (hΘ.isClockWeak.2.1 ht₂ ht₁ hgt).le)

/-- Continuity of `clockInv Θ` on `[0, ∞)`. -/
theorem IsClock.continuousOn_clockInv {Θ : ℝ → ℝ} (hΘ : IsClock Θ) :
    ContinuousOn (clockInv Θ) (Set.Ici 0) := by
  intro u hu
  have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu
  let b := u + 1
  have hb_nonneg : 0 ≤ b := by dsimp [b]; linarith [mem_Ici.mp hu_mem]
  let t_b := clockInv Θ b
  have ht_b_nonneg : 0 ≤ t_b := (hΘ.clockInv_apply_nonneg hb_nonneg).1
  let K : Set ℝ := Set.Icc 0 t_b
  have hK_cont : ContinuousOn Θ K := hΘ.continuousOn.mono Icc_subset_Ici_self
  have hK_inj : K.InjOn Θ := hΘ.isClockWeak.2.1.injOn.mono Icc_subset_Ici_self
  have hinv_cont := hK_cont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl hK_inj
    (by simp)
  have hΘK : Θ '' K = Set.Icc 0 b := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hΘt_b : Θ t_b = b := (hΘ.clockInv_apply_nonneg hb_nonneg).2
      exact ⟨hΘ.nonneg ht.1, hΘt_b ▸ hΘ.isClockWeak.2.1.monotoneOn ht.1 ht_b_nonneg ht.2⟩
    · intro hz
      obtain ⟨htz, hΘtz⟩ := hΘ.clockInv_apply_nonneg hz.1
      have htz_le : clockInv Θ z ≤ t_b :=
        hΘ.strictMonoOn_clockInv.monotoneOn hz.1 hb_nonneg hz.2
      exact ⟨clockInv Θ z, ⟨htz, htz_le⟩, hΘtz⟩
  have hEq : Set.EqOn (Function.invFunOn Θ K) (clockInv Θ) (Set.Icc 0 b) := by
    intro z hz
    have htz_mem : clockInv Θ z ∈ K :=
      ⟨(hΘ.clockInv_apply_nonneg hz.1).1,
        hΘ.strictMonoOn_clockInv.monotoneOn hz.1 hb_nonneg hz.2⟩
    have hΘz : Θ (clockInv Θ z) = z := (hΘ.clockInv_apply_nonneg hz.1).2
    exact hK_inj (Function.invFunOn_mem (hΘK.ge hz)) htz_mem
      ((Function.invFunOn_eq (hΘK.ge hz)).trans hΘz.symm)
  rw [hΘK] at hinv_cont
  have hcont_Icc : ContinuousOn (clockInv Θ) (Set.Icc 0 b) :=
    hinv_cont.congr fun z hz ↦ (hEq hz).symm
  have hu_icc : u ∈ Set.Icc 0 b := ⟨mem_Ici.mp hu_mem, by dsimp [b]; linarith⟩
  refine (hcont_Icc.continuousWithinAt hu_icc).mono_of_mem_nhdsWithin ?_
  have hmem : Set.Ico 0 b ∈ 𝓝[Set.Ici 0] u := by
    rw [show Set.Ico 0 b = Set.Ici 0 ∩ Set.Iio b by ext z; simp]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by dsimp [b]; linarith))
  exact mem_of_superset hmem Set.Ico_subset_Icc_self

/-- **Time-changed Brownian motion via Lévy's characterization (Dambis–Dubins–Schwarz for
deterministic clocks)**: if `Θ` is a deterministic clock (`IsClock Θ`) with measurable rate `σ`
satisfying `∫_0^t σ²(s) ds = Θ(t)` for all `t ≥ 0`, and `S_t = ∫_0^t σ(s) dB_s` for a continuous
filtered Brownian motion `B`, then the time-changed process `W_u := S_{Θ⁻¹(u)}` is a standard
Brownian motion (`IsBrownianReal W P`) and `S_t = W_{Θ(t)}` almost surely for all `t ≥ 0`. -/
theorem isBrownianReal_itoIntegral_timeChange {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcontB : ∀ ω, Continuous (B · ω))
    {Θ σ : ℝ → ℝ} (hΘ : IsClock Θ) (hσ_meas : Measurable σ)
    (hσ_sq : ∀ t ≥ 0, IntervalIntegrable (fun s ↦ σ s ^ 2) volume 0 t)
    (hΘ_eq : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, σ s ^ 2 = Θ t) :
    let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ σ (t : ℝ)
    let τ : ℝ≥0 → ℝ≥0 := fun u ↦ (clockInv Θ (u : ℝ)).toNNReal
    let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ hB.itoIntegral H (τ u) ω
    IsBrownianReal W P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, hB.itoIntegral H t ω = clockTimeChange W Θ t ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro H τ W
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_of_intervalIntegrable_sq hσ_meas hσ_sq
  have hS_mart : Martingale (hB.itoIntegral H) ℱ P :=
    hB.martingale_itoIntegral (Eventually.of_forall hcontB) hH
  have hS_cont := hB.ae_continuous_itoIntegral (Eventually.of_forall hcontB) hH
  have hS_zero := hB.itoIntegral_zero_ae_eq (Eventually.of_forall hcontB) hH
  have hτ_mono : Monotone τ := fun u v huv ↦
    Real.toNNReal_le_toNNReal (hΘ.strictMonoOn_clockInv.monotoneOn u.coe_nonneg v.coe_nonneg
      (NNReal.coe_le_coe.mpr huv))
  have hτ_coe : ∀ u : ℝ≥0, (τ u : ℝ) = clockInv Θ (u : ℝ) := fun u ↦
    Real.coe_toNNReal _ (hΘ.clockInv_apply_nonneg u.coe_nonneg).1
  have hΘ_τ : ∀ u : ℝ≥0, Θ (τ u : ℝ) = (u : ℝ) := fun u ↦ by
    rw [hτ_coe]
    exact (hΘ.clockInv_apply_nonneg u.coe_nonneg).2
  have hτ_cont : Continuous τ :=
    continuous_real_toNNReal.comp
      (hΘ.continuousOn_clockInv.comp_continuous NNReal.continuous_coe fun u ↦ u.coe_nonneg)
  let 𝒢 : Filtration ℝ≥0 mΩ :=
    { seq := fun u ↦ ℱ (τ u)
      mono' := fun _ _ huv ↦ ℱ.mono (hτ_mono huv)
      le' := fun u ↦ ℱ.le (τ u) }
  have hW_mart : Martingale W 𝒢 P :=
    ⟨fun u ↦ hS_mart.stronglyAdapted (τ u), fun u v huv ↦ hS_mart.condExp_ae_eq (hτ_mono huv)⟩
  have hW_L2 : ∀ u : ℝ≥0, MemLp (W u) 2 P := fun u ↦
    hB.memLp_itoIntegral (Eventually.of_forall hcontB) hH (τ u)
  have hqv_eval : ∀ (r : ℝ≥0) (ω : Ω), itoQuadVar H r ω = Θ (r : ℝ) := fun r ω ↦ by
    rw [itoQuadVar_apply]
    simp only [H]
    let emb : MeasurableEmbedding NNReal.toReal := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hpre : Set.Ioc (0 : ℝ≥0) r = NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (r : ℝ) := by ext x; simp
    have hrange : Set.range NNReal.toReal = Set.Ici (0 : ℝ) := Subtype.range_coe_subtype
    rw [nnvolume_def]
    calc
      ∫ s in Set.Ioc (0 : ℝ≥0) r, σ (s : ℝ) ^ 2 ∂Measure.comap NNReal.toReal volume
          = ∫ s in NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (r : ℝ), σ (NNReal.toReal s) ^ 2
              ∂Measure.comap NNReal.toReal volume := by rw [hpre]
      _ = ∫ x in Set.Ioc (0 : ℝ) (r : ℝ), σ x ^ 2 ∂Measure.map NNReal.toReal
              (Measure.comap NNReal.toReal volume) :=
            (emb.setIntegral_map (fun x : ℝ ↦ σ x ^ 2) (Set.Ioc (0 : ℝ) (r : ℝ))).symm
      _ = ∫ x in Set.Ioc (0 : ℝ) (r : ℝ), σ x ^ 2 ∂volume := by
            rw [emb.map_comap, hrange, Measure.restrict_restrict_of_subset
              (fun (_ : ℝ) (h : _ ∈ Set.Ioc (0 : ℝ) (r : ℝ)) ↦ h.1.le)]
      _ = Θ (r : ℝ) := by
            rw [← intervalIntegral.integral_of_le r.coe_nonneg, hΘ_eq (r : ℝ) r.coe_nonneg]
  have hW_sq_mart : Martingale (fun u ω ↦ W u ω ^ 2 - (u : ℝ)) 𝒢 P := by
    have hcomp_mart := hB.martingale_sq_itoIntegral_sub_itoQuadVar (Eventually.of_forall hcontB) hH
    have heq_proc : (fun u ω ↦ W u ω ^ 2 - (u : ℝ)) =
        fun u ω ↦ (hB.itoIntegral H (τ u) ω) ^ 2 - itoQuadVar H (τ u) ω := by
      ext u ω
      rw [hqv_eval (τ u) ω, hΘ_τ u]
    rw [heq_proc]
    exact ⟨fun u ↦ hcomp_mart.stronglyAdapted (τ u),
      fun u v huv ↦ hcomp_mart.condExp_ae_eq (hτ_mono huv)⟩
  have hW_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω) :=
    hS_cont.mono fun ω hω ↦ hω.comp hτ_cont
  have hW_zero : W 0 =ᵐ[P] 0 := by
    have hτ0 : τ 0 = 0 := by
      ext
      rw [hτ_coe, NNReal.coe_zero, hΘ.clockInv_zero]
    filter_upwards [hS_zero] with ω hω
    change hB.itoIntegral H (τ 0) ω = 0
    rw [hτ0]
    exact hω
  refine ⟨isBrownianReal_of_martingale_and_sq_sub hW_cont hW_zero hW_mart hW_L2 hW_sq_mart, ?_⟩
  refine Eventually.of_forall fun ω t ↦ ?_
  have hτ_Θ : τ (Θ (t : ℝ)).toNNReal = t := by
    ext
    rw [hτ_coe, Real.coe_toNNReal _ (hΘ.nonneg t.coe_nonneg), hΘ.clockInv_comp t.coe_nonneg]
  change hB.itoIntegral H t ω = hB.itoIntegral H (τ (Θ (t : ℝ)).toNNReal) ω
  rw [hτ_Θ]

/-- **First-passage survival of a time-changed diffusion martingale**: if `Θ` is a deterministic
clock with measurable rate `σ` satisfying `∫_0^t σ²(s) ds = Θ(t)`, and `S_t = ∫_0^t σ(s) dB_s`,
then `fptSurvival P S k t = bmSurvival k (Θ t)` for all `k < 0` and `t ≥ 0`. -/
theorem fptSurvival_itoIntegral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcontB : ∀ ω, Continuous (B · ω))
    {Θ σ : ℝ → ℝ} (hΘ : IsClock Θ) (hσ_meas : Measurable σ)
    (hσ_sq : ∀ t ≥ 0, IntervalIntegrable (fun s ↦ σ s ^ 2) volume 0 t)
    (hΘ_eq : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, σ s ^ 2 = Θ t)
    {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (hB.itoIntegral (fun s _ ↦ σ (s : ℝ))) k t = bmSurvival k (Θ t) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hW_bm, hS_eq⟩ :=
    isBrownianReal_itoIntegral_timeChange hB hcontB hΘ hσ_meas hσ_sq hΘ_eq
  let τ : ℝ≥0 → ℝ≥0 := fun u ↦ (clockInv Θ (u : ℝ)).toNNReal
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ hB.itoIntegral (fun s _ ↦ σ (s : ℝ)) (τ u) ω
  have hH : BrownianIntegrable ℱ P (fun s _ ↦ σ (s : ℝ)) :=
    brownianIntegrable_of_intervalIntegrable_sq hσ_meas hσ_sq
  have hS_cont := hB.ae_continuous_itoIntegral (Eventually.of_forall hcontB) hH
  have hW_0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ, hΘ.clockInv_zero])
    filter_upwards [hB.itoIntegral_zero_ae_eq (Eventually.of_forall hcontB) hH] with ω hω
    change hB.itoIntegral (fun s _ ↦ σ (s : ℝ)) (τ 0) ω = 0
    rw [hτ0]
    exact hω
  -- Modify `W` on a measurable null superset of `{ω | ¬(Continuous (W · ω) ∧ W 0 ω = 0)}`
  let N : Set Ω := {ω | Continuous (W · ω) ∧ W 0 ω = 0}
  have hN_ae : ∀ᵐ ω ∂P, ω ∈ N := by
    filter_upwards [hW_bm.cont, hW_0] with ω hc h0; exact ⟨hc, h0⟩
  obtain ⟨M₀, hN_sub, hM₀_meas, hM₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hN_ae)
  let N₀ : Set Ω := M₀ᶜ
  have hN₀_meas : MeasurableSet N₀ := hM₀_meas.compl
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∈ N₀ := measure_eq_zero_iff_ae_notMem.mp hM₀_null
  have hN₀_spec : ∀ ω ∈ N₀, Continuous (W · ω) ∧ W 0 ω = 0 :=
    fun ω hω ↦ by_contra fun hnot ↦ hω (hN_sub hnot)
  let W₀ : ℝ≥0 → Ω → ℝ := fun u ω ↦ by
    classical exact if ω ∈ N₀ then W u ω else 0
  have hW₀_cont : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    classical
    by_cases hω : ω ∈ N₀
    · simpa [W₀, hω] using (hN₀_spec ω hω).1
    · simpa [W₀, hω] using continuous_const
  have hW₀_0 : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by
    classical
    by_cases hω : ω ∈ N₀
    · simpa [W₀, hω] using (hN₀_spec ω hω).2
    · simp [W₀, hω]
  have hW₀_ae : ∀ u : ℝ≥0, W₀ u =ᵐ[P] W u := fun u ↦ by
    classical
    filter_upwards [hN₀_ae] with ω hω; simp [W₀, hω]
  have hW₀_meas : ∀ u : ℝ≥0, Measurable (W₀ u) := fun u ↦ by
    classical
    have hWu : Measurable (W u) := (hB.isBrownianItoIntegral_itoIntegral
      (Eventually.of_forall hcontB) hH).martingale.stronglyAdapted (τ u) |>.measurable.mono
      (ℱ.le (τ u)) le_rfl
    exact Measurable.ite hN₀_meas hWu measurable_const
  let ℱ₀ := Filtration.natural W₀ (fun u ↦ (hW₀_meas u).stronglyMeasurable)
  have hW₀_pre : IsPreBrownianReal W₀ P :=
    hW_bm.toIsPreBrownianReal.congr (fun u ↦ (hW₀_ae u).symm)
  have hW₀_filt : IsFilteredPreBrownianReal ℱ₀ W₀ P :=
    hW₀_pre.isFilteredPreBrownianReal_natural _
  have hS_tc : fptSurvival P (hB.itoIntegral (fun s _ ↦ σ (s : ℝ))) k t =
      fptSurvival P (clockTimeChange W₀ Θ) k t := by
    have hcont_tc : ∀ᵐ ω ∂P, Continuous (clockTimeChange W₀ Θ · ω) :=
      Eventually.of_forall fun ω ↦ (hW₀_cont ω).comp (continuous_real_toNNReal.comp
        (hΘ.continuousOn.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg))
    let T : ℝ≥0 := ⟨t, ht⟩
    calc
      fptSurvival P (hB.itoIntegral (fun s _ ↦ σ (s : ℝ))) k t
          = P.real {ω | k < runningInf (hB.itoIntegral (fun s _ ↦ σ (s : ℝ))) T ω} :=
            fptSurvival_eq_prob_lt_runningInf hS_cont k ht
      _ = P.real {ω | k < runningInf (clockTimeChange W₀ Θ) T ω} := by
            refine measureReal_congr ?_
            filter_upwards [hS_eq, hN₀_ae] with ω hω hωN
            have heq_run : runningInf (hB.itoIntegral (fun s _ ↦ σ (s : ℝ))) T ω =
                runningInf (clockTimeChange W₀ Θ) T ω := by
              rw [runningInf_def]
              congr 1
              ext y
              simp only [mem_image, clockTimeChange_apply, W₀, ite_eq_left hωN]
              constructor
              · rintro ⟨s, hs, rfl⟩
                exact ⟨s, hs, (hω s).symm⟩
              · rintro ⟨s, hs, rfl⟩
                exact ⟨s, hs, hω s⟩
            rw [heq_run]
      _ = fptSurvival P (clockTimeChange W₀ Θ) k t :=
            (fptSurvival_eq_prob_lt_runningInf hcont_tc k ht).symm
  rw [hS_tc, fptSurvival_clockTimeChange_eq (Eventually.of_forall hW₀_cont) hΘ.isClockWeak.1
      hΘ.continuousOn hΘ.isClockWeak.2.1.monotoneOn k ht,
    fptSurvival_brownian_eq hW₀_filt hW₀_cont hW₀_0 hk (hΘ.nonneg ht)]

end DeterministicTimeChange

/-! ### 5. Natural-Timescale Diffusion Calibration and Local Square-Integrability -/

section DiffusionCalibration

/-- **Calibrated Brownian diffusion coefficient** (Eq. (11)):
`σ(t) = -k * √((-deriv G t) / (z(t)³ * φ(z(t))))` for `t > 0` (`0` for `t ≤ 0`), where
`z(t) = Φ⁻¹((1 + G(t)) / 2)`. -/
def bmCalibratedVol (G : ℝ → ℝ) (k t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    let z := stdNormQuantile ((1 + G t) / 2);
    -k * Real.sqrt ((-deriv G t) / (z ^ 3 * stdNormPdf z))

/-- Evaluation of `bmCalibratedVol` for `t ≤ 0`. -/
@[simp]
theorem bmCalibratedVol_of_nonpos (G : ℝ → ℝ) (k : ℝ) {t : ℝ} (ht : t ≤ 0) :
    bmCalibratedVol G k t = 0 :=
  ite_eq_left ht

/-- Evaluation of `bmCalibratedVol` at `t = 0`. -/
theorem bmCalibratedVol_zero (G : ℝ → ℝ) (k : ℝ) : bmCalibratedVol G k 0 = 0 :=
  bmCalibratedVol_of_nonpos G k le_rfl

/-- Evaluation of `bmCalibratedVol` for `0 < t`. -/
theorem bmCalibratedVol_of_pos (G : ℝ → ℝ) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    bmCalibratedVol G k t =
      -k * Real.sqrt ((-deriv G t) /
        (stdNormQuantile ((1 + G t) / 2) ^ 3 * stdNormPdf (stdNormQuantile ((1 + G t) / 2)))) :=
  ite_eq_right (not_le.mpr ht)

/-- Borel measurability of `bmCalibratedVol G k` when `G` is measurable. -/
@[fun_prop]
theorem measurable_bmCalibratedVol {G : ℝ → ℝ} (hG_meas : Measurable G) (k : ℝ) :
    Measurable (bmCalibratedVol G k) := by
  have hq : Measurable stdNormQuantile :=
    (gaussianReal 0 1).measurable_quantile
  have hp : Measurable stdNormPdf := continuous_stdNormPdf.measurable
  have hz : Measurable (fun t : ℝ ↦ stdNormQuantile ((1 + G t) / 2)) :=
    hq.comp ((measurable_const.add hG_meas).div_const 2)
  have hd : Measurable (fun t : ℝ ↦ -deriv G t) := (measurable_deriv G).neg
  have hrad : Measurable (fun t : ℝ ↦
      (-deriv G t) / (stdNormQuantile ((1 + G t) / 2) ^ 3 *
        stdNormPdf (stdNormQuantile ((1 + G t) / 2)))) :=
    hd.div ((hz.pow_const 3).mul (hp.comp hz))
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact measurable_const.mul (Real.continuous_sqrt.measurable.comp hrad)

/-- Almost everywhere on `(0, ∞)`, `bmCalibratedVol G k t ^ 2` equals the derivative of
`bmImpliedClock G k` (Step 2 of Appendix A.1). -/
theorem ae_hasDerivAt_bmImpliedClock_eq_bmCalibratedVol_sq {G : ℝ → ℝ}
    (hG : IsRegularSurvival G) (k : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (bmImpliedClock G k) (bmCalibratedVol G k t ^ 2) t := by
  filter_upwards [hG.ae_hasDerivAt, hG.2.2.2.2, ae_restrict_mem measurableSet_Ioi] with
    t htG hdG ht_pos
  have ht_mem : 0 < t := mem_Ioi.mp ht_pos
  have hGt_pos : 0 < G t := hG.pos ht_mem.le
  have hGt_lt1 : G t < 1 := hG.lt_one_of_pos ht_mem
  have hu_mem : (1 + G t) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  let z := stdNormQuantile ((1 + G t) / 2)
  have hz_pos : 0 < z := stdNormQuantile_pos_of_half_lt (by linarith) (by linarith)
  have hz_deriv : HasDerivAt (fun s ↦ stdNormQuantile ((1 + G s) / 2))
      ((1 / stdNormPdf z) * (deriv G t / 2)) t :=
    (hasDerivAt_stdNormQuantile hu_mem).comp t ((htG.const_add 1).div_const 2)
  have hquot_deriv : HasDerivAt (fun s ↦ k / stdNormQuantile ((1 + G s) / 2))
      ((-k * ((1 / stdNormPdf z) * (deriv G t / 2))) / z ^ 2) t := by
    have hraw := (hasDerivAt_const t k).div hz_deriv hz_pos.ne'
    convert hraw using 1
    ring
  have hsq_deriv : HasDerivAt (fun s ↦ (k / stdNormQuantile ((1 + G s) / 2)) ^ 2)
      (2 * (k / z) ^ (2 - 1) * ((-k * ((1 / stdNormPdf z) * (deriv G t / 2))) / z ^ 2)) t :=
    hquot_deriv.pow 2
  have hev : (fun s ↦ (k / stdNormQuantile ((1 + G s) / 2)) ^ 2) =ᶠ[𝓝 t] bmImpliedClock G k := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_mem] with s hs
    exact (bmImpliedClock_of_pos G k hs).symm
  have hval_sq : bmCalibratedVol G k t ^ 2 =
      k ^ 2 * (-deriv G t) / (z ^ 3 * stdNormPdf z) := by
    rw [bmCalibratedVol_of_pos G k ht_mem, mul_pow,
      Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hdG.le) (mul_nonneg (pow_nonneg hz_pos.le 3)
        (stdNormPdf_pos z).le))]
    dsimp [z]
    ring
  refine (hsq_deriv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hval_sq]
  have hp_ne : stdNormPdf z ≠ 0 := (stdNormPdf_pos z).ne'
  have hz_ne : z ≠ 0 := hz_pos.ne'
  rw [show 2 - 1 = 1 from rfl, pow_one]
  field_simp [hp_ne, hz_ne]

/-- **Appendix Theorem 2 (FTC on `[ε, T]` and local square-integrability of `σ`)**: for every
regular survival function `G`, barrier `k < 0`, and horizon `T ≥ 0`, `bmCalibratedVol G k ^ 2`
is integrable on `[0, T]` and satisfies `∫_0^T σ²(t) dt = Θ_k^{G,W}(T) < ∞`. -/
theorem integral_bmCalibratedVol_sq_eq_bmImpliedClock {G : ℝ → ℝ}
    (hG : IsRegularSurvival G) {k : ℝ} (hk : k < 0) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ bmCalibratedVol G k t ^ 2) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, bmCalibratedVol G k t ^ 2 = bmImpliedClock G k T := by
  have hΘ_clock := isClock_bmImpliedClock hG hk
  have hΘw := hΘ_clock.isClockWeak
  have hae_deriv := ae_hasDerivAt_bmImpliedClock_eq_bmCalibratedVol_sq hG k
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      bmCalibratedVol G k t ^ 2 = deriv (bmImpliedClock G k) t :=
    hae_deriv.mono fun _ h ↦ h.deriv.symm
  have hint_deriv : IntervalIntegrable (deriv (bmImpliedClock G k)) volume 0 T :=
    (hΘw.2.2.2 T hT).intervalIntegrable_deriv
  have hint_congr : IntervalIntegrable (fun t ↦ bmCalibratedVol G k t ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hint_deriv ⊢
    refine hint_deriv.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hae_ioi := (ae_restrict_iff' measurableSet_Ioi).mp hae_eq
    filter_upwards [hae_ioi] with t ht hmem
    exact (ht hmem.1).symm
  refine ⟨hint_congr, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  have hint_eq : ∫ t in Set.Ioc 0 T, bmCalibratedVol G k t ^ 2 =
      ∫ t in Set.Ioc 0 T, deriv (bmImpliedClock G k) t := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae_ioi := (ae_restrict_iff' measurableSet_Ioi).mp hae_eq
    filter_upwards [hae_ioi] with t ht hmem
    exact ht hmem.1
  rw [hint_eq, ← intervalIntegral.integral_of_le hT,
    (hΘw.2.2.2 T hT).integral_deriv_eq_sub, bmImpliedClock_zero, sub_zero]

/-- Borel measurability of `bmCalibratedVol G k` for every regular survival function `G`. -/
theorem measurable_bmCalibratedVol_of_isRegularSurvival {G : ℝ → ℝ}
    (hG : IsRegularSurvival G) (k : ℝ) :
    Measurable (bmCalibratedVol G k) := by
  let G₀ : ℝ → ℝ := fun t ↦ G (max t 0)
  have hG₀_cont : Continuous G₀ :=
    hG.continuousOn.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have heq : bmCalibratedVol G k = bmCalibratedVol G₀ k := by
    ext t
    by_cases ht : t ≤ 0
    · rw [bmCalibratedVol_of_nonpos G k ht, bmCalibratedVol_of_nonpos G₀ k ht]
    · have ht_pos : 0 < t := not_le.mp ht
      rw [bmCalibratedVol_of_pos G k ht_pos, bmCalibratedVol_of_pos G₀ k ht_pos]
      have hGt : G₀ t = G t := by simp [G₀, max_eq_left ht_pos.le]
      have hderiv : deriv G₀ t = deriv G t := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
        simp [G₀, max_eq_left (mem_Ioi.mp hs).le]
      rw [hGt, hderiv]
  rw [heq]
  exact measurable_bmCalibratedVol hG₀_cont.measurable k

/-- `bmCalibratedVol G k` belongs to `L²([0, T])` for every `T ≥ 0` (Theorem 2). -/
theorem memLp_bmCalibratedVol {G : ℝ → ℝ} (hG : IsRegularSurvival G) {k : ℝ} (hk : k < 0)
    {T : ℝ} (hT : 0 ≤ T) :
    MemLp (bmCalibratedVol G k) 2 (volume.restrict (Set.Icc 0 T)) := by
  rw [memLp_two_iff_integrable_sq
    (measurable_bmCalibratedVol_of_isRegularSurvival hG k).aestronglyMeasurable,
    ← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (integral_bmCalibratedVol_sq_eq_bmImpliedClock hG hk hT).1

/-- **Corollary 1 (exact calibration in the natural time scale)**: for any continuous filtered
Brownian motion `B`, regular survival function `G`, and threshold `k < 0`, the diffusion martingale
`S_t = ∫_0^t σ(s) dB_s` with `σ = bmCalibratedVol G k` satisfies `G^{τ^S}(t) = G(t)` for all
`t ≥ 0`. -/
theorem fptSurvival_bmCalibratedDiffusion_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcontB : ∀ ω, Continuous (B · ω))
    {G : ℝ → ℝ} (hG : IsRegularSurvival G) {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (hB.itoIntegral (fun s _ ↦ bmCalibratedVol G k (s : ℝ))) k t = G t := by
  rw [fptSurvival_itoIntegral_eq hB hcontB (isClock_bmImpliedClock hG hk)
      (measurable_bmCalibratedVol_of_isRegularSurvival hG k)
      (fun T hT ↦ (integral_bmCalibratedVol_sq_eq_bmImpliedClock hG hk hT).1)
      (fun T hT ↦ (integral_bmCalibratedVol_sq_eq_bmImpliedClock hG hk hT).2) hk ht,
    bmImpliedClock_eq_impliedClock hG hk ht]
  exact impliedClock_isImpliedClock ⟨hG, isRegularSurvival_bmSurvival hk⟩ t ht

end DiffusionCalibration

/-! ### 6. Short-End Explosion of the Calibrated Volatility Rate (Remark 1) -/

section ShortEndExplosion

/-- **Remark 1 (explosion of the implied clock rate / squared volatility at `t = 0⁺`)**: if `G`
is a regular survival function whose hazard rate admits a strictly positive right limit
`lim_{t ↓ 0} h(t) = h₀ > 0`, then `σ²(t) = bmCalibratedVol G k t ^ 2 → +∞` as `t → 0⁺` for
every barrier `k < 0`. -/
theorem tendsto_bmCalibratedVol_sq_nhdsGT_zero {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {k h₀ : ℝ} (hk : k < 0) (hh₀ : 0 < h₀)
    (hh : Tendsto (hazardRate G) (𝓝[>] 0) (𝓝 h₀)) :
    Tendsto (fun t ↦ bmCalibratedVol G k t ^ 2) (𝓝[>] 0) atTop := by
  have hΘ_clock := isClock_bmImpliedClock hG hk
  have hΘ_zero : bmImpliedClock G k 0 = 0 := bmImpliedClock_zero G k
  have hΘ_tend_zero : Tendsto (bmImpliedClock G k) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦ hΘ_clock.pos (mem_Ioi.mp ht)⟩
    have hc := hΘ_clock.continuousOn.continuousWithinAt (self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)
    rw [ContinuousWithinAt, hΘ_zero] at hc
    exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hg_tend : Tendsto (fun t ↦ -deriv G t) (𝓝[>] 0) (𝓝 h₀) := by
    have hG_cont0 : Tendsto G (𝓝[>] 0) (𝓝 1) := by
      have hc := hG.continuousOn.continuousWithinAt (self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)
      rw [ContinuousWithinAt, hG.2.1] at hc
      exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hmul := hh.mul hG_cont0
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [hazardRate_def, div_mul_cancel₀ _ (hG.pos ht_pos.le).ne']
  have hden_tend : Tendsto (fun t ↦ bmFirstPassageDensity k (bmImpliedClock G k t))
      (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦
      bmFirstPassageDensity_pos hk (hΘ_clock.pos (mem_Ioi.mp ht))⟩
    have hdec := (tendsto_rpow_neg_three_halves_mul_stdNormPdf_nhdsGT_zero hk.ne).const_mul (-k)
    rw [mul_zero] at hdec
    have hcomp := hdec.comp hΘ_tend_zero
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hΘ_pos : 0 < bmImpliedClock G k t := hΘ_clock.pos (mem_Ioi.mp ht)
    simp only [Function.comp_apply, bmFirstPassageDensity_of_pos k hΘ_pos]
    rw [Real.rpow_neg hΘ_pos.le]
    ring
  have hquot_tend : Tendsto
      (fun t ↦ (-deriv G t) * (bmFirstPassageDensity k (bmImpliedClock G k t))⁻¹)
      (𝓝[>] 0) atTop :=
    hg_tend.pos_mul_atTop hh₀ (tendsto_inv_nhdsGT_zero.comp hden_tend)
  refine hquot_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hg_tend.eventually (Ioi_mem_nhds hh₀)] with t ht hgt_pos
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hΘ_pos : 0 < bmImpliedClock G k t := hΘ_clock.pos ht_pos
  have hGt_pos : 0 < G t := hG.pos ht_pos.le
  have hGt_lt1 : G t < 1 := hG.lt_one_of_pos ht_pos
  let z := stdNormQuantile ((1 + G t) / 2)
  have hz_pos : 0 < z := stdNormQuantile_pos_of_half_lt (by linarith) (by linarith)
  have hΘ_eq : bmImpliedClock G k t = (k / z) ^ 2 := bmImpliedClock_of_pos G k ht_pos
  have hsqrt_Θ : √(bmImpliedClock G k t) = -k / z := by
    rw [hΘ_eq, show (k / z) ^ 2 = (-k / z) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg (neg_nonneg.mpr hk.le) hz_pos.le)]
  have hΘ_32 : bmImpliedClock G k t ^ (3 / 2 : ℝ) = (-k / z) ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
      Real.rpow_mul hΘ_pos.le, ← Real.sqrt_eq_rpow, hsqrt_Θ]
    norm_cast
  have harg_pdf : -k / √(bmImpliedClock G k t) = z := by
    rw [hsqrt_Θ]
    field_simp [hk.ne, hz_pos.ne']
  rw [bmFirstPassageDensity_of_pos k hΘ_pos, hΘ_32, harg_pdf, bmCalibratedVol_of_pos G k ht_pos,
    mul_pow, Real.sq_sqrt (div_nonneg hgt_pos.le (mul_nonneg (pow_nonneg hz_pos.le 3)
      (stdNormPdf_pos z).le)), ← div_eq_mul_inv]
  dsimp [z]
  field_simp [hk.ne, hz_pos.ne', (stdNormPdf_pos z).ne']

end ShortEndExplosion

/-! ### 7. Domain-Authentic Wiener-Space Calibration Witness -/

section Witness

/-- **Intended-domain Wiener-space witness**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`
with `gluedWienerProcess`, target exponential curve `G(t) = exp(-t / 10)` (`h₀ = 1/10 > 0`), and
threshold `k = -1`, both the time-changed Brownian motion and the natural-timescale diffusion
martingale `S_t = ∫_0^t σ(s) dB_s` reproduce `G(t)` for all `t ≥ 0`, with `∫_0^T σ²(t) dt =
bmImpliedClock G (-1) T < ∞` and `σ²(t) → +∞` as `t → 0⁺`. -/
theorem exists_bmCalibration_wiener_witness :
    let G : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 10 : ℝ) * t)
    IsRegularSurvival G ∧
      IsClock (bmImpliedClock G (-1)) ∧
      (∀ t ≥ 0, fptSurvival stdWienerInfinitePi
        (clockTimeChange gluedWienerProcess (bmImpliedClock G (-1))) (-1) t = G t) ∧
      (∀ T ≥ 0, ∫ t in (0 : ℝ)..T, bmCalibratedVol G (-1) t ^ 2 = bmImpliedClock G (-1) T) ∧
      Tendsto (fun t ↦ bmCalibratedVol G (-1) t ^ 2) (𝓝[>] 0) atTop := by
  intro G
  have hG : IsRegularSurvival G := isRegularSurvival_exp_neg_mul (by norm_num)
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hhaz : Tendsto (hazardRate G) (𝓝[>] 0) (𝓝 (1 / 10 : ℝ)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    have hd : HasDerivAt G (-(1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 10 : ℝ) * s) (-(1 / 10 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(1 / 10 : ℝ))
      simpa [G, mul_comm] using hlin.exp
    rw [hazardRate_def, hd.deriv]
    dsimp [G]
    field_simp [(Real.exp_pos _).ne']
  refine ⟨hG, isClock_bmImpliedClock hG (by norm_num),
    fun t ht ↦ fptSurvival_clockTimeChange_bmImpliedClock hfilt continuous_gluedWienerProcess
      gluedWienerProcess_zero hG (by norm_num) ht,
    fun T hT ↦ (integral_bmCalibratedVol_sq_eq_bmImpliedClock hG (by norm_num) hT).2,
    tendsto_bmCalibratedVol_sq_nhdsGT_zero hG (by norm_num) (by norm_num) hhaz⟩

end Witness

end Papers.arxiv_2609_12666

