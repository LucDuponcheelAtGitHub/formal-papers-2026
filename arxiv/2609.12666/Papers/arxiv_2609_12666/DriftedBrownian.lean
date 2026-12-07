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

public import Papers.arxiv_2609_12666.BrownianCalibration
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Drifted Brownian Motion Latent Models and Time-Change Calibration

This module formalizes Section 4.1 (`\label{sec:BMdrift}`) of Frédéric Vrins and Damiano Brigo,
*Exact calibration of structural models via time-change* (`arXiv:2609.12666v2`), in Lean with
standard axioms:

1. **Drifted Brownian running-infimum survival function**: `driftedBmSurvival μ k t` (Eq. (12)),
   its reduction to `bmSurvival` at `μ = 0`, its identification `fptSurvival_driftedBrownian_eq`
   with the first-passage survival probability of `W̃_t = μ t + W_t` below `k < 0` for `μ ≤ 0` via
   the inverse Gaussian hitting law, and its explicit first-passage density
   `driftedBmFirstPassageDensity μ k t = (-k / t^(3/2)) φ((μ t - k) / √t)`.
2. **Regularity dichotomy (`μ ≤ 0` vs `μ > 0`)**: `isRegularSurvival_driftedBmSurvival` proves
   regularity for all `μ ≤ 0` and `k < 0`, while `tendsto_driftedBmSurvival_atTop_of_pos`,
   `not_isRegularSurvival_driftedBmSurvival_of_pos`, and
   `prob_firstPassageBelow_driftedBrownian_eq_top_of_pos` show that for `μ > 0` the never-hitting
   probability is `1 - exp(2 μ k) > 0`, breaking regularity.
3. **Exact calibration via time-changed drifted Brownian motion**: `driftedBmImpliedClock`, its
   clock property `isClock_driftedBmImpliedClock`, exact survival-curve calibration
   `fptSurvival_clockTimeChange_driftedBmImpliedClock`, and natural-timescale SDE representation
   `fptSurvival_driftedDiffusion_eq`.
4. **Scaled drifted Brownian motion reduction**: `firstPassageBelow_scaledDriftedBrownian_eq` and
   `fptSurvival_scaledDriftedBrownian_eq` showing that `μ t + γ W_t` below `k` reduces to drift
   `μ / |γ|` and barrier `k / |γ|` for every `γ ≠ 0`.

## Main declarations

* `driftedBmSurvival`, `driftedBmSurvival_zero_drift`, `driftedBmFirstPassageDensity`
* `hasDerivAt_driftedBmSurvival`, `fptSurvival_driftedBrownian_eq`,
  `isRegularSurvival_driftedBmSurvival`
* `tendsto_driftedBmSurvival_atTop_of_pos`, `not_isRegularSurvival_driftedBmSurvival_of_pos`,
  `prob_firstPassageBelow_driftedBrownian_eq_top_of_pos`
* `driftedBmImpliedClock`, `isClock_driftedBmImpliedClock`,
  `fptSurvival_clockTimeChange_driftedBmImpliedClock`, `fptSurvival_driftedDiffusion_eq`
* `firstPassageBelow_scaledDriftedBrownian_eq`, `fptSurvival_scaledDriftedBrownian_eq`
* `exists_driftedBmCalibration_wiener_witness`

## Source correspondence

* Frédéric Vrins and Damiano Brigo, *Exact calibration of structural models via time-change*,
  `arXiv:2609.12666v2`, Section 4.1:
  * Drifted Brownian running-infimum survival curve (Eq. (12)): `driftedBmSurvival`,
    `fptSurvival_driftedBrownian_eq`, `isRegularSurvival_driftedBmSurvival`.
  * Drift-sign regularity dichotomy (Footnote 6): `tendsto_driftedBmSurvival_atTop_of_pos`,
    `not_isRegularSurvival_driftedBmSurvival_of_pos`,
    `prob_firstPassageBelow_driftedBrownian_eq_top_of_pos`.
  * Time-changed drifted Brownian calibration and natural-timescale SDE (Eq. (13)):
    `driftedBmImpliedClock`, `isClock_driftedBmImpliedClock`,
    `fptSurvival_clockTimeChange_driftedBmImpliedClock`, `fptSurvival_driftedDiffusion_eq`.
  * Scaled drifted Brownian motion equivalence (Remark 2):
    `firstPassageBelow_scaledDriftedBrownian_eq`, `fptSurvival_scaledDriftedBrownian_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_12666

/-! ### 1. Drifted Brownian Running-Infimum Survival Curve and Density -/

section DriftedBrownianSurvival

/-- **Drifted Brownian running-infimum survival function** (Eq. (12)):
`G_k^{W̃}(t) = Φ((μ t - k) / √t) - exp(2 μ k) Φ((μ t + k) / √t)` for `t > 0` (`1` for `t ≤ 0`). -/
def driftedBmSurvival (μ k t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else
    stdNormCdf ((μ * t - k) / √t) - Real.exp (2 * μ * k) * stdNormCdf ((μ * t + k) / √t)

/-- Evaluation of `driftedBmSurvival` for `t ≤ 0`. -/
@[simp]
theorem driftedBmSurvival_of_nonpos (μ k : ℝ) {t : ℝ} (ht : t ≤ 0) :
    driftedBmSurvival μ k t = 1 :=
  ite_eq_left ht

/-- Evaluation of `driftedBmSurvival` at `t = 0`. -/
theorem driftedBmSurvival_zero (μ k : ℝ) : driftedBmSurvival μ k 0 = 1 :=
  driftedBmSurvival_of_nonpos μ k le_rfl

/-- Evaluation of `driftedBmSurvival` for `0 < t`. -/
theorem driftedBmSurvival_of_pos (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    driftedBmSurvival μ k t =
      stdNormCdf ((μ * t - k) / √t) - Real.exp (2 * μ * k) * stdNormCdf ((μ * t + k) / √t) :=
  ite_eq_right (not_le.mpr ht)

/-- At zero drift `μ = 0`, `driftedBmSurvival 0 k` reduces to `bmSurvival k`. -/
@[simp]
theorem driftedBmSurvival_zero_drift (k t : ℝ) :
    driftedBmSurvival 0 k t = bmSurvival k t := by
  by_cases ht : t ≤ 0
  · rw [driftedBmSurvival_of_nonpos 0 k ht, bmSurvival_of_nonpos k ht]
  · have ht_pos : 0 < t := not_le.mp ht
    rw [driftedBmSurvival_of_pos 0 k ht_pos, bmSurvival_of_pos k ht_pos]
    simp [show k / √t = -(-k / √t) by ring, stdNormCdf_neg]
    ring

/-- **Drifted Brownian first-passage density** `g_k^{W̃}(t) = (-k / t^(3/2)) φ((μ t - k) / √t)`
for `t > 0` (`0` for `t ≤ 0`). -/
def driftedBmFirstPassageDensity (μ k t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (-k / t ^ (3 / 2 : ℝ)) * stdNormPdf ((μ * t - k) / √t)

/-- Evaluation of `driftedBmFirstPassageDensity` for `0 < t`. -/
theorem driftedBmFirstPassageDensity_of_pos (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    driftedBmFirstPassageDensity μ k t =
      (-k / t ^ (3 / 2 : ℝ)) * stdNormPdf ((μ * t - k) / √t) :=
  ite_eq_right (not_le.mpr ht)

/-- Positivity of `driftedBmFirstPassageDensity μ k t` for `k < 0` and `0 < t`. -/
theorem driftedBmFirstPassageDensity_pos (μ : ℝ) {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 < t) :
    0 < driftedBmFirstPassageDensity μ k t := by
  rw [driftedBmFirstPassageDensity_of_pos μ k ht]
  exact mul_pos (div_pos (neg_pos.mpr hk) (Real.rpow_pos_of_pos ht _)) (stdNormPdf_pos _)

/-- Density identity `exp(2 μ k) φ((μ t + k) / √t) = φ((μ t - k) / √t)` for `0 < t`. -/
theorem exp_mul_stdNormPdf_drifted_eq (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (2 * μ * k) * stdNormPdf ((μ * t + k) / √t) =
      stdNormPdf ((μ * t - k) / √t) := by
  rw [stdNormPdf_eq, stdNormPdf_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  rw [div_pow, div_pow, Real.sq_sqrt ht.le]
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne]
  ring

/-- Derivative of `driftedBmSurvival μ k` at `0 < t`. -/
theorem hasDerivAt_driftedBmSurvival (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (driftedBmSurvival μ k) (-driftedBmFirstPassageDensity μ k t) t := by
  have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have ht32 : t ^ (3 / 2 : ℝ) = t * √t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hquot (c : ℝ) : HasDerivAt (fun s ↦ (μ * s + c) / √s)
      ((μ * t - c) / (2 * t ^ (3 / 2 : ℝ))) t := by
    have hnum : HasDerivAt (fun s ↦ μ * s + c) μ t := by
      simpa using ((hasDerivAt_id t).const_mul μ).add_const c
    have hraw := hnum.div hsqrt hsqrt_ne
    refine hraw.congr_deriv ?_
    rw [ht32, Real.sq_sqrt ht.le]
    field_simp [hsqrt_ne, ht.ne']
    rw [Real.sq_sqrt ht.le]
    ring
  have h1 : HasDerivAt (fun s ↦ stdNormCdf ((μ * s - k) / √s))
      (stdNormPdf ((μ * t - k) / √t) * ((μ * t + k) / (2 * t ^ (3 / 2 : ℝ)))) t := by
    have hc := (hasDerivAt_stdNormCdf ((μ * t - k) / √t)).comp t (hquot (-k))
    refine hc.congr_deriv ?_
    ring
  have h2 := ((hasDerivAt_stdNormCdf ((μ * t + k) / √t)).comp t (hquot k)).const_mul
    (Real.exp (2 * μ * k))
  have hsub := h1.sub h2
  have hev : (fun s ↦ stdNormCdf ((μ * s - k) / √s) -
      Real.exp (2 * μ * k) * stdNormCdf ((μ * s + k) / √s)) =ᶠ[𝓝 t] driftedBmSurvival μ k := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (driftedBmSurvival_of_pos μ k hs).symm
  refine (hsub.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [driftedBmFirstPassageDensity_of_pos μ k ht]
  have hpdf := exp_mul_stdNormPdf_drifted_eq μ k ht
  calc stdNormPdf ((μ * t - k) / √t) * ((μ * t + k) / (2 * t ^ (3 / 2 : ℝ))) -
        Real.exp (2 * μ * k) * (stdNormPdf ((μ * t + k) / √t) *
          ((μ * t - k) / (2 * t ^ (3 / 2 : ℝ))))
      = stdNormPdf ((μ * t - k) / √t) * ((μ * t + k) / (2 * t ^ (3 / 2 : ℝ))) -
          (Real.exp (2 * μ * k) * stdNormPdf ((μ * t + k) / √t)) *
            ((μ * t - k) / (2 * t ^ (3 / 2 : ℝ))) := by ring
    _ = stdNormPdf ((μ * t - k) / √t) *
          ((μ * t + k) / (2 * t ^ (3 / 2 : ℝ)) - (μ * t - k) / (2 * t ^ (3 / 2 : ℝ))) := by
        rw [hpdf]; ring
    _ = -((-k / t ^ (3 / 2 : ℝ)) * stdNormPdf ((μ * t - k) / √t)) := by ring

/-- Right continuity of `driftedBmSurvival μ k` at `0` for `k < 0`. -/
theorem continuousWithinAt_driftedBmSurvival_zero (μ : ℝ) {k : ℝ} (hk : k < 0) :
    ContinuousWithinAt (driftedBmSurvival μ k) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, driftedBmSurvival_zero]
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
  have hinv_sqrt : Tendsto (fun t : ℝ ↦ (√t)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_tend
  have harg1 : Tendsto (fun t : ℝ ↦ (μ * t - k) / √t) (𝓝[>] 0) atTop := by
    have hnum : Tendsto (fun t : ℝ ↦ μ * t - k) (𝓝[>] 0) (𝓝 (-k)) := by
      have h : Tendsto (fun t : ℝ ↦ μ * t - k) (𝓝 0) (𝓝 (μ * 0 - k)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have hmul := hinv_sqrt.atTop_mul_pos (neg_pos.mpr hk) hnum
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    ring
  have harg2 : Tendsto (fun t : ℝ ↦ (μ * t + k) / √t) (𝓝[>] 0) atBot := by
    have hnum : Tendsto (fun t : ℝ ↦ μ * t + k) (𝓝[>] 0) (𝓝 k) := by
      have h : Tendsto (fun t : ℝ ↦ μ * t + k) (𝓝 0) (𝓝 (μ * 0 + k)) :=
        ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have hmul := hinv_sqrt.atTop_mul_neg hk hnum
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    ring
  have hlim : Tendsto (fun t : ℝ ↦ stdNormCdf ((μ * t - k) / √t) -
      Real.exp (2 * μ * k) * stdNormCdf ((μ * t + k) / √t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_stdNormCdf_atTop.comp harg1).sub
      ((tendsto_stdNormCdf_atBot.comp harg2).const_mul (Real.exp (2 * μ * k)))
    norm_num at h
    exact h
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦
    (driftedBmSurvival_of_pos μ k ht).symm)

/-- **Drifted Brownian running-infimum survival formula (Eq. (12))**: for a continuous filtered
Brownian motion `W` starting at `0`, nonpositive drift `μ ≤ 0`, barrier `k < 0`, and `t ≥ 0`,
`fptSurvival P (driftedBrownian μ 1 W) k t = driftedBmSurvival μ k t`. -/
theorem fptSurvival_driftedBrownian_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : μ ≤ 0) {k : ℝ} (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (driftedBrownian μ 1 W) k t = driftedBmSurvival μ k t := by
  rcases hμ.eq_or_lt with rfl | hμ_neg
  · rw [driftedBmZero_eq, driftedBmSurvival_zero_drift]
    exact fptSurvival_brownian_eq hW hcont h0 hk ht
  · have := (hW.hasLaw_eval 0).isProbabilityMeasure
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [driftedBmSurvival_zero]
      exact fptSurvival_zero_eq_one
        (Eventually.of_forall fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω))
        (Eventually.of_forall fun ω ↦ by simp [h0 ω, hk])
    · rw [driftedBmSurvival_of_pos μ k ht_pos]
      let Wneg : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
      have hWneg : IsFilteredPreBrownianReal ℱ Wneg P := isFilteredPreBrownianReal_neg hW
      have hcont_neg : ∀ ω, Continuous (Wneg · ω) := fun ω ↦ (hcont ω).neg
      have h0_neg : ∀ ω, Wneg 0 ω = 0 := fun ω ↦ by simp [Wneg, h0 ω]
      let ν : ℝ := -μ
      let a : ℝ := -k
      have hν_pos : 0 < ν := neg_pos.mpr hμ_neg
      have ha_pos : 0 < a := neg_pos.mpr hk
      let τ : Ω → WithTop ℝ≥0 := levelPassageTime (driftedBrownian ν 1 Wneg) a
      have hτ_meas : Measurable τ := measurable_levelPassageTime
        (fun s ↦ measurable_driftedBrownian ν 1
          (fun r ↦ (hWneg.adapted r).mono (ℱ.le r) le_rfl) s)
        (fun ω ↦ continuous_driftedBrownian ν 1 (hcont_neg ω)) a
      have hae_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
        (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
          (hWneg.prob_levelPassageTime_driftedBrownian_lt_top hcont_neg h0_neg hν_pos.le ha_pos)
      have hlaw := hWneg.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure
        hcont_neg h0_neg hν_pos ha_pos
      let T : ℝ≥0 := ⟨t, ht⟩
      have htn : t.toNNReal = T := Real.toNNReal_of_nonneg ht
      have hset_eq : {ω | (T : WithTop ℝ≥0) < firstPassageBelow (driftedBrownian μ 1 W) k ω} =ᵐ[P]
          {ω | t < (((τ ω).untopD 0 : ℝ≥0) : ℝ)} := by
        filter_upwards [hae_fin] with ω hfin
        have hfp : firstPassageBelow (driftedBrownian μ 1 W) k ω = τ ω := by
          rw [firstPassageBelow_eq_levelPassageTime_neg]
          congr 1
          ext s ω'
          simp [driftedBrownian_apply, ν, Wneg, neg_add_rev]
          ring
        rw [hfp]
        cases hval : τ ω with
        | top => exact False.elim (hfin.ne hval)
        | coe u =>
          rw [WithTop.untopD_coe, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
          rfl
      have hmap := map_measureReal_apply
        (NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)) measurableSet_Ioi
        (μ := P) (s := Set.Ioi t)
      have hmap_eq : Measure.map (NNReal.toReal ∘ fun x ↦ (τ x).untopD 0) P =
          inverseGaussianMeasure (a / ν) (a ^ 2) := hlaw.map_eq
      have : IsProbabilityMeasure (inverseGaussianMeasure (a / ν) (a ^ 2)) :=
        ⟨by rw [← hmap_eq, Measure.map_apply
          (NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      rw [fptSurvival_def, survivalProb_def, htn, measureReal_congr hset_eq,
        show {ω | t < (((τ ω).untopD 0 : ℝ≥0) : ℝ)} =
          (NNReal.toReal ∘ fun x ↦ (τ x).untopD 0) ⁻¹' Set.Ioi t from rfl,
        ← hmap, hmap_eq, ← compl_Iic,
        measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
        cdf_inverseGaussianMeasure_of_pos (div_pos ha_pos hν_pos) (pow_pos ha_pos 2) ht_pos]
      have hk_ne : k ≠ 0 := hk.ne
      have harg1 : √(a ^ 2 / t) * (t / (a / ν) - 1) = -((μ * t - k) / √t) := by
        rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha_pos.le]
        dsimp [ν, a]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have hν_ne : ν ≠ 0 := hν_pos.ne'
        have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht_pos
        field_simp [ha_ne, hν_ne, hsqrt_ne, hk_ne]
      have harg2 : -(√(a ^ 2 / t) * (t / (a / ν) + 1)) = (μ * t + k) / √t := by
        rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha_pos.le]
        dsimp [ν, a]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have hν_ne : ν ≠ 0 := hν_pos.ne'
        have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht_pos
        field_simp [ha_ne, hν_ne, hsqrt_ne, hk_ne]
      have hexp : 2 * a ^ 2 / (a / ν) = 2 * μ * k := by
        dsimp [ν, a]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have hν_ne : ν ≠ 0 := hν_pos.ne'
        field_simp [ha_ne, hν_ne]
      rw [harg1, harg2, hexp]
      simp only [← stdNormCdf_def, stdNormCdf_neg]
      ring
where
  driftedBmZero_eq (W : ℝ≥0 → Ω → ℝ) : driftedBrownian 0 1 W = W := driftedBrownian_zero_one W

/-- **Regularity of drifted Brownian running-infimum survival curve (Footnote 6)**: for `μ ≤ 0`
and `k < 0`, `driftedBmSurvival μ k` is a regular survival function (`IsRegularSurvival`). -/
theorem isRegularSurvival_driftedBmSurvival {μ k : ℝ} (hμ : μ ≤ 0) (hk : k < 0) :
    IsRegularSurvival (driftedBmSurvival μ k) := by
  have hcont : ContinuousOn (driftedBmSurvival μ k) (Set.Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · exact continuousWithinAt_driftedBmSurvival_zero μ hk
    · exact (hasDerivAt_driftedBmSurvival μ k ht_pos).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (driftedBmSurvival μ k) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht ↦ ?_
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hasDerivAt_driftedBmSurvival μ k ht_pos).deriv]
    exact neg_lt_zero.mpr (driftedBmFirstPassageDensity_pos μ hk ht_pos)
  have hlim_zero : Tendsto (driftedBmSurvival μ k) atTop (𝓝 0) := by
    rcases hμ.eq_or_lt with rfl | hμ_neg
    · simp_rw [funext (driftedBmSurvival_zero_drift k)]
      exact (isRegularSurvival_bmSurvival hk).2.2.1
    · have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_sqrt_atTop
      have hquot_bot (c : ℝ) : Tendsto (fun t : ℝ ↦ (μ * t + c) / √t) atTop atBot := by
        have hrew : Tendsto (fun t : ℝ ↦ μ * √t + c / √t) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (hsqrt_top.const_mul_atTop (neg_pos.mpr hμ_neg)) |>.congr
            fun _ ↦ by simp only [Function.comp_apply]; ring).atBot_add
            (tendsto_const_nhds.div_atTop hsqrt_top)
        refine hrew.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
        have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
        calc μ * √t + c / √t = (μ * (√t) ^ 2 + c) / √t := by field_simp [hsqrt_ne]
          _ = (μ * t + c) / √t := by rw [Real.sq_sqrt ht.le]
      have h1 := tendsto_stdNormCdf_atBot.comp (by simpa [sub_eq_add_neg] using hquot_bot (-k))
      have h2 := (tendsto_stdNormCdf_atBot.comp (hquot_bot k)).const_mul (Real.exp (2 * μ * k))
      have hlim := h1.sub h2
      norm_num at hlim
      exact hlim.congr' ((eventually_gt_atTop 0).mono fun _ ht ↦
        (driftedBmSurvival_of_pos μ k ht).symm)
  refine ⟨fun t ht ↦ ?_, driftedBmSurvival_zero μ k, hlim_zero, fun T hT ↦ ?_, ?_⟩
  · have ht0 : (0 : ℝ) ≤ t := mem_Ici.mp ht
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have ht1 : t + 1 ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
      have hlt1 : driftedBmSurvival μ k (t + 1) < driftedBmSurvival μ k t :=
        hanti ht ht1 (by linarith)
      have hev_le : ∀ᶠ s in atTop, driftedBmSurvival μ k s ≤ driftedBmSurvival μ k (t + 1) :=
        (eventually_ge_atTop (t + 1)).mono fun s hs ↦
          hanti.antitoneOn ht1 (mem_Ici.mpr (by linarith)) hs
      have h0_le : 0 ≤ driftedBmSurvival μ k (t + 1) := le_of_tendsto hlim_zero hev_le
      linarith
    · rcases ht0.eq_or_lt with rfl | ht_pos
      · simp
      · exact (hanti self_mem_Ici ht ht_pos).le.trans_eq (driftedBmSurvival_zero μ k)
  · have hcont_u : ContinuousOn (driftedBmSurvival μ k) (uIcc 0 T) :=
      hcont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
    have hanti_icc : MonotoneOn (fun s ↦ -driftedBmSurvival μ k s) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact fun _ ha _ hb hab ↦ neg_le_neg (hanti.antitoneOn ha.1 hb.1 hab)
    have hint : IntervalIntegrable (deriv (driftedBmSurvival μ k)) volume 0 T := by
      convert hanti_icc.intervalIntegrable_deriv.neg using 1
      ext x
      simp
    refine hcont_u.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty (fun t ht ↦ ?_) hint
    have ht_pos : 0 < t := by
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact ht.1.1
    rw [(hasDerivAt_driftedBmSurvival μ k ht_pos).deriv]
    exact hasDerivAt_driftedBmSurvival μ k ht_pos
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [(hasDerivAt_driftedBmSurvival μ k ht).deriv]
    exact neg_lt_zero.mpr (driftedBmFirstPassageDensity_pos μ hk ht)

end DriftedBrownianSurvival

/-! ### 2. Positive-Drift Defectiveness and Non-Regularity (Footnote 6) -/

section PositiveDriftDefectiveness

/-- **Positive-drift asymptotic survival probability (Footnote 6)**: for `0 < μ` and `k < 0`,
`lim_{t → ∞} G_k^{W̃}(t) = 1 - exp(2 μ k) > 0`. -/
theorem tendsto_driftedBmSurvival_atTop_of_pos {μ k : ℝ} (hμ : 0 < μ) (_hk : k < 0) :
    Tendsto (driftedBmSurvival μ k) atTop (𝓝 (1 - Real.exp (2 * μ * k))) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_sqrt_atTop
  have hquot_top (c : ℝ) : Tendsto (fun t : ℝ ↦ (μ * t + c) / √t) atTop atTop := by
    have hrew : Tendsto (fun t : ℝ ↦ μ * √t + c / √t) atTop atTop :=
      (hsqrt_top.const_mul_atTop hμ).atTop_add (tendsto_const_nhds.div_atTop hsqrt_top)
    refine hrew.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    calc μ * √t + c / √t = (μ * (√t) ^ 2 + c) / √t := by field_simp [hsqrt_ne]
      _ = (μ * t + c) / √t := by rw [Real.sq_sqrt ht.le]
  have h1 := tendsto_stdNormCdf_atTop.comp (by simpa [sub_eq_add_neg] using hquot_top (-k))
  have h2 := (tendsto_stdNormCdf_atTop.comp (hquot_top k)).const_mul (Real.exp (2 * μ * k))
  have hlim := h1.sub h2
  rw [mul_one] at hlim
  exact hlim.congr' ((eventually_gt_atTop 0).mono fun _ ht ↦
    (driftedBmSurvival_of_pos μ k ht).symm)

/-- For `0 < μ` and `k < 0`, `driftedBmSurvival μ k` is **not** a regular survival function. -/
theorem not_isRegularSurvival_driftedBmSurvival_of_pos {μ k : ℝ} (hμ : 0 < μ) (hk : k < 0) :
    ¬ IsRegularSurvival (driftedBmSurvival μ k) := by
  intro hreg
  have hlim_pos : 0 < 1 - Real.exp (2 * μ * k) := by
    have hexp_lt : Real.exp (2 * μ * k) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have heq := tendsto_nhds_unique (tendsto_driftedBmSurvival_atTop_of_pos hμ hk) hreg.2.2.1
  linarith

/-- **Defective hitting probability under positive drift (Footnote 6)**: for `0 < μ` and `k < 0`,
a drifted Brownian motion `μ t + W_t` starting at `0` avoids the barrier `k < 0` forever with
strictly positive probability `P(τ_k^{W̃} = ∞) = 1 - exp(2 μ k) > 0`. -/
theorem prob_firstPassageBelow_driftedBrownian_eq_top_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ k : ℝ} (hμ : 0 < μ) (hk : k < 0) :
    P.real {ω | firstPassageBelow (driftedBrownian μ 1 W) k ω = ⊤} =
      1 - Real.exp (2 * μ * k) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Wneg : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
  have hWneg : IsFilteredPreBrownianReal ℱ Wneg P := isFilteredPreBrownianReal_neg hW
  have hcont_neg : ∀ ω, Continuous (Wneg · ω) := fun ω ↦ (hcont ω).neg
  have h0_neg : ∀ ω, Wneg 0 ω = 0 := fun ω ↦ by simp [Wneg, h0 ω]
  have hmeas : Measurable (levelPassageTime (driftedBrownian (-μ) 1 Wneg) (-k)) :=
    measurable_levelPassageTime
      (fun s ↦ measurable_driftedBrownian (-μ) 1
        (fun r ↦ (hWneg.adapted r).mono (ℱ.le r) le_rfl) s)
      (fun ω ↦ continuous_driftedBrownian (-μ) 1 (hcont_neg ω)) (-k)
  have hset_eq : {ω | firstPassageBelow (driftedBrownian μ 1 W) k ω = ⊤} =
      {ω | levelPassageTime (driftedBrownian (-μ) 1 Wneg) (-k) ω < ⊤}ᶜ := by
    ext ω
    have hfp : firstPassageBelow (driftedBrownian μ 1 W) k ω =
        levelPassageTime (driftedBrownian (-μ) 1 Wneg) (-k) ω := by
      rw [firstPassageBelow_eq_levelPassageTime_neg]
      congr 1
      ext s ω'
      simp [driftedBrownian_apply, Wneg, neg_add_rev]
      ring
    dsimp only [mem_ofPred_eq, mem_compl_iff]
    rw [hfp]
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    cases hval : levelPassageTime (driftedBrownian (-μ) 1 Wneg) (-k) ω with
    | top => rfl
    | coe a => exact False.elim (h (by rw [mem_ofPred_eq, hval]; exact WithTop.coe_lt_top a))
  rw [hset_eq, measureReal_compl (measurableSet_lt hmeas measurable_const), probReal_univ,
    hWneg.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hcont_neg h0_neg
      (neg_lt_zero.mpr hμ) (neg_pos.mpr hk),
    show 2 * -μ * -k = 2 * μ * k by ring]

end PositiveDriftDefectiveness

/-! ### 3. Implied Clock Calibration and Scaled Drifted Brownian Motion (Section 4.1 & Remark 2) -/

section DriftedCalibrationAndScaling

/-- **Implied clock for a drifted Brownian latent model**: `Θ_k^{G, W̃} = (G_k^{W̃})⁻¹ ∘ G`. -/
def driftedBmImpliedClock (G : ℝ → ℝ) (μ k t : ℝ) : ℝ :=
  impliedClock G (driftedBmSurvival μ k) t

/-- Under `IsRegularSurvival G`, `μ ≤ 0`, and `k < 0`, `driftedBmImpliedClock G μ k` is a
deterministic clock (`IsClock`). -/
theorem isClock_driftedBmImpliedClock {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {μ k : ℝ} (hμ : μ ≤ 0) (hk : k < 0) :
    IsClock (driftedBmImpliedClock G μ k) :=
  impliedClock_isClock ⟨hG, isRegularSurvival_driftedBmSurvival hμ hk⟩

/-- **Exact calibration of time-changed drifted Brownian motion**: for `μ ≤ 0`, `k < 0`, and
regular `G`, time-changing `W̃_t = μ t + W_t` by `Θ = driftedBmImpliedClock G μ k` matches `G(t)`
at every time `t ≥ 0`. -/
theorem fptSurvival_clockTimeChange_driftedBmImpliedClock {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {μ k : ℝ} (hμ : μ ≤ 0) (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (clockTimeChange (driftedBrownian μ 1 W) (driftedBmImpliedClock G μ k)) k t =
      G t := by
  have hΘ := isClock_driftedBmImpliedClock hG hμ hk
  rw [fptSurvival_clockTimeChange_eq
      (Eventually.of_forall fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω))
      hΘ.isClockWeak.1 hΘ.continuousOn hΘ.isClockWeak.2.1.monotoneOn k ht,
    fptSurvival_driftedBrownian_eq hW hcont h0 hμ hk (hΘ.nonneg ht)]
  exact impliedClock_isImpliedClock ⟨hG, isRegularSurvival_driftedBmSurvival hμ hk⟩ t ht

/-- **Natural-timescale SDE representation for drifted Brownian calibration (Eq. (13))**: if `Θ`
is a deterministic clock with measurable rate `σ` satisfying `∫_0^t σ²(s) ds = Θ(t)`, then the
natural-timescale process `S_t = μ Θ(t) + ∫_0^t σ(s) dB_s` satisfies
`fptSurvival P S k t = driftedBmSurvival μ k (Θ t)` for all `μ ≤ 0`, `k < 0`, and `t ≥ 0`. -/
theorem fptSurvival_driftedDiffusion_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcontB : ∀ ω, Continuous (B · ω))
    {Θ σ : ℝ → ℝ} (hΘ : IsClock Θ) (hσ_meas : Measurable σ)
    (hσ_sq : ∀ t ≥ 0, IntervalIntegrable (fun s ↦ σ s ^ 2) volume 0 t)
    (hΘ_eq : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, σ s ^ 2 = Θ t)
    {μ k : ℝ} (hμ : μ ≤ 0) (hk : k < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (fun s ω ↦ μ * Θ (s : ℝ) +
      hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω) k t = driftedBmSurvival μ k (Θ t) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hW_bm, hS_eq⟩ :=
    isBrownianReal_itoIntegral_timeChange hB hcontB hΘ hσ_meas hσ_sq hΘ_eq
  let τ : ℝ≥0 → ℝ≥0 := fun u ↦ (clockInv Θ (u : ℝ)).toNNReal
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) (τ u) ω
  have hH : BrownianIntegrable ℱ P (fun r _ ↦ σ (r : ℝ)) :=
    brownianIntegrable_of_intervalIntegrable_sq hσ_meas hσ_sq
  have hS_cont := hB.ae_continuous_itoIntegral (Eventually.of_forall hcontB) hH
  have hW_0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ, hΘ.clockInv_zero])
    filter_upwards [hB.itoIntegral_zero_ae_eq (Eventually.of_forall hcontB) hH] with ω hω
    change hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) (τ 0) ω = 0
    rw [hτ0]; exact hω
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
  have hW₀_filt : IsFilteredPreBrownianReal ℱ₀ W₀ P :=
    (hW_bm.toIsPreBrownianReal.congr (fun u ↦ (hW₀_ae u).symm)).isFilteredPreBrownianReal_natural _
  have hS_drift_cont : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦
      μ * Θ (s : ℝ) + hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω) := by
    filter_upwards [hS_cont] with ω hω
    exact (continuous_const.mul
      (hΘ.continuousOn.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg)).add hω
  have hS_tc : fptSurvival P (fun s ω ↦ μ * Θ (s : ℝ) +
      hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω) k t =
      fptSurvival P (clockTimeChange (driftedBrownian μ 1 W₀) Θ) k t := by
    let T : ℝ≥0 := ⟨t, ht⟩
    calc
      fptSurvival P (fun s ω ↦ μ * Θ (s : ℝ) + hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω) k t
          = P.real {ω | k < runningInf (fun s ω' ↦ μ * Θ (s : ℝ) +
              hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω') T ω} :=
            fptSurvival_eq_prob_lt_runningInf hS_drift_cont k ht
      _ = P.real {ω | k < runningInf (clockTimeChange (driftedBrownian μ 1 W₀) Θ) T ω} := by
            refine measureReal_congr ?_
            filter_upwards [hS_eq, hN₀_ae] with ω hω hωN
            have heq_run : runningInf (fun s ω' ↦ μ * Θ (s : ℝ) +
                  hB.itoIntegral (fun r _ ↦ σ (r : ℝ)) s ω') T ω =
                runningInf (clockTimeChange (driftedBrownian μ 1 W₀) Θ) T ω := by
              rw [runningInf_def]
              congr 1
              ext y
              simp only [mem_image, clockTimeChange_apply, driftedBrownian_apply, one_mul,
                W₀, ite_eq_left hωN]
              constructor
              · rintro ⟨s, hs, rfl⟩
                refine ⟨s, hs, ?_⟩
                rw [Real.coe_toNNReal _ (hΘ.nonneg s.coe_nonneg), hω s, clockTimeChange_apply]
              · rintro ⟨s, hs, rfl⟩
                refine ⟨s, hs, ?_⟩
                rw [Real.coe_toNNReal _ (hΘ.nonneg s.coe_nonneg), hω s, clockTimeChange_apply]
            rw [heq_run]
      _ = fptSurvival P (clockTimeChange (driftedBrownian μ 1 W₀) Θ) k t :=
            (fptSurvival_eq_prob_lt_runningInf (Eventually.of_forall fun ω ↦
              (continuous_driftedBrownian μ 1 (hW₀_cont ω)).comp (continuous_real_toNNReal.comp
                (hΘ.continuousOn.comp_continuous NNReal.continuous_coe
                  fun s ↦ s.coe_nonneg))) k ht).symm
  rw [hS_tc, fptSurvival_clockTimeChange_eq
      (Eventually.of_forall fun ω ↦ continuous_driftedBrownian μ 1 (hW₀_cont ω))
      hΘ.isClockWeak.1 hΘ.continuousOn hΘ.isClockWeak.2.1.monotoneOn k ht,
    fptSurvival_driftedBrownian_eq hW₀_filt hW₀_cont hW₀_0 hμ hk (hΘ.nonneg ht)]

/-- **Remark 2 (pathwise scaling invariance of drifted Brownian first-passage time)**: for any
`γ ≠ 0`, the first-passage time of `Ŵ_t = μ t + γ W_t` below `k` coincides pathwise with the
first-passage time of `(μ / |γ|) t + sgn(γ) W_t` below `k / |γ|`. -/
theorem firstPassageBelow_scaledDriftedBrownian_eq {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (μ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℝ) (ω : Ω) :
    firstPassageBelow (driftedBrownian μ γ W) k ω =
      firstPassageBelow
        (driftedBrownian (μ / |γ|) 1 (fun t ω' ↦ (γ / |γ|) * W t ω')) (k / |γ|) ω := by
  have habs_pos : 0 < |γ| := abs_pos.mpr hγ
  have hset : {t : ℝ≥0 | driftedBrownian μ γ W t ω ≤ k} =
      {t : ℝ≥0 | driftedBrownian (μ / |γ|) 1 (fun t ω' ↦ (γ / |γ|) * W t ω') t ω ≤ k / |γ|} := by
    refine Set.ext fun t ↦ ?_
    simp only [mem_ofPred_eq, driftedBrownian_apply, one_mul]
    have heq : μ / |γ| * (t : ℝ) + γ / |γ| * W t ω = (μ * (t : ℝ) + γ * W t ω) / |γ| := by
      field_simp [habs_pos.ne']
    rw [heq, div_le_div_iff_of_pos_right habs_pos]
  classical
  rw [firstPassageBelow_def, hittingAfter_def, firstPassageBelow_def, hittingAfter_def]
  refine ite_congr (propext (exists_congr fun j ↦ ?_))
    (fun _ ↦ by simp only [mem_Iic, zero_le, true_and, hset]) (fun _ ↦ rfl)
  simp only [mem_Iic, zero_le, true_and]
  exact Set.ext_iff.mp hset j

/-- **Remark 2 (survival probability of scaled drifted Brownian motion)**: for `γ ≠ 0`,
`μ / |γ| ≤ 0`, `k / |γ| < 0`, and `t ≥ 0`,
`fptSurvival P (driftedBrownian μ γ W) k t = driftedBmSurvival (μ / |γ|) (k / |γ|) t`. -/
theorem fptSurvival_scaledDriftedBrownian_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℝ)
    (hμ : μ / |γ| ≤ 0) (hk : k / |γ| < 0) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (driftedBrownian μ γ W) k t = driftedBmSurvival (μ / |γ|) (k / |γ|) t := by
  have habs_pos : 0 < |γ| := abs_pos.mpr hγ
  let Wsgn : ℝ≥0 → Ω → ℝ := fun s ω ↦ (γ / |γ|) * W s ω
  have hWsgn : IsFilteredPreBrownianReal ℱ Wsgn P := by
    rcases lt_or_gt_of_ne hγ with hneg | hpos
    · have hs : γ / |γ| = -1 := by rw [abs_of_neg hneg]; field_simp [hneg.ne]
      have heq : Wsgn = fun s ω ↦ -W s ω := by ext s ω; simp [Wsgn, hs]
      rw [heq]
      exact isFilteredPreBrownianReal_neg hW
    · have hs : γ / |γ| = 1 := by rw [abs_of_pos hpos]; field_simp [hpos.ne']
      have heq : Wsgn = W := by ext s ω; simp [Wsgn, hs]
      rw [heq]
      exact hW
  have hcont_sgn : ∀ ω, Continuous (Wsgn · ω) := fun ω ↦ continuous_const.mul (hcont ω)
  have h0_sgn : ∀ ω, Wsgn 0 ω = 0 := fun ω ↦ by simp [Wsgn, h0 ω]
  have hfp_eq : fptSurvival P (driftedBrownian μ γ W) k t =
      fptSurvival P (driftedBrownian (μ / |γ|) 1 Wsgn) (k / |γ|) t := by
    simp only [fptSurvival_def, survivalProb_def,
      firstPassageBelow_scaledDriftedBrownian_eq W μ hγ k]
    rfl
  rw [hfp_eq, fptSurvival_driftedBrownian_eq hWsgn hcont_sgn h0_sgn hμ hk ht]

end DriftedCalibrationAndScaling

/-! ### 4. Domain-Authentic Wiener-Space Witness -/

section Witness

/-- **Intended-domain Wiener-space witness for drifted Brownian motion**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`, negative drift
`μ = -1` and barrier `k = -1` yield a regular survival curve `driftedBmSurvival (-1) (-1)`
calibrated to `G(t) = exp(-t / 10)` via `driftedBmImpliedClock`, whereas positive drift `μ = 1`
yields a defective hitting probability `P(τ = ∞) = 1 - exp(-2) > 0` and non-regularity. -/
theorem exists_driftedBmCalibration_wiener_witness :
    let G : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 10 : ℝ) * t)
    IsRegularSurvival (driftedBmSurvival (-1) (-1)) ∧
      ¬ IsRegularSurvival (driftedBmSurvival 1 (-1)) ∧
      stdWienerInfinitePi.real
        {ω | firstPassageBelow (driftedBrownian 1 1 gluedWienerProcess) (-1) ω = ⊤} =
        1 - Real.exp (-2) ∧
      (∀ t ≥ 0, fptSurvival stdWienerInfinitePi
        (clockTimeChange (driftedBrownian (-1) 1 gluedWienerProcess)
          (driftedBmImpliedClock G (-1) (-1))) (-1) t = G t) := by
  intro G
  have hG : IsRegularSurvival G := isRegularSurvival_exp_neg_mul (by norm_num)
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hpos := prob_firstPassageBelow_driftedBrownian_eq_top_of_pos hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero zero_lt_one (k := -1) (by norm_num)
  rw [show (2 : ℝ) * 1 * (-1) = -2 by ring] at hpos
  refine ⟨isRegularSurvival_driftedBmSurvival (by norm_num) (by norm_num),
    not_isRegularSurvival_driftedBmSurvival_of_pos zero_lt_one (by norm_num),
    hpos,
    fun t ht ↦ fptSurvival_clockTimeChange_driftedBmImpliedClock hfilt
      continuous_gluedWienerProcess gluedWienerProcess_zero hG (by norm_num) (by norm_num) ht⟩

end Witness

end Papers.arxiv_2609_12666
