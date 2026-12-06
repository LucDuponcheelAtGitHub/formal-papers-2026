module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Dimensional Multiplicative-Noise Arctic Energy-Balance Model

This module formalizes Section 1 (`\label{sec: one}`) of Del Sarto, Flandoli, and Lenzi
(`arXiv:2603.01617v1`):

1. **Radiative balance & Sellers co-albedo (`\label{eq: piecewise co-albedo}`)**: Budyko outgoing
   longwave radiation `ℛ_e(T) = r₀ + r₁ T`, greenhouse-forced absorbed radiation
   `ℛ_a(T, Q, λ) = Q β(T) + λ`, Sellers continuous piecewise-linear co-albedo `β(T)`, its
   derivative `β'(T)`, continuity, monotonicity, bounds, and local affine linearisation
   (`\label{eq: linearisation co-albedo}`).
2. **Fast–slow OU insolation reduction (`\label{lemma: approssimazione per tau piccolo Q}`)**:
   the explicit mild Ornstein–Uhlenbeck fast insolation process `X_t^τ`, its centred rescaled
   time integral `W_t^τ`, the stochastic Fubini identity, the quantitative `L²(P)` error bound, and
   `L²` convergence `E|W_t^τ - W_t|² → 0` as `τ → 0⁺`.
3. **Linearised 0D anomaly SDE, stationary variance (Proposition 1.3,
   `\label{prop: stationary variance}`), and variance amplification (Proposition 1.4,
   `\label{prop: variance derivative}`)**: mean and second-moment ODEs
   for `dY_t = -b^λ Y_t dt + √τ (σ_0^λ + σ_1^λ Y_t) dW_t`, the stationary variance formula
   `Var_∞(λ) = τ (σ_0^λ)² / (2 b^λ - τ (σ_1^λ)²)`, strict positivity `Var_∞'(λ) > 0` in the
   ice-sensitive regime `T^{*,λ} ∈ (T_l, T_u)` (with zero derivative on the cold/warm plateaus),
   and joint non-vacuity in the Arctic Sellers parameter regime.

## Main declarations

* `Papers.arxiv_2603_01617.emittedRadiation`, `Papers.arxiv_2603_01617.absorbedRadiation`,
  `Papers.arxiv_2603_01617.coAlbedoSlope`, `Papers.arxiv_2603_01617.coAlbedo`,
  `Papers.arxiv_2603_01617.coAlbedoDeriv`, `Papers.arxiv_2603_01617.continuous_coAlbedo`,
  `Papers.arxiv_2603_01617.monotone_coAlbedo`,
  `Papers.arxiv_2603_01617.coAlbedo_eq_linear_of_mem_Ioo`
* `Papers.arxiv_2603_01617.fastInsolationOU`,
  `Papers.arxiv_2603_01617.integratedFastFluctuation`,
  `Papers.arxiv_2603_01617.integratedFastFluctuation_sub_ae_eq`,
  `Papers.arxiv_2603_01617.integral_sq_integratedFastFluctuation_sub_le`,
  `Papers.arxiv_2603_01617.tendsto_integral_sq_integratedFastFluctuation_sub`
* `Papers.arxiv_2603_01617.IsEquilibriumTemp`,
  `Papers.arxiv_2603_01617.linearDriftRate`, `Papers.arxiv_2603_01617.linearNoiseConst`,
  `Papers.arxiv_2603_01617.linearNoiseSlope`,
  `Papers.arxiv_2603_01617.IsZeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.integral_zeroDimAnomaly_eq`,
  `Papers.arxiv_2603_01617.integral_sq_zeroDimAnomaly_eq_of_init_zero`,
  `Papers.arxiv_2603_01617.tendsto_integral_sq_zeroDimAnomaly`,
  `Papers.arxiv_2603_01617.zeroDimStationaryVar`,
  `Papers.arxiv_2603_01617.iceSensitiveEquilibriumTemp`,
  `Papers.arxiv_2603_01617.hasDerivAt_zeroDimStationaryVar_comp_equilibrium`,
  `Papers.arxiv_2603_01617.zeroDimStationaryVar_deriv_pos`,
  `Papers.arxiv_2603_01617.exists_nontrivial_zeroDimStationaryVar_deriv_pos`

## Source correspondence

* `main8.tex` (`arXiv:2603.01617v1`, Section 1):
  `\label{eq: piecewise co-albedo}`, `\label{eq: fast-slow system}`,
  Lemma 1.1 (`\label{lemma: approssimazione per tau piccolo Q}`),
  `\label{eq: equation equilibrium temperature}`, `\label{eq: linearisation co-albedo}`,
  `\label{eq: linear EBM}`, Proposition 1.3 (`\label{prop: stationary variance}`),
  Proposition 1.4 (`\label{prop: variance derivative}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_01617

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Radiation balance and Sellers piecewise-linear co-albedo -/

/-- Classical Budyko linear outgoing longwave radiation `ℛ_e(T) = r₀ + r₁ T`. -/
@[expose] def emittedRadiation (r₀ r₁ T : ℝ) : ℝ := r₀ + r₁ * T

/-- Absorbed shortwave and greenhouse-forced radiation `ℛ_a(T, Q, λ) = Q β(T) + λ`. -/
@[expose] def absorbedRadiation (Q lam βval : ℝ) : ℝ := Q * βval + lam

/-- Slope `(βmax - βmin) / (Tu - Tl)` of the Sellers piecewise-linear co-albedo on `(Tl, Tu)`. -/
@[expose] def coAlbedoSlope (βmin βmax Tl Tu : ℝ) : ℝ := (βmax - βmin) / (Tu - Tl)

/-- Sellers continuous piecewise-linear co-albedo `β(T)` transitioning from the ice-covered
value `βmin` (`T ≤ Tl`) to the ice-free value `βmax` (`T ≥ Tu`). -/
@[expose] def coAlbedo (βmin βmax Tl Tu T : ℝ) : ℝ :=
  if T ≤ Tl then βmin
  else if T < Tu then βmin + coAlbedoSlope βmin βmax Tl Tu * (T - Tl)
  else βmax

/-- Derivative `β'(T)` of the Sellers co-albedo, equal to `coAlbedoSlope βmin βmax Tl Tu` on
`(Tl, Tu)` and `0` outside `(Tl, Tu)`. -/
@[expose] def coAlbedoDeriv (βmin βmax Tl Tu T : ℝ) : ℝ :=
  if Tl < T ∧ T < Tu then coAlbedoSlope βmin βmax Tl Tu else 0

/-- Definitional unfolding for `emittedRadiation`. -/
theorem emittedRadiation_def (r₀ r₁ T : ℝ) : emittedRadiation r₀ r₁ T = r₀ + r₁ * T := rfl

/-- Definitional unfolding for `absorbedRadiation`. -/
theorem absorbedRadiation_def (Q lam βval : ℝ) :
    absorbedRadiation Q lam βval = Q * βval + lam := rfl

/-- Definitional unfolding for `coAlbedoSlope`. -/
theorem coAlbedoSlope_def (βmin βmax Tl Tu : ℝ) :
    coAlbedoSlope βmin βmax Tl Tu = (βmax - βmin) / (Tu - Tl) := rfl

/-- Definitional unfolding for `coAlbedo`. -/
theorem coAlbedo_def (βmin βmax Tl Tu T : ℝ) :
    coAlbedo βmin βmax Tl Tu T =
      if T ≤ Tl then βmin
      else if T < Tu then βmin + coAlbedoSlope βmin βmax Tl Tu * (T - Tl)
      else βmax := rfl

/-- Definitional unfolding for `coAlbedoDeriv`. -/
theorem coAlbedoDeriv_def (βmin βmax Tl Tu T : ℝ) :
    coAlbedoDeriv βmin βmax Tl Tu T =
      if Tl < T ∧ T < Tu then coAlbedoSlope βmin βmax Tl Tu else 0 := rfl

@[simp]
theorem coAlbedo_of_le {βmin βmax Tl Tu T : ℝ} (hT : T ≤ Tl) :
    coAlbedo βmin βmax Tl Tu T = βmin := ite_eq_left hT

@[simp]
theorem coAlbedo_of_mem_Ioo {βmin βmax Tl Tu T : ℝ} (hTl : Tl < T) (hTu : T < Tu) :
    coAlbedo βmin βmax Tl Tu T = βmin + coAlbedoSlope βmin βmax Tl Tu * (T - Tl) := by
  rw [coAlbedo_def, ite_eq_right (not_le.mpr hTl), ite_eq_left hTu]

@[simp]
theorem coAlbedo_of_ge {βmin βmax Tl Tu T : ℝ} (hTlTu : Tl < Tu) (hT : Tu ≤ T) :
    coAlbedo βmin βmax Tl Tu T = βmax := by
  rw [coAlbedo_def, ite_eq_right (not_le.mpr (hTlTu.trans_le hT)), ite_eq_right (not_lt.mpr hT)]

@[simp]
theorem coAlbedoDeriv_of_mem_Ioo {βmin βmax Tl Tu T : ℝ} (hTl : Tl < T) (hTu : T < Tu) :
    coAlbedoDeriv βmin βmax Tl Tu T = coAlbedoSlope βmin βmax Tl Tu :=
  ite_eq_left ⟨hTl, hTu⟩

@[simp]
theorem coAlbedoDeriv_of_lt {βmin βmax Tl Tu T : ℝ} (hT : T < Tl) :
    coAlbedoDeriv βmin βmax Tl Tu T = 0 :=
  ite_eq_right fun h ↦ hT.not_gt h.1

@[simp]
theorem coAlbedoDeriv_of_gt {βmin βmax Tl Tu T : ℝ} (hT : Tu < T) :
    coAlbedoDeriv βmin βmax Tl Tu T = 0 :=
  ite_eq_right fun h ↦ hT.not_gt h.2

/-- Strict positivity of `coAlbedoSlope` when `βmin < βmax` and `Tl < Tu`. -/
theorem coAlbedoSlope_pos {βmin βmax Tl Tu : ℝ} (hβ : βmin < βmax) (hT : Tl < Tu) :
    0 < coAlbedoSlope βmin βmax Tl Tu :=
  div_pos (sub_pos.mpr hβ) (sub_pos.mpr hT)

/-- Nonnegativity of `coAlbedoSlope` when `βmin ≤ βmax` and `Tl < Tu`. -/
theorem coAlbedoSlope_nonneg {βmin βmax Tl Tu : ℝ} (hβ : βmin ≤ βmax) (hT : Tl < Tu) :
    0 ≤ coAlbedoSlope βmin βmax Tl Tu :=
  div_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hT.le)

private theorem coAlbedo_eq_clamp {βmin βmax Tl Tu T : ℝ} (hT : Tl < Tu) :
    coAlbedo βmin βmax Tl Tu T =
      βmin + coAlbedoSlope βmin βmax Tl Tu * (max Tl (min Tu T) - Tl) := by
  by_cases h1 : T ≤ Tl
  · rw [coAlbedo_of_le h1, min_eq_right (h1.trans hT.le), max_eq_left h1, sub_self, mul_zero,
      add_zero]
  · push Not at h1
    by_cases h2 : T < Tu
    · rw [coAlbedo_of_mem_Ioo h1 h2, min_eq_right h2.le, max_eq_right h1.le]
    · push Not at h2
      have hne : Tu - Tl ≠ 0 := (sub_pos.mpr hT).ne'
      rw [coAlbedo_of_ge hT h2, min_eq_left h2, max_eq_right hT.le, coAlbedoSlope_def]
      field_simp [hne]; ring

/-- Continuity of the Sellers piecewise-linear co-albedo (`Tl < Tu`). -/
theorem continuous_coAlbedo {βmin βmax Tl Tu : ℝ} (hT : Tl < Tu) :
    Continuous (coAlbedo βmin βmax Tl Tu) := by
  rw [show coAlbedo βmin βmax Tl Tu = fun T ↦
      βmin + coAlbedoSlope βmin βmax Tl Tu * (max Tl (min Tu T) - Tl) from
    funext fun T ↦ coAlbedo_eq_clamp hT]
  exact continuous_const.add (continuous_const.mul
    ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const))

/-- Monotonicity of the Sellers co-albedo (`βmin ≤ βmax` and `Tl < Tu`). -/
theorem monotone_coAlbedo {βmin βmax Tl Tu : ℝ} (hβ : βmin ≤ βmax) (hT : Tl < Tu) :
    Monotone (coAlbedo βmin βmax Tl Tu) := by
  intro T₁ T₂ h12
  rw [coAlbedo_eq_clamp hT, coAlbedo_eq_clamp hT]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (max_le_max_left Tl (min_le_min_left Tu h12)) Tl)
    (coAlbedoSlope_nonneg hβ hT)) βmin

/-- Range bound `β(T) ∈ [βmin, βmax]` when `βmin ≤ βmax` and `Tl < Tu`. -/
theorem coAlbedo_mem_Icc {βmin βmax Tl Tu T : ℝ} (hβ : βmin ≤ βmax) (hT : Tl < Tu) :
    coAlbedo βmin βmax Tl Tu T ∈ Set.Icc βmin βmax := by
  refine ⟨?_, ?_⟩
  · rw [coAlbedo_eq_clamp hT]
    exact le_add_of_nonneg_right (mul_nonneg (coAlbedoSlope_nonneg hβ hT)
      (sub_nonneg.mpr (le_max_left Tl _)))
  · rw [coAlbedo_eq_clamp hT]
    have hle : max Tl (min Tu T) - Tl ≤ Tu - Tl :=
      sub_le_sub_right (max_le hT.le (min_le_left Tu T)) Tl
    have hne : Tu - Tl ≠ 0 := (sub_pos.mpr hT).ne'
    calc βmin + coAlbedoSlope βmin βmax Tl Tu * (max Tl (min Tu T) - Tl)
        ≤ βmin + coAlbedoSlope βmin βmax Tl Tu * (Tu - Tl) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hle (coAlbedoSlope_nonneg hβ hT)) βmin
      _ = βmax := by rw [coAlbedoSlope_def]; field_simp [hne]; ring

/-- Strict positivity of `coAlbedo` when `0 < βmin`, `βmin ≤ βmax`, and `Tl < Tu`. -/
theorem coAlbedo_pos {βmin βmax Tl Tu T : ℝ} (hβ₀ : 0 < βmin) (hβ : βmin ≤ βmax) (hT : Tl < Tu) :
    0 < coAlbedo βmin βmax Tl Tu T :=
  hβ₀.trans_le (coAlbedo_mem_Icc hβ hT).1

/-- Derivative of `coAlbedo` at an interior transition temperature `T ∈ (Tl, Tu)`. -/
theorem hasDerivAt_coAlbedo_of_mem_Ioo {βmin βmax Tl Tu T : ℝ} (hTl : Tl < T) (hTu : T < Tu) :
    HasDerivAt (coAlbedo βmin βmax Tl Tu) (coAlbedoDeriv βmin βmax Tl Tu T) T := by
  rw [coAlbedoDeriv_of_mem_Ioo hTl hTu]
  have hd : HasDerivAt (fun x ↦ βmin + coAlbedoSlope βmin βmax Tl Tu * (x - Tl))
      (coAlbedoSlope βmin βmax Tl Tu) T := by
    simpa using ((hasDerivAt_id T).sub_const Tl).const_mul (coAlbedoSlope βmin βmax Tl Tu)
      |>.const_add βmin
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hTl hTu] with x hx
  exact coAlbedo_of_mem_Ioo hx.1 hx.2

/-- Derivative of `coAlbedo` on the cold ice-covered plateau `T < Tl`. -/
theorem hasDerivAt_coAlbedo_of_lt {βmin βmax Tl Tu T : ℝ} (hT : T < Tl) :
    HasDerivAt (coAlbedo βmin βmax Tl Tu) (coAlbedoDeriv βmin βmax Tl Tu T) T := by
  rw [coAlbedoDeriv_of_lt hT]
  refine (hasDerivAt_const T βmin).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hT] with x hx
  exact coAlbedo_of_le hx.le

/-- Derivative of `coAlbedo` on the warm ice-free plateau `Tu < T`. -/
theorem hasDerivAt_coAlbedo_of_gt {βmin βmax Tl Tu T : ℝ} (hTlTu : Tl < Tu) (hT : Tu < T) :
    HasDerivAt (coAlbedo βmin βmax Tl Tu) (coAlbedoDeriv βmin βmax Tl Tu T) T := by
  rw [coAlbedoDeriv_of_gt hT]
  refine (hasDerivAt_const T βmax).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with x hx
  exact coAlbedo_of_ge hTlTu hx.le

/-- Exact affine representation `β(T) = β(T^*) + β'(T^*)(T - T^*)` on `(Tl, Tu)`
(`main8.tex:1006`, `\label{eq: linearisation co-albedo}`). -/
theorem coAlbedo_eq_linear_of_mem_Ioo {βmin βmax Tl Tu T Tstar : ℝ}
    (hT : T ∈ Set.Ioo Tl Tu) (hTstar : Tstar ∈ Set.Ioo Tl Tu) :
    coAlbedo βmin βmax Tl Tu T =
      coAlbedo βmin βmax Tl Tu Tstar + coAlbedoDeriv βmin βmax Tl Tu Tstar * (T - Tstar) := by
  rw [coAlbedo_of_mem_Ioo hT.1 hT.2, coAlbedo_of_mem_Ioo hTstar.1 hTstar.2,
    coAlbedoDeriv_of_mem_Ioo hTstar.1 hTstar.2]
  ring

/-! ### 2. Fast–slow OU insolation model and `L²` small-`τ` limit -/

private lemma brownianIntegrable_of_continuous_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    BrownianIntegrable ℱ P (fun r (_ : Ω) ↦ h r) := by
  have ha : StronglyAdapted ℱ (fun r (_ : Ω) ↦ h r) := fun _ ↦ stronglyMeasurable_const
  have hpred : IsStronglyPredictable ℱ (fun r (_ : Ω) ↦ h r) :=
    ha.isStronglyPredictable_of_continuous (fun _ ↦ hh)
  refine ⟨hpred, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hh.continuousOn
  have hfin : IsFiniteMeasure ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ⟨by rw [NNReal.comap_volume_restrict_Ioc_univ]; exact ENNReal.coe_lt_top⟩
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (max C 0) ?_
  have hae : ∀ᵐ u ∂((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)), u ≤ T := by
    rw [NNReal.comap_volume_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with ⟨u, _⟩ hu
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  exact (hC u ⟨zero_le, hu⟩).trans (le_max_left C 0)

/-- Explicit mild Ornstein–Uhlenbeck fast insolation process
`X_t^τ = (x₀ - Q) exp(-t/τ) + Q + (1 / √τ) exp(-t/τ) ∫₀^t exp(r/τ) dW_r`
(`main8.tex:917`, `\label{eq: fast-slow system}`). -/
def fastInsolationOU {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (Q x₀ τ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (x₀ - Q) * Real.exp (-(t : ℝ) / τ) + Q +
    (1 / Real.sqrt τ) * Real.exp (-(t : ℝ) / τ) *
      hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp ((r : ℝ) / τ)) t ω

/-- Centred, rescaled integrated fast insolation fluctuation
`W_t^τ = (1 / √τ) ∫₀^t (X_s^τ - Q) ds` (`main8.tex:948`). -/
def integratedFastFluctuation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (Q x₀ τ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 / Real.sqrt τ) *
    ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (fastInsolationOU hW Q x₀ τ s.toNNReal ω - Q)

/-- Almost-sure equivalence between `fastInsolationOU` and the `exp(-(t - r)/τ)` kernel form
(`main8.tex:917`). -/
theorem fastInsolationOU_ae_eq_kernel {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (Q x₀ τ : ℝ) (t : ℝ≥0) :
    fastInsolationOU hW Q x₀ τ t =ᵐ[P] fun ω ↦
      (x₀ - Q) * Real.exp (-(t : ℝ) / τ) + Q +
        (1 / Real.sqrt τ) *
          hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ)) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH : BrownianIntegrable ℱ P (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp ((r : ℝ) / τ)) :=
    brownianIntegrable_of_continuous_det
      (Real.continuous_exp.comp (NNReal.continuous_coe.div_const τ))
  have hmul := (hW.itoIntegral_const_mul_indist hc hH (Real.exp (-(t : ℝ) / τ))).ae_eq_eval t
  have hkern : (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (-(t : ℝ) / τ) * Real.exp ((r : ℝ) / τ)) =
      fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ) := by
    ext r _; rw [← Real.exp_add]; congr 1; ring
  rw [hkern] at hmul
  filter_upwards [hmul] with ω hω
  dsimp only [fastInsolationOU]
  have hω' : hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ)) t ω =
      Real.exp (-(t : ℝ) / τ) *
        hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp ((r : ℝ) / τ)) t ω := hω
  rw [hω']; ring

private lemma integral_Ioc_exp_neg_div {a b τ : ℝ} (hab : a ≤ b) (hτ : 0 < τ) :
    ∫ s in Set.Ioc a b, Real.exp (-s / τ) = τ * (Real.exp (-a / τ) - Real.exp (-b / τ)) := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ -τ * Real.exp (-s / τ)) (Real.exp (-x / τ)) x := by
    intro x _
    have h1 : HasDerivAt (fun s ↦ -s / τ) ((-1) / τ) x :=
      (hasDerivAt_id x).neg.div_const τ
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s / τ)) (((-1) / τ) * Real.exp (-x / τ)) x := by
      refine ((Real.hasDerivAt_exp (-x / τ)).scomp x h1).congr_deriv ?_
      simp only [smul_eq_mul]
    refine (h2.const_mul (-τ)).congr_deriv ?_
    field_simp [hτ_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s / τ)).intervalIntegrable a b)]
  ring

private lemma integral_Ioc_exp_neg_sub_sq {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) :
    ∫ s in Set.Ioc (0 : ℝ) t, (Real.exp (-(t - s) / τ)) ^ 2 =
      (τ / 2) * (1 - Real.exp (-2 * t / τ)) := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun s ↦ (τ / 2) * Real.exp (-2 * (t - s) / τ))
        ((Real.exp (-(t - x) / τ)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun s ↦ -2 * (t - s) / τ) (2 / τ) x := by
      simpa using (((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-2)).div_const τ
    have h2 : HasDerivAt (fun s ↦ Real.exp (-2 * (t - s) / τ))
        ((2 / τ) * Real.exp (-2 * (t - x) / τ)) x := by
      refine ((Real.hasDerivAt_exp (-2 * (t - x) / τ)).scomp x h1).congr_deriv ?_
      simp only [smul_eq_mul]
    refine (h2.const_mul (τ / 2)).congr_deriv ?_
    have hexp_eq : Real.exp (-(t - x) / τ + -(t - x) / τ) = Real.exp (-2 * (t - x) / τ) := by
      congr 1; ring
    rw [sq, ← Real.exp_add, hexp_eq]
    field_simp [hτ_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ (Real.exp (-(t - s) / τ)) ^ 2).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero, sub_zero]
  ring

/-- Stochastic Fubini representation of `W_t^τ - W_t` (`main8.tex:937`). -/
theorem integratedFastFluctuation_sub_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (Q x₀ τ : ℝ) (hτ : 0 < τ) (t : ℝ≥0) :
    (fun ω ↦ integratedFastFluctuation hW Q x₀ τ t ω - W t ω) =ᵐ[P] fun ω ↦
      Real.sqrt τ * (1 - Real.exp (-(t : ℝ) / τ)) * (x₀ - Q) -
        hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ)) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  let H : ℝ≥0 → Ω → ℝ := fun r _ ↦ Real.exp ((r : ℝ) / τ)
  let K : ℝ≥0 → Ω → ℝ := fun r _ ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ)
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral H
  let w : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(s : ℝ) / τ)
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_of_continuous_det
    (Real.continuous_exp.comp (NNReal.continuous_coe.div_const τ))
  have hK : BrownianIntegrable ℱ P K := brownianIntegrable_of_continuous_det
    (Real.continuous_exp.comp ((continuous_const.sub NNReal.continuous_coe).neg.div_const τ))
  have h1 : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_of_continuous_det continuous_const
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (NNReal.continuous_coe.neg.div_const τ)
  have hw_bdd : ∃ C, ∀ s ∈ Ioc (0 : ℝ≥0) t, |w s| ≤ C :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hw_cont.continuousOn
      |>.imp fun C hC s hs ↦ hC s (Ioc_subset_Icc_self hs)
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hc hH (zero_le : (0 : ℝ≥0) ≤ t)
    hw_cont.aestronglyMeasurable hw_bdd
  let tailH : ℝ≥0 → Ω → ℝ := fun u ω ↦
    (if u ∈ Ioc (0 : ℝ≥0) t then ∫ s in Ioc u t, w s ∂nnvolume else 0) * H u ω
  let stopK : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t then τ * (1 - K u ω) else 0
  have hint_Ioc : ∀ u : ℝ≥0, u ≤ t → ∫ s in Ioc u t, w s ∂nnvolume =
      τ * (Real.exp (-(u : ℝ) / τ) - Real.exp (-(t : ℝ) / τ)) := by
    intro u hut
    have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hmap := he.setIntegral_map (μ := nnvolume) (fun s : ℝ ↦ Real.exp (-s / τ)) (Ioc u t)
    have hpre : NNReal.toReal ⁻¹' Ioc (u : ℝ) (t : ℝ) = Ioc u t := by ext x; simp
    have hsub : Ioc (u : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) :=
      fun s hs ↦ (NNReal.coe_nonneg u).trans hs.1.le
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub, hpre] at hmap
    change ∫ s in Ioc u t, Real.exp (-(s : ℝ) / τ) ∂nnvolume = _
    rw [← hmap, integral_Ioc_exp_neg_div (NNReal.coe_le_coe.mpr hut) hτ]
  have htail_eq : ∀ T : ℝ≥0,
      Function.uncurry tailH =ᵐ[(timeMeasure T).prod P] Function.uncurry stopK := by
    intro T
    have hnull0 : ((timeMeasure T).prod P) (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull0] with ⟨u, ω⟩ hu0
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hu0 ⟨h0, trivial⟩
    simp only [Function.uncurry_apply_pair, tailH, stopK, H, K]
    by_cases hut : u ≤ t
    · rw [ite_eq_left ⟨hu_pos, hut⟩, ite_eq_left hut, hint_Ioc u hut, mul_assoc, sub_mul,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring_nf; rw [Real.exp_zero]
    · rw [ite_eq_right fun h ↦ hut h.2, ite_eq_right hut, zero_mul]
  have htail_pred : IsStronglyPredictable ℱ tailH := by
    have htail_fn : Function.uncurry tailH = fun p : ℝ≥0 × Ω ↦
        (if p.1 ∈ Ioc (0 : ℝ≥0) t then
          τ * (Real.exp (-(p.1 : ℝ) / τ) - Real.exp (-(t : ℝ) / τ)) else 0) * H p.1 p.2 := by
      ext ⟨u, ω⟩
      simp only [Function.uncurry_apply_pair, tailH]
      by_cases hu : u ∈ Ioc (0 : ℝ≥0) t
      · rw [ite_eq_left hu, ite_eq_left hu, hint_Ioc u hu.2]
      · rw [ite_eq_right hu, ite_eq_right hu]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry tailH)
    rw [htail_fn]
    have hm1 : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        if p.1 ∈ Ioc (0 : ℝ≥0) t then
          τ * (Real.exp (-(p.1 : ℝ) / τ) - Real.exp (-(t : ℝ) / τ)) else 0) :=
      (Measurable.ite measurableSet_Ioc
        (by fun_prop : Continuous fun u : ℝ≥0 ↦
          τ * (Real.exp (-(u : ℝ) / τ) - Real.exp (-(t : ℝ) / τ))).measurable
        measurable_const).comp ℱ.measurable_fst_predictable
    exact hm1.stronglyMeasurable.mul hH.isStronglyPredictable
  have h1K_bi : BrownianIntegrable ℱ P (fun u ω ↦ τ * (1 - K u ω)) :=
    (h1.sub hK).const_mul τ
  have hdet_int : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (x₀ - Q) * Real.exp (-s / τ) =
      (x₀ - Q) * (τ * (1 - Real.exp (-(t : ℝ) / τ))) := by
    rw [integral_const_mul, integral_Ioc_exp_neg_div t.coe_nonneg hτ, neg_zero, zero_div,
      Real.exp_zero]
  filter_upwards [hfub,
    (hW.itoIntegral_congr_indist hc (h1K_bi.ite_le_const t) htail_pred
      fun T ↦ (htail_eq T).symm).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc h1K_bi t).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hc (h1.sub hK) τ).ae_eq_eval t,
    (hW.itoIntegral_sub_indist hc h1 hK).ae_eq_eval t,
    (hW.itoIntegral_one_indist hc).ae_eq_eval t,
    hW.itoIntegral_zero_ae_eq hc hH, hW.ae_continuous_itoIntegral hc hH]
    with ω hfubω hcongr hstopω hmulω hsubω h1ω hM0 hcM
  have hfub' : ∫ s in Ioc (0 : ℝ≥0) t, w s * (M s ω - M 0 ω) ∂nnvolume =
      hW.itoIntegral tailH t ω := hfubω
  have hcongr' : hW.itoIntegral tailH t ω = hW.itoIntegral stopK t ω := hcongr.symm
  have hstop' : hW.itoIntegral stopK t ω =
      hW.itoIntegral (fun u ω' ↦ τ * (1 - K u ω')) t ω := by
    simpa only [min_eq_right (le_refl t)] using hstopω
  have hmul' : hW.itoIntegral (fun u ω' ↦ τ * (1 - K u ω')) t ω =
      τ * hW.itoIntegral (1 - K) t ω := hmulω
  have hsub' : hW.itoIntegral (1 - K) t ω = hW.itoIntegral 1 t ω - hW.itoIntegral K t ω := hsubω
  have h1' : hW.itoIntegral 1 t ω = W t ω := h1ω
  have hM0' : M 0 ω = 0 := hM0
  have hint_split : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      (fastInsolationOU hW Q x₀ τ s.toNNReal ω - Q) =
      (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (x₀ - Q) * Real.exp (-s / τ)) +
        (1 / Real.sqrt τ) * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω) := by
    have hcongr_fn : Set.EqOn
        (fun s : ℝ ↦ fastInsolationOU hW Q x₀ τ s.toNNReal ω - Q)
        (fun s : ℝ ↦ (x₀ - Q) * Real.exp (-s / τ) +
          (1 / Real.sqrt τ) * (Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω)))
        (Set.Ioc (0 : ℝ) (t : ℝ)) := by
      intro s hs
      rw [hM0']
      dsimp only [fastInsolationOU, M, H]
      rw [Real.coe_toNNReal s hs.1.le]; ring
    have hi1 : IntegrableOn (fun s : ℝ ↦ (x₀ - Q) * Real.exp (-s / τ))
        (Set.Ioc (0 : ℝ) (t : ℝ)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ (x₀ - Q) * Real.exp (-s / τ)).integrableOn_Ioc
    have hi2 : IntegrableOn
        (fun s : ℝ ↦ (1 / Real.sqrt τ) * (Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω)))
        (Set.Ioc (0 : ℝ) (t : ℝ)) := by
      have hcont : Continuous
          (fun s : ℝ ↦ (1 / Real.sqrt τ) * (Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω))) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_neg.div_const τ)).mul
          ((hcM.comp continuous_real_toNNReal).sub continuous_const))
      exact hcont.integrableOn_Ioc
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_fn,
      integral_add (f := fun s : ℝ ↦ (x₀ - Q) * Real.exp (-s / τ))
        (g := fun s : ℝ ↦ (1 / Real.sqrt τ) * (Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω)))
        hi1 hi2,
      integral_const_mul, integral_const_mul]
  have hnn_eq : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-s / τ) * (M s.toNNReal ω - M 0 ω) =
      ∫ s in Ioc (0 : ℝ≥0) t, w s * (M s ω - M 0 ω) ∂nnvolume := by
    rw [nnvolume_def, ← timeMeasure_def, integral_timeMeasure_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [w]; rw [Real.coe_toNNReal s hs.1.le]
  dsimp only [integratedFastFluctuation]
  rw [hint_split, hdet_int, hnn_eq, hfub', hcongr', hstop', hmul', hsub', h1']
  have hsq1 : (1 / Real.sqrt τ) * ((x₀ - Q) * (τ * (1 - Real.exp (-(t : ℝ) / τ)))) =
      Real.sqrt τ * (1 - Real.exp (-(t : ℝ) / τ)) * (x₀ - Q) := by
    have hτ_sq : τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
    calc (1 / Real.sqrt τ) * ((x₀ - Q) * (τ * (1 - Real.exp (-(t : ℝ) / τ))))
        = (1 / Real.sqrt τ) * ((x₀ - Q) *
            ((Real.sqrt τ * Real.sqrt τ) * (1 - Real.exp (-(t : ℝ) / τ)))) := by rw [← hτ_sq]
      _ = Real.sqrt τ * (1 - Real.exp (-(t : ℝ) / τ)) * (x₀ - Q) := by field_simp [hsq_ne]
  have hsq2 : (1 / Real.sqrt τ) * ((1 / Real.sqrt τ) * (τ * (W t ω - hW.itoIntegral K t ω))) =
      W t ω - hW.itoIntegral K t ω := by
    have hτ_sq : τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
    calc (1 / Real.sqrt τ) * ((1 / Real.sqrt τ) * (τ * (W t ω - hW.itoIntegral K t ω)))
        = (1 / Real.sqrt τ) * ((1 / Real.sqrt τ) *
            ((Real.sqrt τ * Real.sqrt τ) * (W t ω - hW.itoIntegral K t ω))) := by rw [← hτ_sq]
      _ = W t ω - hW.itoIntegral K t ω := by field_simp [hsq_ne]
  rw [mul_add, hsq1, hsq2]
  dsimp only [K]; ring

/-- Quantitative `L²(P)` error bound for the small-`τ` fast–slow OU approximation
(`main8.tex:940`). -/
theorem integral_sq_integratedFastFluctuation_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (Q x₀ τ : ℝ) (hτ : 0 < τ) (t : ℝ≥0) :
    ∫ ω, (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2 ∂P ≤
      2 * τ * (1 - Real.exp (-(t : ℝ) / τ)) ^ 2 * (x₀ - Q) ^ 2 +
        τ * (1 - Real.exp (-2 * (t : ℝ) / τ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := Real.sqrt τ * (1 - Real.exp (-(t : ℝ) / τ)) * (x₀ - Q)
  let k : ℝ≥0 → ℝ := fun r ↦ Real.exp (-((t : ℝ) - (r : ℝ)) / τ)
  let K : ℝ≥0 → Ω → ℝ := fun r _ ↦ k r
  let Z : Ω → ℝ := hW.itoIntegral K t
  have hK : BrownianIntegrable ℱ P K := brownianIntegrable_of_continuous_det
    (Real.continuous_exp.comp ((continuous_const.sub NNReal.continuous_coe).neg.div_const τ))
  have hZ_lp : MemLp Z 2 P := hW.memLp_itoIntegral hc hK t
  have hae : (fun ω ↦ (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2) =ᵐ[P]
      fun ω ↦ (c - Z ω) ^ 2 :=
    (integratedFastFluctuation_sub_ae_eq hW hc Q x₀ τ hτ t).mono fun _ hω ↦ by
      dsimp only at hω
      dsimp only [c, Z, K, k]
      rw [hω]
  have hdom : Integrable (fun ω ↦ 2 * c ^ 2 + 2 * Z ω ^ 2) P :=
    (integrable_const (2 * c ^ 2)).add (hZ_lp.integrable_sq.const_mul 2)
  have hlhs_int : Integrable (fun ω ↦ (c - Z ω) ^ 2) P :=
    hdom.mono (((memLp_const c).sub hZ_lp).integrable_sq).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 + 2 * Z ω ^ 2)]
        nlinarith [sq_nonneg (c + Z ω)])
  have hle1 : ∫ ω, (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2 ∂P ≤
      2 * c ^ 2 + 2 * ∫ ω, Z ω ^ 2 ∂P := by
    rw [integral_congr_ae hae]
    calc ∫ ω, (c - Z ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * c ^ 2 + 2 * Z ω ^ 2) ∂P :=
          integral_mono hlhs_int hdom fun ω ↦ by nlinarith [sq_nonneg (c + Z ω)]
      _ = 2 * c ^ 2 + 2 * ∫ ω, Z ω ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hZ_lp.integrable_sq.const_mul 2),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hiso : ∫ ω, Z ω ^ 2 ∂P = (τ / 2) * (1 - Real.exp (-2 * (t : ℝ) / τ)) := by
    rw [hW.integral_sq_itoIntegral hc hK t]
    have hprod : ∫ p, (K p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
        ∫ s, (k s) ^ 2 ∂(timeMeasure t) := by
      rw [MeasureTheory.integral_prod (fun p : ℝ≥0 × Ω ↦ (K p.1 p.2) ^ 2)
        ((hK.memLp_timeMeasure t).integrable_sq)]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      change ∫ _ : Ω, (k s) ^ 2 ∂P = (k s) ^ 2
      rw [integral_const, probReal_univ, one_smul]
    rw [hprod, integral_timeMeasure_eq_setIntegral]
    have hcongr_s : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (k s.toNNReal) ^ 2 =
        ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (Real.exp (-((t : ℝ) - s) / τ)) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [k]; rw [Real.coe_toNNReal s hs.1.le]
    rw [hcongr_s, integral_Ioc_exp_neg_sub_sq t.coe_nonneg hτ]
  have hc_sq : 2 * c ^ 2 = 2 * τ * (1 - Real.exp (-(t : ℝ) / τ)) ^ 2 * (x₀ - Q) ^ 2 := by
    dsimp only [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
  calc ∫ ω, (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2 ∂P
      ≤ 2 * c ^ 2 + 2 * ∫ ω, Z ω ^ 2 ∂P := hle1
    _ = 2 * τ * (1 - Real.exp (-(t : ℝ) / τ)) ^ 2 * (x₀ - Q) ^ 2 +
          τ * (1 - Real.exp (-2 * (t : ℝ) / τ)) := by rw [hc_sq, hiso]; ring

/-- **Lemma 1.1 (`main8.tex:904`, `\label{lemma: approssimazione per tau piccolo Q}`):**
For every `t : ℝ≥0`, the integrated fast insolation fluctuation `W_t^τ` converges in `L²(P)` to
`W_t` as `τ → 0⁺`. -/
theorem tendsto_integral_sq_integratedFastFluctuation_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (Q x₀ : ℝ) (t : ℝ≥0) :
    Filter.Tendsto
      (fun τ : ℝ ↦ ∫ ω, (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper : Filter.Tendsto (fun τ : ℝ ↦ τ * (2 * (x₀ - Q) ^ 2 + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun τ : ℝ ↦ τ * (2 * (x₀ - Q) ^ 2 + 1)) :=
      continuous_id.mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have h1 : 1 - Real.exp (-(t : ℝ) / τ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hle : -(t : ℝ) / τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) hτ.le
      exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hle),
        sub_le_self 1 (Real.exp_pos _).le⟩
    have h2 : 1 - Real.exp (-2 * (t : ℝ) / τ) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    have hsq1 : (1 - Real.exp (-(t : ℝ) / τ)) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
    calc ∫ ω, (integratedFastFluctuation hW Q x₀ τ t ω - W t ω) ^ 2 ∂P
        ≤ 2 * τ * (1 - Real.exp (-(t : ℝ) / τ)) ^ 2 * (x₀ - Q) ^ 2 +
            τ * (1 - Real.exp (-2 * (t : ℝ) / τ)) :=
          integral_sq_integratedFastFluctuation_sub_le hW hc Q x₀ τ hτ t
      _ ≤ 2 * τ * 1 * (x₀ - Q) ^ 2 + τ * 1 := by
          gcongr
      _ = τ * (2 * (x₀ - Q) ^ 2 + 1) := by ring

/-! ### 3. Linearised 0D EBM anomaly SDE, stationary variance, and radiative forcing -/

/-- Deterministic radiative equilibrium condition `Q β(T^*) + λ - ℛ_e(T^*) = 0`
(`main8.tex:990`, `\label{eq: equation equilibrium temperature}`). -/
def IsEquilibriumTemp (Q r₀ r₁ βmin βmax Tl Tu lam Tstar : ℝ) : Prop :=
  absorbedRadiation Q lam (coAlbedo βmin βmax Tl Tu Tstar) - emittedRadiation r₀ r₁ Tstar = 0

/-- Definitional `↔` characterization of `IsEquilibriumTemp`. -/
@[simp]
theorem isEquilibriumTemp_iff {Q r₀ r₁ βmin βmax Tl Tu lam Tstar : ℝ} :
    IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam Tstar ↔
      Q * coAlbedo βmin βmax Tl Tu Tstar + lam - emittedRadiation r₀ r₁ Tstar = 0 :=
  Iff.rfl

/-- Linearised deterministic damping rate `b^λ = r₁ - Q β'(T^{*,λ})` (`main8.tex:1016`). -/
@[expose] def linearDriftRate (Q r₁ βmin βmax Tl Tu Tstar : ℝ) : ℝ :=
  r₁ - Q * coAlbedoDeriv βmin βmax Tl Tu Tstar

/-- Constant multiplicative noise coefficient `σ_0^λ = β(T^{*,λ})` (`main8.tex:1016`). -/
@[expose] def linearNoiseConst (βmin βmax Tl Tu Tstar : ℝ) : ℝ :=
  coAlbedo βmin βmax Tl Tu Tstar

/-- Linear multiplicative noise coefficient `σ_1^λ = β'(T^{*,λ})` (`main8.tex:1016`). -/
@[expose] def linearNoiseSlope (βmin βmax Tl Tu Tstar : ℝ) : ℝ :=
  coAlbedoDeriv βmin βmax Tl Tu Tstar

/-- Definitional unfolding for `linearDriftRate`. -/
theorem linearDriftRate_def (Q r₁ βmin βmax Tl Tu Tstar : ℝ) :
    linearDriftRate Q r₁ βmin βmax Tl Tu Tstar = r₁ - Q * coAlbedoDeriv βmin βmax Tl Tu Tstar :=
  rfl

/-- Definitional unfolding for `linearNoiseConst`. -/
theorem linearNoiseConst_def (βmin βmax Tl Tu Tstar : ℝ) :
    linearNoiseConst βmin βmax Tl Tu Tstar = coAlbedo βmin βmax Tl Tu Tstar :=
  rfl

/-- Definitional unfolding for `linearNoiseSlope`. -/
theorem linearNoiseSlope_def (βmin βmax Tl Tu Tstar : ℝ) :
    linearNoiseSlope βmin βmax Tl Tu Tstar = coAlbedoDeriv βmin βmax Tl Tu Tstar :=
  rfl

/-- `IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y` states that `Y : ℝ≥0 → Ω → ℝ` is an `L²` Brownian
Itô process solving the linearised 0D energy-balance anomaly SDE
`dY_t = -b Y_t dt + √τ (σ₀ + σ₁ Y_t) dW_t` with deterministic initial condition `Y_0 = y₀`
(`main8.tex:1020`, `\label{eq: linear EBM}`). -/
def IsZeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW (fun _ ↦ y₀) (fun t ω ↦ -b * Y t ω)
    (fun t ω ↦ Real.sqrt τ * (σ₀ + σ₁ * Y t ω)) Y

/-- Definitional `↔` characterization of `IsZeroDimAnomalySolution`. -/
@[simp]
theorem isZeroDimAnomalySolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ} :
    IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y ↔
      IsBrownianItoProcess hW (fun _ ↦ y₀) (fun t ω ↦ -b * Y t ω)
        (fun t ω ↦ Real.sqrt τ * (σ₀ + σ₁ * Y t ω)) Y :=
  Iff.rfl

/-- Explicit Ornstein–Uhlenbeck solution in the plateau regime `σ₁ = 0`, establishing
non-vacuity of `IsZeroDimAnomalySolution` on any pre-Brownian basis. -/
theorem isZeroDimAnomalySolution_of_slope_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ y₀ : ℝ) (hb : b ≠ 0) :
    IsZeroDimAnomalySolution hW τ b σ₀ 0 y₀
      (fun t ω ↦ y₀ * Real.exp (-b * (t : ℝ)) +
        Real.sqrt τ * σ₀ * Real.exp (-b * (t : ℝ)) *
          hW.itoIntegral (fun (r : ℝ≥0) (_ : Ω) ↦ Real.exp (b * (r : ℝ))) t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun r _ ↦ Real.exp (b * (r : ℝ))
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral H
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦
    y₀ * Real.exp (-b * (t : ℝ)) + Real.sqrt τ * σ₀ * Real.exp (-b * (t : ℝ)) * M t ω
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_of_continuous_det
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have h1 : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_of_continuous_det continuous_const
  have hdet1_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (_ : Ω) ↦ y₀ * Real.exp (-b * (t : ℝ))) :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hdet2_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (_ : Ω) ↦ Real.sqrt τ * σ₀ * Real.exp (-b * (t : ℝ))) :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hM_pred : IsStronglyPredictable ℱ M := hW.isStronglyPredictable_itoIntegral hc hH
  have hY_pred : IsStronglyPredictable ℱ Y := hdet1_pred.add (hdet2_pred.mul hM_pred)
  have hY_sa : StronglyAdapted ℱ Y := hY_pred.stronglyAdapted
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hM
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).add
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).mul hM)
  have hY_bi : BrownianIntegrable ℱ P Y := by
    refine ⟨hY_pred, fun T ↦ ?_⟩
    have h_eq : Function.uncurry Y = fun p : ℝ≥0 × Ω ↦
        y₀ * Real.exp (-b * (p.1 : ℝ)) +
          Real.sqrt τ * σ₀ * Real.exp (-b * (p.1 : ℝ)) * M p.1 p.2 := rfl
    have hdet_lp : MemLp (fun p : ℝ≥0 × Ω ↦ y₀ * Real.exp (-b * (p.1 : ℝ))) 2
        (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
        ⟨by rw [NNReal.comap_volume_restrict_Ioc_univ]; exact ENNReal.coe_lt_top⟩
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).continuousOn
      have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ y₀ * Real.exp (-b * (p.1 : ℝ)))
          (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
        ((by fun_prop : Continuous fun u : ℝ≥0 ↦ y₀ * Real.exp (-b * (u : ℝ))).measurable.comp
          measurable_fst).aestronglyMeasurable
      refine MemLp.of_bound hmeas (max C 0) ?_
      have hae : ∀ᵐ u ∂((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)), u ≤ T := by
        rw [NNReal.comap_volume_restrict_Ioc]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with ⟨u, _⟩ hu
      rw [Real.norm_eq_abs]; exact (hC u ⟨zero_le, hu⟩).trans (le_max_left C 0)
    have hsto_lp : MemLp (fun p : ℝ≥0 × Ω ↦
        Real.sqrt τ * σ₀ * Real.exp (-b * (p.1 : ℝ)) * M p.1 p.2) 2
        (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).continuousOn
      have hM_lp : MemLp (Function.uncurry M) 2
          (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
        have hproc := hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero
          (brownianIntegrable_of_continuous_det (h := fun _ ↦ 0) continuous_const) hH
        have hm := hproc.memLp_sSup_abs_Icc hc T
        refine (hm.comp_snd _).mono (hM_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
        have hae : ∀ᵐ u ∂((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)), u ≤ T := by
          rw [NNReal.comap_volume_restrict_Ioc]
          exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
          Measure.quasiMeasurePreserving_snd.ae (hW.ae_continuous_itoIntegral hc hH)]
          with ⟨u, ω⟩ hut hcω
        dsimp only
        have hproc_eq : ∀ r : ℝ≥0, |hW.itoProcess 0 (fun _ _ ↦ 0) H r ω| = |M r ω| :=
          fun r ↦ by simp [IsFilteredPreBrownianReal.itoProcess_apply, M]
        simp_rw [hproc_eq]
        have hle := le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
        change ‖M u ω‖ ≤ ‖sSup ((fun r ↦ |M r ω|) '' Set.Icc 0 T)‖
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
      have hcoeff_meas : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ Real.sqrt τ * σ₀ * Real.exp (-b * (p.1 : ℝ)))
          (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
        ((by fun_prop : Continuous fun u : ℝ≥0 ↦
          Real.sqrt τ * σ₀ * Real.exp (-b * (u : ℝ))).measurable.comp
          measurable_fst).aestronglyMeasurable
      refine (hM_lp.const_mul (max C 0)).mono (hcoeff_meas.mul hM_lp.aestronglyMeasurable) ?_
      have hae : ∀ᵐ u ∂((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)), u ≤ T := by
        rw [NNReal.comap_volume_restrict_Ioc]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with ⟨u, ω⟩ hu
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (le_max_right C 0), ← abs_mul, ← abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC u ⟨zero_le, hu⟩).trans (le_max_left C 0)) (abs_nonneg _)
    rw [h_eq]; exact hdet_lp.add hsto_lp
  have hσ_bi : BrownianIntegrable ℱ P (fun t ω ↦ Real.sqrt τ * (σ₀ + 0 * Y t ω)) := by
    simpa using brownianIntegrable_of_continuous_det
      (h := fun _ ↦ Real.sqrt τ * σ₀) continuous_const
  rw [isZeroDimAnomalySolution_iff, isBrownianItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const y₀, hY_bi.const_mul (-b), hσ_bi, hY_sa, hY_cont,
    fun t ↦ ?_⟩
  let w : ℝ≥0 → ℝ := fun s ↦ Real.exp (-b * (s : ℝ))
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hw_bdd : ∃ C, ∀ s ∈ Ioc (0 : ℝ≥0) t, |w s| ≤ C :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hw_cont.continuousOn
      |>.imp fun C hC s hs ↦ hC s (Ioc_subset_Icc_self hs)
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hc hH (zero_le : (0 : ℝ≥0) ≤ t)
    hw_cont.aestronglyMeasurable hw_bdd
  let tailH : ℝ≥0 → Ω → ℝ := fun u ω ↦
    (if u ∈ Ioc (0 : ℝ≥0) t then ∫ s in Ioc u t, w s ∂nnvolume else 0) * H u ω
  let stopK : ℝ≥0 → Ω → ℝ := fun u ω ↦
    if u ≤ t then (1 / b) * (1 - Real.exp (-b * (t : ℝ)) * H u ω) else 0
  have hint_Ioc : ∀ u : ℝ≥0, u ≤ t → ∫ s in Ioc u t, w s ∂nnvolume =
      (Real.exp (-b * (u : ℝ)) - Real.exp (-b * (t : ℝ))) / b := by
    intro u hut
    have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hmap := he.setIntegral_map (μ := nnvolume) (fun s : ℝ ↦ Real.exp (-b * s)) (Ioc u t)
    have hpre : NNReal.toReal ⁻¹' Ioc (u : ℝ) (t : ℝ) = Ioc u t := by ext x; simp
    have hsub : Ioc (u : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) :=
      fun s hs ↦ (NNReal.coe_nonneg u).trans hs.1.le
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub, hpre] at hmap
    change ∫ s in Ioc u t, Real.exp (-b * (s : ℝ)) ∂nnvolume = _
    rw [← hmap, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hut)]
    have hd : ∀ x ∈ Set.uIcc (u : ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ -Real.exp (-b * s) / b) (Real.exp (-b * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun s ↦ Real.exp (-b * s)) (-b * Real.exp (-b * x)) x := by
        refine ((Real.hasDerivAt_exp (-b * x)).scomp x
          ((hasDerivAt_id x).const_mul (-b))).congr_deriv ?_
        ring
      refine (hd1.neg.div_const b).congr_deriv ?_
      field_simp [hb]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-b * s)).intervalIntegrable _ _)]
    ring
  have htail_eq : ∀ T : ℝ≥0,
      Function.uncurry tailH =ᵐ[(timeMeasure T).prod P] Function.uncurry stopK := by
    intro T
    have hnull0 : ((timeMeasure T).prod P) (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull0] with ⟨u, ω⟩ hu0
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hu0 ⟨h0, trivial⟩
    simp only [Function.uncurry_apply_pair, tailH, stopK, H]
    by_cases hut : u ≤ t
    · rw [ite_eq_left ⟨hu_pos, hut⟩, ite_eq_left hut, hint_Ioc u hut, div_mul_eq_mul_div,
        sub_mul, ← Real.exp_add, show -b * (u : ℝ) + b * (u : ℝ) = 0 by ring, Real.exp_zero]
      field_simp [hb]
    · rw [ite_eq_right fun h ↦ hut h.2, ite_eq_right hut, zero_mul]
  have htail_pred : IsStronglyPredictable ℱ tailH := by
    have htail_fn : Function.uncurry tailH = fun p : ℝ≥0 × Ω ↦
        (if p.1 ∈ Ioc (0 : ℝ≥0) t then
          (Real.exp (-b * (p.1 : ℝ)) - Real.exp (-b * (t : ℝ))) / b else 0) * H p.1 p.2 := by
      ext ⟨u, ω⟩
      simp only [Function.uncurry_apply_pair, tailH]
      by_cases hu : u ∈ Ioc (0 : ℝ≥0) t
      · rw [ite_eq_left hu, ite_eq_left hu, hint_Ioc u hu.2]
      · rw [ite_eq_right hu, ite_eq_right hu]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry tailH)
    rw [htail_fn]
    have hm1 : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        if p.1 ∈ Ioc (0 : ℝ≥0) t then
          (Real.exp (-b * (p.1 : ℝ)) - Real.exp (-b * (t : ℝ))) / b else 0) :=
      (Measurable.ite measurableSet_Ioc
        (by fun_prop : Continuous fun u : ℝ≥0 ↦
          (Real.exp (-b * (u : ℝ)) - Real.exp (-b * (t : ℝ))) / b).measurable
        measurable_const).comp ℱ.measurable_fst_predictable
    exact hm1.stronglyMeasurable.mul hH.isStronglyPredictable
  have hdiff_bi : BrownianIntegrable ℱ P
      (fun u ω ↦ (1 / b) * (1 - Real.exp (-b * (t : ℝ)) * H u ω)) :=
    (h1.sub (hH.const_mul _)).const_mul (1 / b)
  filter_upwards [hfub,
    (hW.itoIntegral_congr_indist hc (hdiff_bi.ite_le_const t) htail_pred
      fun T ↦ (htail_eq T).symm).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc hdiff_bi t).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hc (h1.sub (hH.const_mul (Real.exp (-b * (t : ℝ)))))
      (1 / b)).ae_eq_eval t,
    (hW.itoIntegral_sub_indist hc h1 (hH.const_mul (Real.exp (-b * (t : ℝ))))).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hc hH (Real.exp (-b * (t : ℝ)))).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hc h1 (Real.sqrt τ * σ₀)).ae_eq_eval t,
    hW.itoIntegral_zero_ae_eq hc hH, hW.ae_continuous_itoIntegral hc hH]
    with ω hfubω hcongr hstopω hdivω hsubω hmulω hσmul hM0 hcM
  have hfub' : ∫ s in Ioc (0 : ℝ≥0) t, w s * (M s ω - M 0 ω) ∂nnvolume =
      hW.itoIntegral tailH t ω := hfubω
  have hcongr' : hW.itoIntegral tailH t ω = hW.itoIntegral stopK t ω := hcongr.symm
  have hstop' : hW.itoIntegral stopK t ω =
      hW.itoIntegral (fun u ω' ↦ (1 / b) * (1 - Real.exp (-b * (t : ℝ)) * H u ω')) t ω := by
    simpa only [min_eq_right (le_refl t)] using hstopω
  have hdiv' : hW.itoIntegral (fun u ω' ↦ (1 / b) * (1 - Real.exp (-b * (t : ℝ)) * H u ω')) t ω =
      (1 / b) * hW.itoIntegral (1 - fun u ω' ↦ Real.exp (-b * (t : ℝ)) * H u ω') t ω := hdivω
  have hsub' : hW.itoIntegral (1 - fun u ω' ↦ Real.exp (-b * (t : ℝ)) * H u ω') t ω =
      hW.itoIntegral 1 t ω -
        hW.itoIntegral (fun u ω' ↦ Real.exp (-b * (t : ℝ)) * H u ω') t ω := hsubω
  have hmul' : hW.itoIntegral (fun u ω' ↦ Real.exp (-b * (t : ℝ)) * H u ω') t ω =
      Real.exp (-b * (t : ℝ)) * M t ω := hmulω
  have hσmul' : hW.itoIntegral (fun _ _ ↦ Real.sqrt τ * σ₀) t ω =
      (Real.sqrt τ * σ₀) * hW.itoIntegral 1 t ω := by
    simpa using hσmul
  have hM0' : M 0 ω = 0 := hM0
  have hdet_int : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), y₀ * Real.exp (-b * s) =
      y₀ * (1 - Real.exp (-b * (t : ℝ))) / b := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ -y₀ * Real.exp (-b * s) / b) (y₀ * Real.exp (-b * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun s ↦ Real.exp (-b * s)) (-b * Real.exp (-b * x)) x := by
        refine ((Real.hasDerivAt_exp (-b * x)).scomp x
          ((hasDerivAt_id x).const_mul (-b))).congr_deriv ?_
        ring
      refine ((hd1.const_mul (-y₀)).div_const b).congr_deriv ?_
      field_simp [hb]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ y₀ * Real.exp (-b * s)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hdrift : ∫ s, (-b * Y s ω) ∂(timeMeasure t) =
      -b * (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), y₀ * Real.exp (-b * s)) +
        (-b * (Real.sqrt τ * σ₀)) * ∫ s in Ioc (0 : ℝ≥0) t, w s * (M s ω - M 0 ω) ∂nnvolume := by
    rw [integral_timeMeasure_eq_setIntegral]
    have hcongr_s : Set.EqOn (fun s : ℝ ↦ -b * Y s.toNNReal ω)
        (fun s : ℝ ↦ (-b) * (y₀ * Real.exp (-b * s)) +
          (-b * (Real.sqrt τ * σ₀)) * (Real.exp (-b * s) * (M s.toNNReal ω - M 0 ω)))
        (Set.Ioc (0 : ℝ) (t : ℝ)) := by
      intro s hs
      rw [hM0']
      dsimp only [Y]
      rw [Real.coe_toNNReal s hs.1.le]; ring
    have hi1 : IntegrableOn (fun s : ℝ ↦ (-b) * (y₀ * Real.exp (-b * s)))
        (Set.Ioc (0 : ℝ) (t : ℝ)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ (-b) * (y₀ * Real.exp (-b * s))).integrableOn_Ioc
    have hi2 : IntegrableOn (fun s : ℝ ↦ (-b * (Real.sqrt τ * σ₀)) *
        (Real.exp (-b * s) * (M s.toNNReal ω - M 0 ω))) (Set.Ioc (0 : ℝ) (t : ℝ)) := by
      have hcont : Continuous (fun s : ℝ ↦ (-b * (Real.sqrt τ * σ₀)) *
          (Real.exp (-b * s) * (M s.toNNReal ω - M 0 ω))) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((hcM.comp continuous_real_toNNReal).sub continuous_const))
      exact hcont.integrableOn_Ioc
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_s,
      integral_add (f := fun s : ℝ ↦ (-b) * (y₀ * Real.exp (-b * s)))
        (g := fun s : ℝ ↦ (-b * (Real.sqrt τ * σ₀)) *
          (Real.exp (-b * s) * (M s.toNNReal ω - M 0 ω))) hi1 hi2,
      nnvolume_def, ← timeMeasure_def, integral_timeMeasure_eq_setIntegral]
    simp_rw [integral_const_mul]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [w]; rw [Real.coe_toNNReal s hs.1.le]
  have hσ_eq : hW.itoIntegral (fun t ω ↦ Real.sqrt τ * (σ₀ + 0 * Y t ω)) t ω =
      (Real.sqrt τ * σ₀) * hW.itoIntegral 1 t ω := by
    have hfn : (fun t ω ↦ Real.sqrt τ * (σ₀ + 0 * Y t ω)) = fun _ _ ↦ Real.sqrt τ * σ₀ := by
      ext _ _; ring
    rw [hfn, hσmul']
  change Y t ω = y₀ + (∫ s, (-b * Y s ω) ∂(timeMeasure t)) +
    hW.itoIntegral (fun t ω ↦ Real.sqrt τ * (σ₀ + 0 * Y t ω)) t ω
  rw [hdrift, hdet_int, hfub', hcongr', hstop', hdiv', hsub', hmul', hσ_eq]
  dsimp only [Y]; field_simp [hb]; ring

/-- Mean temperature anomaly evolution `E[Y_t] = exp(-b t) y₀` (`main8.tex:1052`). -/
theorem integral_zeroDimAnomaly_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y) (t : ℝ≥0) :
    ∫ ω, Y t ω ∂P = Real.exp (-b * (t : ℝ)) * y₀ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_of_continuous_det continuous_const
  let OneProc : ℝ≥0 → Ω → ℝ := hW.itoProcess (fun _ ↦ 1) 0 0
  have hOne : IsBrownianItoProcess hW (fun _ ↦ 1) 0 0 OneProc :=
    hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_const (memLp_const 1) h0_bi h0_bi
  have hOne_ae (s : ℝ≥0) : OneProc s =ᵐ[P] 1 := by
    have h0_eq : (fun (u : ℝ≥0) (ω : Ω) ↦ (0 : ℝ) * (0 : ℝ≥0 → Ω → ℝ) u ω) =
        (0 : ℝ≥0 → Ω → ℝ) := by
      ext _ _; simp
    filter_upwards [hOne.ae_eq_decomp s,
      (hW.itoIntegral_const_mul_indist hc h0_bi 0).ae_eq_eval s] with ω h1 h2
    rw [h0_eq, zero_mul] at h2
    simpa [h2] using h1
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * s))
        (Set.Icc (0 : ℝ) t) s := by
    intro s _
    have hd : HasDerivAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * s)) s := by
      refine ((Real.hasDerivAt_exp (b * s)).scomp s ((hasDerivAt_id s).const_mul b)).congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt
  have hibp := hY.integral_mul_det_eq hc hOne t
    (f := fun s ↦ Real.exp (b * s)) (f' := fun s ↦ b * Real.exp (b * s))
    hf_deriv
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
  have hrhs : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      (b * Real.exp (b * s) * ∫ ω, Y s.toNNReal ω * OneProc s.toNNReal ω ∂P +
        Real.exp (b * s) * ∫ ω, (Y s.toNNReal ω * (0 : ℝ≥0 → Ω → ℝ) s.toNNReal ω +
          (-b * Y s.toNNReal ω) * OneProc s.toNNReal ω +
          Real.sqrt τ * (σ₀ + σ₁ * Y s.toNNReal ω) * (0 : ℝ≥0 → Ω → ℝ) s.toNNReal ω) ∂P) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    have hi1 : ∫ ω, Y s.toNNReal ω * OneProc s.toNNReal ω ∂P = ∫ ω, Y s.toNNReal ω ∂P :=
      integral_congr_ae ((hOne_ae s.toNNReal).mono fun ω hω ↦ by simp [hω])
    have hi2 : ∫ ω, (Y s.toNNReal ω * (0 : ℝ≥0 → Ω → ℝ) s.toNNReal ω +
          (-b * Y s.toNNReal ω) * OneProc s.toNNReal ω +
          Real.sqrt τ * (σ₀ + σ₁ * Y s.toNNReal ω) * (0 : ℝ≥0 → Ω → ℝ) s.toNNReal ω) ∂P =
        -b * ∫ ω, Y s.toNNReal ω ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((hOne_ae s.toNNReal).mono fun ω hω ↦ by simp [hω])
    rw [hi1, hi2]; ring
  rw [hrhs] at hibp
  have hlhs_t : ∫ ω, Y t ω * OneProc t ω ∂P = ∫ ω, Y t ω ∂P :=
    integral_congr_ae ((hOne_ae t).mono fun ω hω ↦ by simp [hω])
  have hlhs_0 : ∫ ω, y₀ * (1 : ℝ) ∂P = y₀ := by simp [probReal_univ]
  rw [hlhs_t, hlhs_0, mul_zero, Real.exp_zero, one_mul, sub_eq_zero] at hibp
  calc ∫ ω, Y t ω ∂P
      = Real.exp (-b * (t : ℝ)) * (Real.exp (b * (t : ℝ)) * ∫ ω, Y t ω ∂P) := by
          rw [← mul_assoc, ← Real.exp_add, show -b * (t : ℝ) + b * (t : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
    _ = Real.exp (-b * (t : ℝ)) * y₀ := by rw [hibp]

/-- Zero-mean property `E[Y_t] = 0` when `y₀ = 0` (`main8.tex:1058`). -/
theorem integral_zeroDimAnomaly_eq_zero_of_init_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y) (t : ℝ≥0) :
    ∫ ω, Y t ω ∂P = 0 := by
  rw [integral_zeroDimAnomaly_eq hc hY t, mul_zero]

/-- Asymptotic decay `lim_{t → ∞} E[Y_t] = 0` for `b > 0` (`main8.tex:1056`). -/
theorem tendsto_integral_zeroDimAnomaly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y) (hb : 0 < b) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ ω, Y t.toNNReal ω ∂P) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-b * t) * y₀) Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun t : ℝ ↦ -b * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hbot).mul_const y₀
  refine hexp.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  rw [integral_zeroDimAnomaly_eq hc hY t.toNNReal, Real.coe_toNNReal t ht.le]

/-- Exact second-moment evolution `E[Y_t²] = (τ σ₀² / α)(1 - exp(-α t))` for `y₀ = 0`, `0 ≤ τ`,
and `α = 2 b - τ σ₁² ≠ 0` (`main8.tex:1084`). -/
theorem integral_sq_zeroDimAnomaly_eq_of_init_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y)
    (hτ : 0 ≤ τ) (hα : 2 * b - τ * σ₁ ^ 2 ≠ 0) (t : ℝ≥0) :
    ∫ ω, (Y t ω) ^ 2 ∂P =
      (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2)) *
        (1 - Real.exp (-(2 * b - τ * σ₁ ^ 2) * (t : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let α : ℝ := 2 * b - τ * σ₁ ^ 2
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * s))
        (Set.Icc (0 : ℝ) t) s := by
    intro s _
    have hd : HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * s)) s := by
      refine ((Real.hasDerivAt_exp (α * s)).scomp s ((hasDerivAt_id s).const_mul α)).congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt
  have hibp := hY.integral_mul_det_eq hc hY t
    (f := fun s ↦ Real.exp (α * s)) (f' := fun s ↦ α * Real.exp (α * s))
    hf_deriv
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
  have hsqrt : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ
  have hrhs_s (s : ℝ) :
      α * Real.exp (α * s) * ∫ ω, Y s.toNNReal ω * Y s.toNNReal ω ∂P +
        Real.exp (α * s) * ∫ ω, (Y s.toNNReal ω * (-b * Y s.toNNReal ω) +
          (-b * Y s.toNNReal ω) * Y s.toNNReal ω +
          (Real.sqrt τ * (σ₀ + σ₁ * Y s.toNNReal ω)) *
            (Real.sqrt τ * (σ₀ + σ₁ * Y s.toNNReal ω))) ∂P =
      τ * σ₀ ^ 2 * Real.exp (α * s) := by
    let u := s.toNNReal
    have hu1 : Integrable (fun ω ↦ -α * (Y u ω) ^ 2) P :=
      (hY.memLp hc u).integrable_sq.const_mul (-α)
    have hu2 : Integrable (fun ω ↦ (2 * τ * σ₀ * σ₁) * Y u ω) P :=
      ((hY.memLp hc u).integrable one_le_two).const_mul (2 * τ * σ₀ * σ₁)
    have hu12 : Integrable (fun ω ↦ -α * (Y u ω) ^ 2 + (2 * τ * σ₀ * σ₁) * Y u ω) P :=
      hu1.add hu2
    have hu3 : Integrable (fun _ : Ω ↦ τ * σ₀ ^ 2) P := integrable_const _
    have hcongr_ω : (fun ω ↦ Y u ω * (-b * Y u ω) + (-b * Y u ω) * Y u ω +
          (Real.sqrt τ * (σ₀ + σ₁ * Y u ω)) * (Real.sqrt τ * (σ₀ + σ₁ * Y u ω))) =
        fun ω ↦ -α * (Y u ω) ^ 2 + (2 * τ * σ₀ * σ₁) * Y u ω + τ * σ₀ ^ 2 := by
      ext ω
      calc Y u ω * (-b * Y u ω) + (-b * Y u ω) * Y u ω +
            (Real.sqrt τ * (σ₀ + σ₁ * Y u ω)) * (Real.sqrt τ * (σ₀ + σ₁ * Y u ω))
          = -(2 * b) * (Y u ω) ^ 2 +
              (Real.sqrt τ * Real.sqrt τ) * (σ₀ + σ₁ * Y u ω) ^ 2 := by ring
        _ = -(2 * b) * (Y u ω) ^ 2 + τ * (σ₀ + σ₁ * Y u ω) ^ 2 := by rw [hsqrt]
        _ = -α * (Y u ω) ^ 2 + (2 * τ * σ₀ * σ₁) * Y u ω + τ * σ₀ ^ 2 := by
            dsimp only [α]; ring
    have hint_ω : ∫ ω, (Y u ω * (-b * Y u ω) + (-b * Y u ω) * Y u ω +
          (Real.sqrt τ * (σ₀ + σ₁ * Y u ω)) * (Real.sqrt τ * (σ₀ + σ₁ * Y u ω))) ∂P =
        -α * ∫ ω, (Y u ω) ^ 2 ∂P + τ * σ₀ ^ 2 := by
      rw [hcongr_ω, integral_add hu12 hu3, integral_add hu1 hu2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_zeroDimAnomaly_eq_zero_of_init_zero hc hY u]
      ring
    have hsq_eq : ∫ ω, Y u ω * Y u ω ∂P = ∫ ω, (Y u ω) ^ 2 ∂P := by
      simp_rw [sq]
    change α * Real.exp (α * s) * ∫ ω, Y u ω * Y u ω ∂P +
      Real.exp (α * s) * ∫ ω, (Y u ω * (-b * Y u ω) + (-b * Y u ω) * Y u ω +
        (Real.sqrt τ * (σ₀ + σ₁ * Y u ω)) * (Real.sqrt τ * (σ₀ + σ₁ * Y u ω))) ∂P =
      τ * σ₀ ^ 2 * Real.exp (α * s)
    rw [hsq_eq, hint_ω]; ring
  have hint_s : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), τ * σ₀ ^ 2 * Real.exp (α * s) =
      (τ * σ₀ ^ 2 / α) * (Real.exp (α * (t : ℝ)) - 1) := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ (τ * σ₀ ^ 2 / α) * Real.exp (α * s))
          (τ * σ₀ ^ 2 * Real.exp (α * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * x)) x := by
        refine ((Real.hasDerivAt_exp (α * x)).scomp x
          ((hasDerivAt_id x).const_mul α)).congr_deriv ?_
        ring
      refine (hd1.const_mul (τ * σ₀ ^ 2 / α)).congr_deriv ?_
      field_simp [hα]; exact mul_div_cancel_right₀ _ hα
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hrhs_s s, hint_s] at hibp
  have hlhs_t : ∫ ω, Y t ω * Y t ω ∂P = ∫ ω, (Y t ω) ^ 2 ∂P := by simp_rw [sq]
  have hlhs_0 : ∫ ω, (0 : ℝ) * 0 ∂P = 0 := by simp
  rw [hlhs_t, hlhs_0, mul_zero, sub_zero] at hibp
  calc ∫ ω, (Y t ω) ^ 2 ∂P
      = Real.exp (-α * (t : ℝ)) * (Real.exp (α * (t : ℝ)) * ∫ ω, (Y t ω) ^ 2 ∂P) := by
          rw [← mul_assoc, ← Real.exp_add, show -α * (t : ℝ) + α * (t : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
    _ = Real.exp (-α * (t : ℝ)) * ((τ * σ₀ ^ 2 / α) * (Real.exp (α * (t : ℝ)) - 1)) := by
          rw [hibp]
    _ = (τ * σ₀ ^ 2 / α) * (1 - Real.exp (-α * (t : ℝ))) := by
          have hexp_prod : Real.exp (-α * (t : ℝ)) * Real.exp (α * (t : ℝ)) = 1 := by
            rw [← Real.exp_add, show -α * (t : ℝ) + α * (t : ℝ) = 0 by ring, Real.exp_zero]
          calc Real.exp (-α * (t : ℝ)) * ((τ * σ₀ ^ 2 / α) * (Real.exp (α * (t : ℝ)) - 1))
              = (τ * σ₀ ^ 2 / α) *
                  (Real.exp (-α * (t : ℝ)) * Real.exp (α * (t : ℝ)) - Real.exp (-α * (t : ℝ))) := by
                  ring
            _ = (τ * σ₀ ^ 2 / α) * (1 - Real.exp (-α * (t : ℝ))) := by rw [hexp_prod]

/-- **Proposition 1.3 (`main8.tex:1060`, `\label{prop: stationary variance}`):**
When `0 ≤ τ` and `0 < 2 * b - τ * σ₁ ^ 2` (which automatically yields `0 < b`), the second
moment of the zero-initial-value linearised 0D EBM temperature anomaly converges as `t → ∞` to
`τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2)`. -/
theorem tendsto_integral_sq_zeroDimAnomaly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y)
    (hτ : 0 ≤ τ) (hα : 0 < 2 * b - τ * σ₁ ^ 2) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ ω, (Y t.toNNReal ω) ^ 2 ∂P) Filter.atTop
      (nhds (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2))) := by
  let α : ℝ := 2 * b - τ * σ₁ ^ 2
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (τ * σ₀ ^ 2 / α) * (1 - Real.exp (-α * t)))
      Filter.atTop (nhds (τ * σ₀ ^ 2 / α)) := by
    have hbot : Filter.Tendsto (fun t : ℝ ↦ -α * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) Filter.tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp hbot)).const_mul (τ * σ₀ ^ 2 / α)
  refine hlim.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  rw [integral_sq_zeroDimAnomaly_eq_of_init_zero hc hY hτ hα.ne' t.toNNReal,
    Real.coe_toNNReal t ht.le]

/-- Joint asymptotic mean-zero and stationary-variance convergence (`main8.tex:1056,1067`)
under `0 ≤ τ`, `0 < b`, and `0 < 2 * b - τ * σ₁ ^ 2`. -/
theorem tendsto_integral_and_sq_zeroDimAnomaly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y)
    (hτ : 0 ≤ τ) (hb : 0 < b) (hα : 0 < 2 * b - τ * σ₁ ^ 2) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ ω, Y t.toNNReal ω ∂P) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ ∫ ω, (Y t.toNNReal ω) ^ 2 ∂P) Filter.atTop
        (nhds (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2))) :=
  ⟨tendsto_integral_zeroDimAnomaly hc hY hb,
    tendsto_integral_sq_zeroDimAnomaly hc hY hτ hα⟩

/-- Stationary variance `Var_∞ = τ (σ_0^λ)^2 / (2 b^λ - τ (σ_1^λ)^2)` of the linearised 0D EBM
evaluated at an equilibrium temperature `Tstar` (`main8.tex:1100`,
`\label{prop: variance derivative}`). -/
@[expose] def zeroDimStationaryVar (τ Q r₁ βmin βmax Tl Tu Tstar : ℝ) : ℝ :=
  let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
  let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
  let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
  (τ * σ₀ ^ 2) / (2 * b - τ * σ₁ ^ 2)

/-- Explicit ice-sensitive equilibrium temperature `T^{*,λ}` in the transition regime `(Tl, Tu)`
solving `Q β(T^{*,λ}) + λ - (r₀ + r₁ T^{*,λ}) = 0` (`main8.tex:990`). -/
@[expose] def iceSensitiveEquilibriumTemp (Q r₀ r₁ βmin βmax Tl Tu lam : ℝ) : ℝ :=
  (Q * (βmin - coAlbedoSlope βmin βmax Tl Tu * Tl) + lam - r₀) /
    (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu)

/-- Definitional unfolding for `zeroDimStationaryVar`. -/
theorem zeroDimStationaryVar_def (τ Q r₁ βmin βmax Tl Tu Tstar : ℝ) :
    zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu Tstar =
      (τ * (linearNoiseConst βmin βmax Tl Tu Tstar) ^ 2) /
        (2 * linearDriftRate Q r₁ βmin βmax Tl Tu Tstar -
          τ * (linearNoiseSlope βmin βmax Tl Tu Tstar) ^ 2) :=
  rfl

/-- Definitional unfolding for `iceSensitiveEquilibriumTemp`. -/
theorem iceSensitiveEquilibriumTemp_def (Q r₀ r₁ βmin βmax Tl Tu lam : ℝ) :
    iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam =
      (Q * (βmin - coAlbedoSlope βmin βmax Tl Tu * Tl) + lam - r₀) /
        (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu) :=
  rfl

/-- `iceSensitiveEquilibriumTemp` solves `IsEquilibriumTemp` whenever it lies in `(Tl, Tu)` and
`r₁ - Q * coAlbedoSlope ≠ 0`. -/
theorem isEquilibriumTemp_iceSensitiveEquilibriumTemp
    {Q r₀ r₁ βmin βmax Tl Tu lam : ℝ}
    (hb : r₁ - Q * coAlbedoSlope βmin βmax Tl Tu ≠ 0)
    (hmem : iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam ∈ Set.Ioo Tl Tu) :
    IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) := by
  rw [isEquilibriumTemp_iff, coAlbedo_of_mem_Ioo hmem.1 hmem.2, emittedRadiation_def,
    iceSensitiveEquilibriumTemp]
  field_simp [hb]; ring

/-- Uniqueness of an equilibrium temperature inside `(Tl, Tu)` when the linearised damping rate
is nonzero (`main8.tex:990,1001`). -/
theorem eq_iceSensitiveEquilibriumTemp_of_isEquilibriumTemp
    {Q r₀ r₁ βmin βmax Tl Tu lam Tstar : ℝ}
    (heq : IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam Tstar)
    (hmem : Tstar ∈ Set.Ioo Tl Tu)
    (hb : linearDriftRate Q r₁ βmin βmax Tl Tu Tstar ≠ 0) :
    Tstar = iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam := by
  rw [isEquilibriumTemp_iff, coAlbedo_of_mem_Ioo hmem.1 hmem.2, emittedRadiation_def] at heq
  rw [linearDriftRate, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2] at hb
  rw [iceSensitiveEquilibriumTemp]
  symm; rw [div_eq_iff hb]
  linarith

/-- Step 1 of Proposition 1.4 (`main8.tex:1133`): derivative `dT^{*,λ} / dλ = 1 / b^λ` of the
ice-sensitive equilibrium temperature with respect to radiative forcing `λ`. -/
theorem hasDerivAt_iceSensitiveEquilibriumTemp
    (Q r₀ r₁ βmin βmax Tl Tu lam : ℝ) :
    HasDerivAt (fun lam' ↦ iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')
      (1 / (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu)) lam := by
  have hfn : (fun lam' ↦ iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam') =
      fun lam' ↦ (Q * (βmin - coAlbedoSlope βmin βmax Tl Tu * Tl) + lam' - r₀) /
        (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu) := rfl
  rw [hfn]
  have hd : HasDerivAt
      (fun lam' ↦ (Q * (βmin - coAlbedoSlope βmin βmax Tl Tu * Tl) + lam' - r₀) /
        (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu))
      ((0 + 1 - 0) / (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu)) lam :=
    (((hasDerivAt_const lam (Q * (βmin - coAlbedoSlope βmin βmax Tl Tu * Tl))).add
      (hasDerivAt_id lam)).sub (hasDerivAt_const lam r₀)).div_const _
  simpa only [zero_add, sub_zero] using hd

/-- **Proposition 1.4 (derivative formula, `main8.tex:1093`, `\label{prop: variance derivative}`):**
In the ice-sensitive regime `T^{*,λ} ∈ (T_l, T_u)`, the derivative of `λ ↦ Var_∞(λ)` equals
`(2 τ σ_0^λ σ_1^λ / b^λ) / (2 b^λ - τ (σ_1^λ)²)`. -/
theorem hasDerivAt_zeroDimStationaryVar_comp_equilibrium
    {τ Q r₀ r₁ βmin βmax Tl Tu lam : ℝ}
    (hmem : iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam ∈ Set.Ioo Tl Tu) :
    let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
    let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
    let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
    let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
    HasDerivAt (fun lam' ↦ zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam'))
      ((2 * τ * σ₀ * σ₁ * (1 / b)) / (2 * b - τ * σ₁ ^ 2)) lam := by
  dsimp only
  let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
  let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
  let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
  let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
  have hT_deriv := hasDerivAt_iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
  have hβ_deriv : HasDerivAt (coAlbedo βmin βmax Tl Tu) σ₁ Tstar :=
    hasDerivAt_coAlbedo_of_mem_Ioo hmem.1 hmem.2
  have hcomp_deriv : HasDerivAt
      (fun lam' ↦ coAlbedo βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam'))
      (σ₁ * (1 / (r₁ - Q * coAlbedoSlope βmin βmax Tl Tu))) lam := by
    refine (hβ_deriv.scomp lam hT_deriv).congr_deriv ?_
    ring
  have hnum_deriv : HasDerivAt
      (fun lam' ↦ τ * (coAlbedo βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) ^ 2)
      (2 * τ * σ₀ * σ₁ * (1 / b)) lam := by
    have hsq := (hcomp_deriv.pow 2).const_mul τ
    convert hsq using 1
    have hb_eq : r₁ - Q * coAlbedoSlope βmin βmax Tl Tu = b := by
      simp [b, Tstar, linearDriftRate, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2]
    dsimp only [σ₀, Tstar, linearNoiseConst]
    rw [hb_eq]; ring
  have hfull_deriv : HasDerivAt
      (fun lam' ↦ (τ * (coAlbedo βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) ^ 2) /
        (2 * b - τ * σ₁ ^ 2))
      ((2 * τ * σ₀ * σ₁ * (1 / b)) / (2 * b - τ * σ₁ ^ 2)) lam :=
    hnum_deriv.div_const (2 * b - τ * σ₁ ^ 2)
  refine hfull_deriv.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ lam' in nhds lam,
      iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam' ∈ Set.Ioo Tl Tu :=
    hT_deriv.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)
  filter_upwards [hev] with lam' hmem'
  have hb' : linearDriftRate Q r₁ βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam') = b := by
    simp [b, Tstar, linearDriftRate, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2,
      coAlbedoDeriv_of_mem_Ioo hmem'.1 hmem'.2]
  have hσ₁' : linearNoiseSlope βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam') = σ₁ := by
    simp [σ₁, Tstar, linearNoiseSlope, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2,
      coAlbedoDeriv_of_mem_Ioo hmem'.1 hmem'.2]
  simp only [zeroDimStationaryVar, linearNoiseConst, hb', hσ₁']

/-- **Proposition 1.4 (monotone amplification, `main8.tex:1102`,
`\label{prop: variance derivative}`):** In the ice-sensitive regime `T^{*,λ} ∈ (T_l, T_u)` with
`0 < τ`, `0 < βmin < βmax`, `Tl < Tu`, `0 < b^λ`, and `0 < 2 b^λ - τ (σ_1^λ)²`, the derivative
`Var_∞'(λ)` is strictly positive. -/
theorem zeroDimStationaryVar_deriv_pos
    {τ Q r₀ r₁ βmin βmax Tl Tu lam : ℝ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hmem : iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam ∈ Set.Ioo Tl Tu)
    (hb : 0 < linearDriftRate Q r₁ βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam))
    (hα : 0 < 2 * linearDriftRate Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) -
      τ * (linearNoiseSlope βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam)) ^ 2) :
    0 < deriv (fun lam' ↦ zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) lam := by
  have hd := hasDerivAt_zeroDimStationaryVar_comp_equilibrium (τ := τ) hmem
  rw [hd.deriv]
  have hσ₀ : 0 < linearNoiseConst βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) :=
    coAlbedo_pos hβ₀ hβ.le hT
  have hσ₁ : 0 < linearNoiseSlope βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) := by
    rw [linearNoiseSlope, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2]
    exact coAlbedoSlope_pos hβ hT
  positivity

/-- Joint non-vacuity of Proposition 1.4 (`zeroDimStationaryVar_deriv_pos`) in the Arctic Sellers
regime (`Tl = 263`, `Tu = 300`, `βmin = 0.38`, `βmax = 0.70`, `r₁ = 2`, `Q = 100`,
`τ = 1 / 365`): all stability, interior-transition, and equilibrium hypotheses hold jointly and
yield strictly positive stationary-variance derivative `Var_∞'(λ) > 0`. -/
theorem exists_nontrivial_zeroDimStationaryVar_deriv_pos :
    let τ : ℝ := 1 / 365
    let Q : ℝ := 100
    let r₁ : ℝ := 2
    let βmin : ℝ := 0.38
    let βmax : ℝ := 0.70
    let Tl : ℝ := 263
    let Tu : ℝ := 300
    ∃ r₀ lam : ℝ,
      let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
      Tstar ∈ Set.Ioo Tl Tu ∧
      IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam Tstar ∧
      0 < linearDriftRate Q r₁ βmin βmax Tl Tu Tstar ∧
      0 < 2 * linearDriftRate Q r₁ βmin βmax Tl Tu Tstar -
        τ * (linearNoiseSlope βmin βmax Tl Tu Tstar) ^ 2 ∧
      0 < deriv (fun lam' ↦ zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) lam := by
  refine ⟨-340, 165, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [iceSensitiveEquilibriumTemp, coAlbedoSlope, Set.mem_Ioo]
    constructor <;> norm_num
  · refine isEquilibriumTemp_iceSensitiveEquilibriumTemp ?_ ?_
    · simp only [coAlbedoSlope]; norm_num
    · simp only [iceSensitiveEquilibriumTemp, coAlbedoSlope, Set.mem_Ioo]
      constructor <;> norm_num
  · have hmem : iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165 ∈
        Set.Ioo (263 : ℝ) 300 := by
      simp only [iceSensitiveEquilibriumTemp, coAlbedoSlope, Set.mem_Ioo]
      constructor <;> norm_num
    rw [linearDriftRate, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope]
    norm_num
  · have hmem : iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165 ∈
        Set.Ioo (263 : ℝ) 300 := by
      simp only [iceSensitiveEquilibriumTemp, coAlbedoSlope, Set.mem_Ioo]
      constructor <;> norm_num
    rw [linearDriftRate, linearNoiseSlope, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope]
    norm_num
  · have hmem : iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165 ∈
        Set.Ioo (263 : ℝ) 300 := by
      simp only [iceSensitiveEquilibriumTemp, coAlbedoSlope, Set.mem_Ioo]
      constructor <;> norm_num
    have hb : 0 < linearDriftRate 100 2 0.38 0.70 263 300
        (iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165) := by
      rw [linearDriftRate, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope]
      norm_num
    have hα : 0 < 2 * linearDriftRate 100 2 0.38 0.70 263 300
          (iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165) -
        (1 / 365) * (linearNoiseSlope 0.38 0.70 263 300
          (iceSensitiveEquilibriumTemp 100 (-340) 2 0.38 0.70 263 300 165)) ^ 2 := by
      rw [linearDriftRate, linearNoiseSlope, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope]
      norm_num
    exact zeroDimStationaryVar_deriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hmem hb hα

/-- On the cold ice-covered plateau `Tstar < Tl`, `zeroDimStationaryVar` is locally constant
with derivative `0` (`main8.tex:1027`). -/
theorem hasDerivAt_zeroDimStationaryVar_of_lt {τ Q r₁ βmin βmax Tl Tu Tstar : ℝ}
    (hT : Tstar < Tl) :
    HasDerivAt (zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu) 0 Tstar := by
  refine (hasDerivAt_const Tstar ((τ * βmin ^ 2) / (2 * r₁))).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hT] with T hT'
  simp [zeroDimStationaryVar, linearDriftRate, linearNoiseConst, linearNoiseSlope,
    coAlbedo_of_le hT'.le, coAlbedoDeriv_of_lt hT']

/-- On the warm ice-free plateau `Tu < Tstar`, `zeroDimStationaryVar` is locally constant
with derivative `0` (`main8.tex:1027`). -/
theorem hasDerivAt_zeroDimStationaryVar_of_gt {τ Q r₁ βmin βmax Tl Tu Tstar : ℝ}
    (hTlTu : Tl < Tu) (hT : Tu < Tstar) :
    HasDerivAt (zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu) 0 Tstar := by
  refine (hasDerivAt_const Tstar ((τ * βmax ^ 2) / (2 * r₁))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with T hT'
  simp [zeroDimStationaryVar, linearDriftRate, linearNoiseConst, linearNoiseSlope,
    coAlbedo_of_ge hTlTu hT'.le, coAlbedoDeriv_of_gt hT']

end Papers.arxiv_2603_01617

end
end
