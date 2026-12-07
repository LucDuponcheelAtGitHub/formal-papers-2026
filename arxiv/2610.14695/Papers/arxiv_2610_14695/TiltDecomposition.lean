module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2610_14695.Model

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Cost of the Response Tilt: Exact Decomposition and Chi-Squared Divergence

This module formalizes Sections 3.1–3.2
of Michael Bücker's "The price of a weak shadow variable: inference under nonignorable missingness
as relevance vanishes" (`arXiv:2610.14695v3`):

- **Overlap and moments** (Condition 3.1, Condition 3.2): `propensityOverlap`,
  `propensityMoments`, interior response rates `0 < E[π₀] < 1`, `popESS`, `piZeroWeightedLaw`.
- **Intercept** (Lemma 3.1): `intercept_eq_iff`, `intercept_eq_iff_response`,
  `intercept_eq_iff_of_condExp`.
- **Second-moment decomposition** (Theorem 3.1, eq. (7)):
  `integral_div_sq_propensity_eq`, `integral_div_sq_propensity_eq_of_condExp`.
- **Chi-squared divergence** (eq. (8)): `tiltFunctional_eq_one_add_chiSqDiv`,
  `inv_responseRate_le_tiltFunctional`, `tiltFunctional_eq_inv_responseRate_iff`.

Effective sample size results appear in `Papers.arxiv_2610_14695.EffectiveSampleSize`.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Overlap, moments, tilt functional, population ESS, and weighted law -/

section SetupAndLaw

/-- Overlap condition (Condition 3.1): $0 < \pi_0(\omega) < 1$ almost surely under `P`. -/
@[expose] def propensityOverlap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, 0 < π₀ ω ∧ π₀ ω < 1

/-- Definitional expansion of `propensityOverlap`. -/
theorem propensityOverlap_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    propensityOverlap P = fun π₀ ↦ ∀ᵐ ω ∂P, 0 < π₀ ω ∧ π₀ ω < 1 := rfl

/-- Characterization of `propensityOverlap`. -/
@[simp, grind =]
theorem propensityOverlap_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ : Ω → ℝ) :
    propensityOverlap P π₀ ↔ ∀ᵐ ω ∂P, 0 < π₀ ω ∧ π₀ ω < 1 := Iff.rfl

/-- Moment condition (Condition 3.2): $\pi_0 e^{-w}$ and $\pi_0 e^{-2w}$ are
`P`-integrable. -/
@[expose] def propensityMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w : Ω → ℝ) : Prop :=
  Integrable (fun ω ↦ π₀ ω * exp (-w ω)) P ∧
    Integrable (fun ω ↦ π₀ ω * exp (-2 * w ω)) P

/-- Definitional expansion of `propensityMoments`. -/
theorem propensityMoments_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ : Ω → ℝ) :
    propensityMoments P π₀ = fun w ↦
      Integrable (fun ω ↦ π₀ ω * exp (-w ω)) P ∧
        Integrable (fun ω ↦ π₀ ω * exp (-2 * w ω)) P := rfl

/-- Characterization of `propensityMoments`. -/
@[simp, grind =]
theorem propensityMoments_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ w : Ω → ℝ) :
    propensityMoments P π₀ w ↔
      Integrable (fun ω ↦ π₀ ω * exp (-w ω)) P ∧
        Integrable (fun ω ↦ π₀ ω * exp (-2 * w ω)) P := Iff.rfl

/-- Tilt functional $\Lambda(\gamma) = E(\pi_0 e^{-2w}) / \{E(\pi_0 e^{-w})\}^2$
(eq. (7)). -/
@[expose] noncomputable def tiltFunctional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w : Ω → ℝ) : ℝ :=
  (∫ ω, π₀ ω * exp (-2 * w ω) ∂P) / (∫ ω, π₀ ω * exp (-w ω) ∂P) ^ 2

/-- Definitional expansion of `tiltFunctional`. -/
theorem tiltFunctional_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ : Ω → ℝ) :
    tiltFunctional P π₀ = fun w ↦
      (∫ ω, π₀ ω * exp (-2 * w ω) ∂P) / (∫ ω, π₀ ω * exp (-w ω) ∂P) ^ 2 := rfl

/-- Pointwise formula for `tiltFunctional`. -/
@[simp, grind =]
theorem tiltFunctional_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ w : Ω → ℝ) :
    tiltFunctional P π₀ w =
      (∫ ω, π₀ ω * exp (-2 * w ω) ∂P) / (∫ ω, π₀ ω * exp (-w ω) ∂P) ^ 2 := rfl

/-- Population effective sample size (eq. (9)):
$\mathrm{ESS}(\gamma) = n / \{E(\pi_0) + 2(1 - E(\pi_0)) + (1 - E(\pi_0))^2 \Lambda(\gamma)\}$. -/
@[expose] noncomputable def popESS (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w : Ω → ℝ) : ℝ :=
  (n : ℝ) / (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
    (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)

/-- Definitional expansion of `popESS`. -/
theorem popESS_def (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ : Ω → ℝ) :
    popESS n P π₀ = fun w ↦
      (n : ℝ) / (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w) := rfl

/-- Formula for `popESS` in terms of `tiltFunctional`. -/
theorem popESS_apply (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ w : Ω → ℝ) :
    popESS n P π₀ w =
      (n : ℝ) / (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w) := rfl

/-- The $\pi_0$-weighted probability measure $Q$ with density $dQ/dP = \pi_0 / E(\pi_0)$. -/
@[expose] noncomputable def piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P))

/-- Definitional expansion of `piZeroWeightedLaw`. -/
theorem piZeroWeightedLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    piZeroWeightedLaw P = fun π₀ ↦
      P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P)) := rfl

/-- Explicit `withDensity` representation of `piZeroWeightedLaw`. -/
theorem piZeroWeightedLaw_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ : Ω → ℝ) :
    piZeroWeightedLaw P π₀ =
      P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P)) := rfl

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P)
    (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) : 0 < ∫ ω, f ω ∂P := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : P (Function.support f)ᶜ = 0 := measure_mono_null
    (show (Function.support f)ᶜ ⊆ {ω | ¬ 0 < f ω} from
      fun _ hω hpos ↦ hω (Function.mem_support.mpr hpos.ne')) (ae_iff.mp hf_pos)
  have hle : (1 : ℝ≥0∞) ≤ P (Function.support f) := by
    rw [← measure_univ (μ := P), ← Set.union_compl_self (Function.support f)]
    exact (measure_union_le _ _).trans_eq (by rw [hcompl, add_zero])
  exact lt_of_lt_of_le zero_lt_one hle

/-- Under `propensityOverlap` and `AEStronglyMeasurable`, `π₀` is `P`-integrable. -/
theorem integrable_of_propensityOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : Integrable π₀ P :=
  Integrable.of_bound hπ_meas 1 (hπ_ov.mono fun _ hω ↦ by
    rw [Real.norm_of_nonneg hω.1.le]; exact hω.2.le)

/-- Under `propensityOverlap`, the expected response rate satisfies `0 < ∫ ω, π₀ ω ∂P`. -/
theorem integral_pos_of_propensityOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : 0 < ∫ ω, π₀ ω ∂P :=
  integral_pos_of_ae_pos (integrable_of_propensityOverlap hπ_meas hπ_ov)
    (hπ_ov.mono fun _ h ↦ h.1)

/-- Under `propensityOverlap`, the expected response rate satisfies `∫ ω, π₀ ω ∂P < 1`. -/
theorem integral_lt_one_of_propensityOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : ∫ ω, π₀ ω ∂P < 1 := by
  have hπ := integrable_of_propensityOverlap hπ_meas hπ_ov
  have hpos : 0 < ∫ ω, (1 - π₀ ω) ∂P := integral_pos_of_ae_pos
    ((integrable_const 1).sub hπ) (hπ_ov.mono fun _ h ↦ sub_pos.mpr h.2)
  rw [integral_sub (integrable_const 1) hπ, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hpos; linarith

/-- Under `propensityOverlap`, the non-response rate satisfies `0 < 1 - ∫ ω, π₀ ω ∂P`. -/
theorem one_sub_integral_pos_of_propensityOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : 0 < 1 - ∫ ω, π₀ ω ∂P :=
  sub_pos.mpr (integral_lt_one_of_propensityOverlap hπ_meas hπ_ov)

/-- Under `propensityOverlap` and `propensityMoments`, `0 < ∫ ω, π₀ ω * exp (-w ω) ∂P`. -/
theorem integral_mul_exp_neg_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) : 0 < ∫ ω, π₀ ω * exp (-w ω) ∂P :=
  integral_pos_of_ae_pos hmom.1 (hπ_ov.mono fun _ h ↦ mul_pos h.1 (Real.exp_pos _))

/-- Under `propensityOverlap` and `propensityMoments`, `0 < ∫ ω, π₀ ω * exp (-2 * w ω) ∂P`. -/
theorem integral_mul_exp_neg_two_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) : 0 < ∫ ω, π₀ ω * exp (-2 * w ω) ∂P :=
  integral_pos_of_ae_pos hmom.2 (hπ_ov.mono fun _ h ↦ mul_pos h.1 (Real.exp_pos _))

/-- Positivity of `tiltFunctional` under `propensityOverlap` and `propensityMoments`. -/
theorem tiltFunctional_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) : 0 < tiltFunctional P π₀ w :=
  div_pos (integral_mul_exp_neg_two_pos hπ_ov hmom)
    (sq_pos_of_pos (integral_mul_exp_neg_pos hπ_ov hmom))

/-- Congruence of `tiltFunctional` under a.e. equality. -/
theorem tiltFunctional_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π₀ π₀' w w' : Ω → ℝ} (hπ : π₀ =ᵐ[P] π₀') (hw : w =ᵐ[P] w') :
    tiltFunctional P π₀ w = tiltFunctional P π₀' w' := by
  have h1 : (fun ω ↦ π₀ ω * exp (-w ω)) =ᵐ[P] fun ω ↦ π₀' ω * exp (-w' ω) := by
    filter_upwards [hπ, hw] with ω hωπ hωw; rw [hωπ, hωw]
  have h2 : (fun ω ↦ π₀ ω * exp (-2 * w ω)) =ᵐ[P] fun ω ↦ π₀' ω * exp (-2 * w' ω) := by
    filter_upwards [hπ, hw] with ω hωπ hωw; rw [hωπ, hωw]
  rw [tiltFunctional_apply, tiltFunctional_apply, integral_congr_ae h1, integral_congr_ae h2]

/-- Under `propensityOverlap`, `propensityMoments`, and `AEStronglyMeasurable π₀ P`, the linear
predictor `w` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_of_propensityMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) : AEStronglyMeasurable w P := by
  have hexp : AEStronglyMeasurable (fun ω ↦ Real.exp (-w ω)) P :=
    (hmom.1.aestronglyMeasurable.div₀ hπ_meas).congr
      (hπ_ov.mono fun _ hω ↦ mul_div_cancel_left₀ _ hω.1.ne')
  have hlog : AEMeasurable (fun ω ↦ -Real.log (Real.exp (-w ω))) P :=
    (Real.measurable_log.comp_aemeasurable hexp.aemeasurable).neg
  exact aestronglyMeasurable_iff_aemeasurable.mpr
    (hlog.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.log_exp, neg_neg]))

/-- `piZeroWeightedLaw P π₀` is a probability measure under `propensityOverlap` and
`AEStronglyMeasurable π₀ P`. -/
theorem isProbabilityMeasure_piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : IsProbabilityMeasure (piZeroWeightedLaw P π₀) := by
  refine ⟨?_⟩
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hπ_int := integrable_of_propensityOverlap hπ_meas hπ_ov
  rw [piZeroWeightedLaw_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hπ_int.div_const _)
      (hπ_ov.mono fun _ hω ↦ div_nonneg hω.1.le hp_pos.le),
    integral_div, div_self hp_pos.ne', ENNReal.ofReal_one]

/-- `piZeroWeightedLaw P π₀` is absolutely continuous with respect to `P`. -/
theorem piZeroWeightedLaw_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ : Ω → ℝ) : piZeroWeightedLaw P π₀ ≪ P :=
  withDensity_absolutelyContinuous _ _

/-- Under `propensityOverlap` and `AEStronglyMeasurable π₀ P`, `P` is absolutely continuous with
respect to `piZeroWeightedLaw P π₀`. -/
theorem absolutelyContinuous_piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) : P ≪ piZeroWeightedLaw P π₀ := by
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  exact withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp_aemeasurable (hπ_meas.aemeasurable.div_const _))
    (hπ_ov.mono fun _ hω ↦ (ENNReal.ofReal_pos.mpr (div_pos hω.1 hp_pos)).ne')

private lemma piZeroWeightedLaw_density_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) :
    let d : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P)
    AEMeasurable d P ∧ (∀ᵐ ω ∂P, d ω < ∞) ∧
      ∀ᵐ ω ∂P, (d ω).toReal = (∫ ω', π₀ ω' ∂P)⁻¹ * π₀ ω := by
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  refine ⟨ENNReal.measurable_ofReal.comp_aemeasurable (hπ_meas.aemeasurable.div_const _),
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top, hπ_ov.mono fun _ hω ↦ ?_⟩
  rw [ENNReal.toReal_ofReal (div_nonneg hω.1.le hp_pos.le), div_eq_inv_mul]

/-- Integrability under `piZeroWeightedLaw P π₀` is equivalent to `P`-integrability of
`π₀ * g`. -/
theorem integrable_piZeroWeightedLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ g : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) :
    Integrable g (piZeroWeightedLaw P π₀) ↔ Integrable (fun ω ↦ π₀ ω * g ω) P := by
  obtain ⟨hd_meas, hd_lt, htoReal⟩ := piZeroWeightedLaw_density_aux hπ_meas hπ_ov
  have hcongr : (fun ω ↦ (ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P)).toReal • g ω) =ᵐ[P]
      fun ω ↦ (∫ ω', π₀ ω' ∂P)⁻¹ * (π₀ ω * g ω) := by
    filter_upwards [htoReal] with ω h; rw [smul_eq_mul, h, mul_assoc]
  rw [piZeroWeightedLaw_apply, integrable_withDensity_iff_integrable_smul₀' hd_meas hd_lt,
    integrable_congr hcongr]
  exact integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (integral_pos_of_propensityOverlap hπ_meas hπ_ov).ne')) _

/-- Change-of-measure expectation identity for `piZeroWeightedLaw P π₀`:
`∫ ω, g ω ∂Q = (∫ ω, π₀ ω * g ω ∂P) / ∫ ω, π₀ ω ∂P`. -/
theorem integral_piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(piZeroWeightedLaw P π₀) = (∫ ω, π₀ ω * g ω ∂P) / ∫ ω, π₀ ω ∂P := by
  obtain ⟨hd_meas, hd_lt, htoReal⟩ := piZeroWeightedLaw_density_aux hπ_meas hπ_ov
  have hcongr : (fun ω ↦ (ENNReal.ofReal (π₀ ω / ∫ ω', π₀ ω' ∂P)).toReal • g ω) =ᵐ[P]
      fun ω ↦ (π₀ ω * g ω) / ∫ ω', π₀ ω' ∂P := by
    filter_upwards [htoReal] with ω h; rw [smul_eq_mul, h]; ring
  rw [piZeroWeightedLaw_apply, integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_lt,
    integral_congr_ae hcongr, integral_div]

end SetupAndLaw

/-! ### Conditional expectation bridge, closed-form intercept, and second-moment decomposition -/

section InterceptAndDecomposition

/-- Pulling out a nonnegative `m`-measurable factor under `P[R | m] =ᵐ[P] π₀`: if `π₀ * g` is
`P`-integrable, then `R * g` is `P`-integrable and has the same expectation. -/
theorem integrable_mul_and_integral_eq_of_condExp_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ g : Ω → ℝ}
    (hR_nonneg : 0 ≤ᵐ[P] R) (hR_int : Integrable R P) (hcond : P[R | m] =ᵐ[P] π₀)
    (hg_nonneg : 0 ≤ᵐ[P] g) (hg_meas : AEStronglyMeasurable[m] g P)
    (hπg_int : Integrable (fun ω ↦ π₀ ω * g ω) P) :
    Integrable (fun ω ↦ R ω * g ω) P ∧ ∫ ω, R ω * g ω ∂P = ∫ ω, π₀ ω * g ω ∂P := by
  let gpos : Ω → ℝ := fun ω ↦ max (hg_meas.mk g ω) 0
  have hgpos_sm : StronglyMeasurable[m] gpos :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable hg_meas.stronglyMeasurable_mk
  have hgpos_eq : g =ᵐ[P] gpos := by
    filter_upwards [hg_meas.ae_eq_mk, hg_nonneg] with ω h1 h2
    dsimp only [gpos]; rw [← h1, max_eq_left (show (0 : ℝ) ≤ g ω from h2)]
  have hπ_int : Integrable π₀ P := integrable_condExp.congr hcond
  have hπ_nn : 0 ≤ᵐ[P] π₀ := (condExp_nonneg hR_nonneg).trans (EventuallyEq.le hcond)
  have hπgpos_int : Integrable (fun ω ↦ π₀ ω * gpos ω) P :=
    hπg_int.congr (hgpos_eq.mono fun ω hω ↦ by simp [hω])
  let R₀ : Ω → ℝ := fun ω ↦ max (hR_int.aestronglyMeasurable.mk R ω) 0
  have hR₀_sm : StronglyMeasurable R₀ :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable
      hR_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hR₀_nn : ∀ ω, 0 ≤ R₀ ω := fun _ ↦ le_max_right _ _
  have hR₀_eq : R =ᵐ[P] R₀ := by
    filter_upwards [hR_int.aestronglyMeasurable.ae_eq_mk, hR_nonneg] with ω hω hnn
    dsimp only [R₀]; rw [← hω, max_eq_left (show (0 : ℝ) ≤ R ω from hnn)]
  have hgk_sm : ∀ k : ℕ, StronglyMeasurable[m] (fun ω ↦ min (gpos ω) (k : ℝ)) := fun k ↦
    (continuous_id.min continuous_const).comp_stronglyMeasurable hgpos_sm
  have hgk_bdd : ∀ (k : ℕ) ω, ‖min (gpos ω) (k : ℝ)‖ ≤ (k : ℝ) := fun k _ ↦ by
    rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg k))]; exact min_le_right _ _
  have hbound : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (R₀ ω * min (gpos ω) (k : ℝ)) ∂P ≤
      ENNReal.ofReal (∫ ω, π₀ ω * gpos ω ∂P) := fun k ↦ by
    let gk : Ω → ℝ := fun ω ↦ min (gpos ω) (k : ℝ)
    have hgk_aesm : AEStronglyMeasurable gk P :=
      (StronglyMeasurable.aestronglyMeasurable (hgk_sm k)).mono hm
    have hcut : ∫ ω, R₀ ω * gk ω ∂P = ∫ ω, π₀ ω * gk ω ∂P := by
      calc ∫ ω, R₀ ω * gk ω ∂P = ∫ ω, R ω * gk ω ∂P :=
            integral_congr_ae (hR₀_eq.symm.mono fun ω h ↦ by simp [h])
        _ = ∫ ω, P[fun ω' ↦ R ω' * gk ω' | m] ω ∂P := (integral_condExp hm).symm
        _ = ∫ ω, P[R | m] ω * gk ω ∂P := integral_congr_ae
            (condExp_mul_of_aestronglyMeasurable_right (StronglyMeasurable.aestronglyMeasurable
              (hgk_sm k)) (hR_int.mul_bdd hgk_aesm (ae_of_all _ (hgk_bdd k))) hR_int)
        _ = ∫ ω, π₀ ω * gk ω ∂P := integral_congr_ae (hcond.mono fun ω h ↦ by simp [h])
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hR_int.congr hR₀_eq).mul_bdd hgk_aesm (ae_of_all _ (hgk_bdd k)))
      (ae_of_all _ fun ω ↦ mul_nonneg (hR₀_nn ω) (le_min (le_max_right _ _)
        (Nat.cast_nonneg k))), hcut]
    exact ENNReal.ofReal_le_ofReal (integral_mono_ae
      (hπ_int.mul_bdd hgk_aesm (ae_of_all _ (hgk_bdd k))) hπgpos_int
      (hπ_nn.mono fun _ hω ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) hω))
  have hmono : Monotone (fun k : ℕ ↦ fun ω ↦ ENNReal.ofReal (R₀ ω * min (gpos ω) (k : ℝ))) :=
    fun _ _ hkl ω ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl (Nat.cast_le.mpr hkl)) (hR₀_nn ω))
  have hmeas_seq : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (R₀ ω * min (gpos ω) (k : ℝ))) :=
    fun k ↦ ENNReal.measurable_ofReal.comp ((StronglyMeasurable.measurable hR₀_sm).mul
      (StronglyMeasurable.measurable (StronglyMeasurable.mono (hgk_sm k) hm)))
  have hsup : (fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (R₀ ω * min (gpos ω) (k : ℝ))) =
      fun ω ↦ ENNReal.ofReal (R₀ ω * gpos ω) := by
    ext ω; obtain ⟨N, hN⟩ := exists_nat_ge (gpos ω)
    exact le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (hR₀_nn ω)))
      (le_iSup_of_le N (by rw [min_eq_left hN]))
  have hR₀gpos_int : Integrable (fun ω ↦ R₀ ω * gpos ω) P :=
    (lintegral_ofReal_ne_top_iff_integrable ((StronglyMeasurable.aestronglyMeasurable hR₀_sm).mul
      ((StronglyMeasurable.aestronglyMeasurable hgpos_sm).mono hm))
      (ae_of_all _ fun ω ↦ mul_nonneg (hR₀_nn ω) (le_max_right _ _))).mp (by
        change ∫⁻ ω, ENNReal.ofReal (R₀ ω * gpos ω) ∂P ≠ ∞
        rw [← hsup, lintegral_iSup hmeas_seq hmono]
        exact (lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top).ne)
  have hRg_int : Integrable (fun ω ↦ R ω * g ω) P :=
    hR₀gpos_int.congr (by filter_upwards [hR₀_eq, hgpos_eq] with ω hR hG; rw [hR, hG])
  refine ⟨hRg_int, ?_⟩
  calc ∫ ω, R ω * g ω ∂P = ∫ ω, P[fun ω' ↦ R ω' * g ω' | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, P[R | m] ω * g ω ∂P :=
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right hg_meas hRg_int hR_int)
    _ = ∫ ω, π₀ ω * g ω ∂P := integral_congr_ae (hcond.mono fun ω h ↦ by simp [h])

/-- If `AEStronglyMeasurable[m] w P`, then `ω ↦ (expit (γ₀ + w ω))⁻¹` is
`AEStronglyMeasurable[m]`. -/
theorem aestronglyMeasurable_inv_expit {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {w : Ω → ℝ} (hw : AEStronglyMeasurable[m] w P) (γ₀ : ℝ) :
    AEStronglyMeasurable[m] (fun ω ↦ (expit (γ₀ + w ω))⁻¹) P := by
  have hcont : Continuous (fun u : ℝ ↦ (expit (γ₀ + u))⁻¹) := by
    simp only [inv_expit_eq_one_add_exp]
    exact continuous_const.add (Real.continuous_exp.comp (continuous_const.add continuous_id).neg)
  exact hcont.comp_aestronglyMeasurable hw

/-- If `AEStronglyMeasurable[m] w P`, then `ω ↦ ((expit (γ₀ + w ω)) ^ 2)⁻¹` is
`AEStronglyMeasurable[m]`. -/
theorem aestronglyMeasurable_inv_sq_expit {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {w : Ω → ℝ} (hw : AEStronglyMeasurable[m] w P) (γ₀ : ℝ) :
    AEStronglyMeasurable[m] (fun ω ↦ ((expit (γ₀ + w ω)) ^ 2)⁻¹) P := by
  rw [show (fun ω ↦ ((expit (γ₀ + w ω)) ^ 2)⁻¹) =
      fun ω ↦ (expit (γ₀ + w ω))⁻¹ * (expit (γ₀ + w ω))⁻¹ from funext fun _ ↦ by rw [sq, mul_inv]]
  exact (aestronglyMeasurable_inv_expit hw γ₀).mul (aestronglyMeasurable_inv_expit hw γ₀)

/-- A `{0, 1}`-valued a.e. strongly measurable random variable on a probability space is
integrable. -/
private lemma integrable_of_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) : Integrable R P :=
  Integrable.of_bound hR_meas 1 (hR_bin.mono fun _ hω ↦ by rcases hω with h0 | h1 <;> simp [*])

/-- For a `{0, 1}`-valued random variable `R`, `∫ ω, R ω ∂P = P.real {ω | R ω = 1}`. -/
theorem integral_eq_measureReal_one_of_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) :
    ∫ ω, R ω ∂P = P.real {ω | R ω = 1} := by
  let R₀ : Ω → ℝ := hR_meas.mk R
  let s₁ : Set Ω := {ω | R₀ ω = 1}
  have hs₁ : MeasurableSet s₁ := hR_meas.measurable_mk (measurableSet_singleton 1)
  have hR_ind : R =ᵐ[P] s₁.indicator 1 := by
    filter_upwards [hR_meas.ae_eq_mk, hR_bin] with ω hω hbin
    rcases hbin with h0 | h1
    · have hnot : ω ∉ s₁ := by simp only [s₁, Set.mem_ofPred_eq, R₀, ← hω, h0]; norm_num
      simp [h0, hnot]
    · have hmem : ω ∈ s₁ := by simp only [s₁, Set.mem_ofPred_eq, R₀, ← hω, h1]
      simp [h1, hmem]
  have hs_ae : ({ω | R ω = 1} : Set Ω) =ᵐ[P] s₁ := by
    filter_upwards [hR_meas.ae_eq_mk] with ω hω; dsimp only [s₁, R₀]; rw [hω]; rfl
  rw [integral_congr_ae hR_ind, integral_indicator_one hs₁, measureReal_congr hs_ae]

/-- For a `{0, 1}`-valued random variable `R`, `1 - ∫ ω, R ω ∂P = P.real {ω | R ω = 0}`. -/
theorem one_sub_integral_eq_measureReal_zero_of_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) :
    1 - ∫ ω, R ω ∂P = P.real {ω | R ω = 0} := by
  have h1R_meas : AEStronglyMeasurable (fun ω ↦ 1 - R ω) P :=
    aestronglyMeasurable_const.sub hR_meas
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun _ h ↦ h.elim (fun h0 ↦ Or.inr (by simp [h0])) (fun h1 ↦ Or.inl (by simp [h1]))
  have hset : {ω | 1 - R ω = 1} = {ω | R ω = 0} := by ext ω; simp [sub_eq_self]
  rw [← hset, ← integral_eq_measureReal_one_of_zero_or_one h1R_meas h1R_bin,
    integral_sub (integrable_const 1) (integrable_of_zero_or_one hR_meas hR_bin),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- When `R` is `{0, 1}`-valued with `P[R | m] =ᵐ[P] π₀`, `E[π₀] = P(R = 1)` and
`1 - E[π₀] = P(R = 0)`. -/
theorem response_rate_eq_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) :
    ∫ ω, R ω ∂P = ∫ ω, π₀ ω ∂P ∧
      ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 1} ∧
      1 - ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 0} := by
  have hmean : ∫ ω, R ω ∂P = ∫ ω, π₀ ω ∂P :=
    (integral_condExp hm (f := R)).symm.trans (integral_congr_ae hcond)
  exact ⟨hmean, hmean.symm.trans (integral_eq_measureReal_one_of_zero_or_one hR_meas hR_bin),
    by rw [← hmean]; exact one_sub_integral_eq_measureReal_zero_of_zero_or_one hR_meas hR_bin⟩

private lemma div_expit_eq {Ω : Type*} (π₀ w : Ω → ℝ) (γ₀ : ℝ) :
    (fun ω ↦ π₀ ω / expit (γ₀ + w ω)) =
      fun ω ↦ π₀ ω + exp (-γ₀) * (π₀ ω * exp (-w ω)) := by
  ext ω; rw [div_eq_mul_inv, inv_expit_eq_one_add_exp, neg_add, Real.exp_add]; ring

private lemma div_sq_expit_eq {Ω : Type*} (π₀ w : Ω → ℝ) (γ₀ : ℝ) :
    (fun ω ↦ π₀ ω / (expit (γ₀ + w ω)) ^ 2) =
      fun ω ↦ π₀ ω + 2 * exp (-γ₀) * (π₀ ω * exp (-w ω)) +
        exp (-2 * γ₀) * (π₀ ω * exp (-2 * w ω)) := by
  ext ω
  have hexp2 : exp (-(γ₀ + w ω)) ^ 2 = exp (-2 * γ₀) * exp (-2 * w ω) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [div_eq_mul_inv, ← inv_pow, inv_expit_eq_one_add_exp, add_sq, one_pow, mul_one,
    show 2 * exp (-(γ₀ + w ω)) = 2 * exp (-γ₀) * exp (-w ω) by rw [neg_add, Real.exp_add]; ring,
    hexp2]; ring

/-- Under `propensityOverlap` and `propensityMoments`, `ω ↦ π₀ ω / expit (γ₀ + w ω)` is
`P`-integrable. -/
theorem integrable_div_expit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) (γ₀ : ℝ) :
    Integrable (fun ω ↦ π₀ ω / expit (γ₀ + w ω)) P := by
  rw [div_expit_eq]
  exact (integrable_of_propensityOverlap hπ_meas hπ_ov).add (hmom.1.const_mul _)

/-- Linear decomposition of `∫ ω, π₀ ω / expit (γ₀ + w ω) ∂P`. -/
theorem integral_div_expit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) (γ₀ : ℝ) :
    ∫ ω, π₀ ω / expit (γ₀ + w ω) ∂P =
      ∫ ω, π₀ ω ∂P + exp (-γ₀) * ∫ ω, π₀ ω * exp (-w ω) ∂P := by
  rw [div_expit_eq,
    integral_add (integrable_of_propensityOverlap hπ_meas hπ_ov) (hmom.1.const_mul _),
    integral_const_mul]

/-- **Closed form for the intercept** (Lemma 3.1): under `propensityOverlap` and
`propensityMoments`, `E[π₀ / expit (γ₀ + w)] = 1` iff
`γ₀ = log E[π₀ e^{-w}] - log(1 - E[π₀])`. -/
theorem intercept_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) (γ₀ : ℝ) :
    ∫ ω, π₀ ω / expit (γ₀ + w ω) ∂P = 1 ↔
      γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P) := by
  have hA_pos := integral_mul_exp_neg_pos hπ_ov hmom
  have hq_pos := one_sub_integral_pos_of_propensityOverlap hπ_meas hπ_ov
  rw [integral_div_expit hπ_meas hπ_ov hmom γ₀]
  constructor
  · intro h
    have hexp : exp (-γ₀) = (1 - ∫ ω, π₀ ω ∂P) / ∫ ω, π₀ ω * exp (-w ω) ∂P :=
      eq_div_of_mul_eq hA_pos.ne' (by linarith)
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_div hq_pos.ne' hA_pos.ne'] at hlog; linarith
  · intro hγ₀
    rw [hγ₀, neg_sub, Real.exp_sub, Real.exp_log hq_pos, Real.exp_log hA_pos,
      div_mul_cancel₀ _ hA_pos.ne']; ring

/-- **Closed form for the intercept in response-indicator form** (Lemma 3.1): given
`{0, 1}`-valued `R` matching `π₀` on `1` and `1 / expit (γ₀ + w)`,
`E[R / expit (γ₀ + w)] = 1 ↔ γ₀ = log E[π₀ e^{-w}] - log P(R = 0)`. -/
theorem intercept_eq_iff_response {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) (γ₀ : ℝ)
    (hmean : ∫ ω, R ω ∂P = ∫ ω, π₀ ω ∂P)
    (h_eq : ∫ ω, R ω / expit (γ₀ + w ω) ∂P = ∫ ω, π₀ ω / expit (γ₀ + w ω) ∂P) :
    (1 - ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 0} ∧ ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 1}) ∧
      (∫ ω, R ω / expit (γ₀ + w ω) ∂P = 1 ↔
        γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (P.real {ω | R ω = 0})) := by
  have h1 : 1 - ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 0} := by
    rw [← hmean]; exact one_sub_integral_eq_measureReal_zero_of_zero_or_one hR_meas hR_bin
  have h2 : ∫ ω, π₀ ω ∂P = P.real {ω | R ω = 1} := by
    rw [← hmean]; exact integral_eq_measureReal_one_of_zero_or_one hR_meas hR_bin
  exact ⟨⟨h1, h2⟩, by rw [h_eq, intercept_eq_iff hπ_meas hπ_ov hmom γ₀, h1]⟩

private lemma div_of_condExp_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ f : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) (hf_pos : ∀ ω, 0 < f ω)
    (hf_meas : AEStronglyMeasurable[m] (fun ω ↦ (f ω)⁻¹) P)
    (hπf_int : Integrable (fun ω ↦ π₀ ω / f ω) P) :
    Integrable (fun ω ↦ R ω / f ω) P ∧ ∫ ω, R ω / f ω ∂P = ∫ ω, π₀ ω / f ω ∂P := by
  have hR_nn : 0 ≤ᵐ[P] R := hR_bin.mono fun _ h ↦ by
    change (0 : ℝ) ≤ _; rcases h with h0 | h1 <;> linarith
  simpa only [← div_eq_mul_inv] using integrable_mul_and_integral_eq_of_condExp_eq hm hR_nn
    (integrable_of_zero_or_one hR_meas hR_bin) hcond
    (Filter.Eventually.of_forall fun ω ↦ (inv_pos.mpr (hf_pos ω)).le) hf_meas
    (by simpa only [div_eq_mul_inv] using hπf_int)

/-- Conditional-expectation form of `intercept_eq_iff_response` (Lemma 3.1):
deriving `E[R / expit (γ₀ + w)] = E[π₀ / expit (γ₀ + w)]` from `P[R | m] =ᵐ[P] π₀` and
`AEStronglyMeasurable[m] w P`. -/
theorem intercept_eq_iff_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w)
    (hw_m : AEStronglyMeasurable[m] w P) (γ₀ : ℝ) :
    Integrable (fun ω ↦ R ω / expit (γ₀ + w ω)) P ∧
      ∫ ω, R ω / expit (γ₀ + w ω) ∂P = ∫ ω, π₀ ω / expit (γ₀ + w ω) ∂P ∧
      (∫ ω, R ω / expit (γ₀ + w ω) ∂P = 1 ↔
        γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (P.real {ω | R ω = 0})) := by
  obtain ⟨hRg_int, hRg_eq⟩ := div_of_condExp_eq hm hR_meas hR_bin hcond
    (fun _ ↦ expit_pos _) (aestronglyMeasurable_inv_expit hw_m γ₀)
    (integrable_div_expit hπ_meas hπ_ov hmom γ₀)
  have hresp := response_rate_eq_of_condExp hm hR_meas hR_bin hcond
  exact ⟨hRg_int, hRg_eq, (intercept_eq_iff_response hR_meas hR_bin hπ_meas hπ_ov hmom γ₀
    hresp.1 hRg_eq).2⟩

/-- Under `propensityOverlap` and `propensityMoments`, `ω ↦ π₀ ω / (expit (γ₀ + w ω)) ^ 2` is
`P`-integrable. -/
theorem integrable_div_sq_expit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) (γ₀ : ℝ) :
    Integrable (fun ω ↦ π₀ ω / (expit (γ₀ + w ω)) ^ 2) P := by
  rw [div_sq_expit_eq]
  exact ((integrable_of_propensityOverlap hπ_meas hπ_ov).add
    (hmom.1.const_mul _)).add (hmom.2.const_mul _)

/-- Pure-propensity form of the exact second-moment decomposition
(Theorem 3.1, eq. (7)). -/
theorem integral_piZero_div_sq_propensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P)) :
    ∫ ω, π₀ ω / (expit (γ₀ + w ω)) ^ 2 ∂P =
      ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
  have hA_pos := integral_mul_exp_neg_pos hπ_ov hmom
  have hq_pos := one_sub_integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hπ_int := integrable_of_propensityOverlap hπ_meas hπ_ov
  have h12 : Integrable (fun ω ↦ π₀ ω + 2 * exp (-γ₀) * (π₀ ω * exp (-w ω))) P :=
    hπ_int.add (hmom.1.const_mul _)
  rw [div_sq_expit_eq, integral_add h12 (hmom.2.const_mul _),
    integral_add hπ_int (hmom.1.const_mul _), integral_const_mul, integral_const_mul]
  have he1 : exp (-γ₀) = (1 - ∫ ω, π₀ ω ∂P) / ∫ ω, π₀ ω * exp (-w ω) ∂P := by
    rw [hγ₀, neg_sub, Real.exp_sub, Real.exp_log hq_pos, Real.exp_log hA_pos]
  have he2 : exp (-2 * γ₀) =
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 / (∫ ω, π₀ ω * exp (-w ω) ∂P) ^ 2 := by
    rw [show -2 * γ₀ = -γ₀ + -γ₀ by ring, Real.exp_add, he1, ← sq, div_pow]
  rw [he1, he2, tiltFunctional_apply]; field_simp [hA_pos.ne']

/-- **Exact decomposition of the inverse-weight second moment**
(Theorem 3.1, eq. (7)). -/
theorem integral_div_sq_propensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P))
    (h_eq : ∫ ω, R ω / (expit (γ₀ + w ω)) ^ 2 ∂P =
      ∫ ω, π₀ ω / (expit (γ₀ + w ω)) ^ 2 ∂P) :
    ∫ ω, R ω / (expit (γ₀ + w ω)) ^ 2 ∂P =
      ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w :=
  h_eq.trans (integral_piZero_div_sq_propensity_eq hπ_meas hπ_ov hmom hγ₀)

/-- Conditional-expectation form of `integral_div_sq_propensity_eq`
(Theorem 3.1, eq. (7)), deriving `P`-integrability and equality
of `E[R / π_γ²]` and `E[π₀ / π_γ²]` from `P[R | m] =ᵐ[P] π₀` and `AEStronglyMeasurable[m] w P`. -/
theorem integral_div_sq_propensity_eq_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w)
    (hw_m : AEStronglyMeasurable[m] w P) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (P.real {ω | R ω = 0})) :
    Integrable (fun ω ↦ R ω / (expit (γ₀ + w ω)) ^ 2) P ∧
      ∫ ω, R ω / (expit (γ₀ + w ω)) ^ 2 ∂P =
        ∫ ω, π₀ ω ∂P + 2 * (P.real {ω | R ω = 0}) +
          (P.real {ω | R ω = 0}) ^ 2 * tiltFunctional P π₀ w := by
  have hresp := response_rate_eq_of_condExp hm hR_meas hR_bin hcond
  obtain ⟨hRg_int, hRg_eq⟩ := div_of_condExp_eq hm hR_meas hR_bin hcond
    (fun _ ↦ sq_pos_of_pos (expit_pos _)) (aestronglyMeasurable_inv_sq_expit hw_m γ₀)
    (integrable_div_sq_expit hπ_meas hπ_ov hmom γ₀)
  exact ⟨hRg_int, by
    rw [integral_div_sq_propensity_eq hπ_meas hπ_ov hmom (by rwa [hresp.2.2]) hRg_eq, hresp.2.2]⟩

end InterceptAndDecomposition

/-! ### Chi-squared divergence formula and lower bound on the tilt functional -/

section ChiSqDivergence

private lemma rnDeriv_tilted_piZeroWeightedLaw_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    let Q := piZeroWeightedLaw P π₀
    have : IsProbabilityMeasure Q := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
    (Q.tilted (fun ω ↦ -w ω)).rnDeriv Q =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (exp (-w ω) /
        ((∫ ω', π₀ ω' * exp (-w ω') ∂P) / ∫ ω', π₀ ω' ∂P)) := by
  let Q := piZeroWeightedLaw P π₀
  have := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
  have hrn := rnDeriv_tilted_left_self (μ := Q)
    ((aestronglyMeasurable_of_propensityMoments hπ_meas hπ_ov hmom).aemeasurable.neg.mono_ac
      (piZeroWeightedLaw_absolutelyContinuous P π₀))
  rwa [integral_piZeroWeightedLaw hπ_meas hπ_ov] at hrn

/-- The exponential tilt `Q.tilted (-w)` of `Q := piZeroWeightedLaw P π₀` is a probability
measure under `propensityOverlap` and `propensityMoments`. -/
theorem isProbabilityMeasure_tilted_piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) :
    IsProbabilityMeasure ((piZeroWeightedLaw P π₀).tilted (fun ω ↦ -w ω)) := by
  have := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
  exact isProbabilityMeasure_tilted ((integrable_piZeroWeightedLaw_iff hπ_meas hπ_ov).mpr hmom.1)

/-- The Pearson `χ²`-divergence `chiSqDiv (Q.tilted (-w)) Q` is finite under `propensityOverlap`
and `propensityMoments`. -/
theorem chiSqDiv_tilted_piZeroWeightedLaw_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) :
    chiSqDiv ((piZeroWeightedLaw P π₀).tilted (fun ω ↦ -w ω))
      (piZeroWeightedLaw P π₀) ≠ ⊤ := by
  let Q := piZeroWeightedLaw P π₀
  have := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
  let Z : ℝ := (∫ ω', π₀ ω' * exp (-w ω') ∂P) / ∫ ω', π₀ ω' ∂P
  have hZ_pos : 0 < Z := div_pos (integral_mul_exp_neg_pos hπ_ov hmom)
    (integral_pos_of_propensityOverlap hπ_meas hπ_ov)
  have hsq_ae : (fun ω ↦ (((Q.tilted (fun ω ↦ -w ω)).rnDeriv Q ω).toReal - 1) ^ 2) =ᵐ[Q]
      fun ω ↦ exp (-2 * w ω) / Z ^ 2 - 2 * exp (-w ω) / Z + 1 := by
    filter_upwards [rnDeriv_tilted_piZeroWeightedLaw_ae hπ_meas hπ_ov hmom] with ω hω
    rw [hω, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), sub_sq, one_pow,
      mul_one, div_pow, show exp (-w ω) ^ 2 = exp (-2 * w ω) by
        rw [sq, ← Real.exp_add, show -w ω + -w ω = -2 * w ω by ring]]
    ring
  have hsq_int : Integrable
      (fun ω ↦ (((Q.tilted (fun ω ↦ -w ω)).rnDeriv Q ω).toReal - 1) ^ 2) Q :=
    ((((integrable_piZeroWeightedLaw_iff hπ_meas hπ_ov).mpr hmom.2).div_const (Z ^ 2)).sub
      ((((integrable_piZeroWeightedLaw_iff hπ_meas hπ_ov).mpr hmom.1).const_mul 2).div_const Z)
      |>.add (integrable_const 1)).congr hsq_ae.symm
  rw [chiSqDiv_of_ac (tilted_absolutelyContinuous Q _),
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- **Chi-squared divergence identity** (eq. (8)): for `Q = piZeroWeightedLaw P π₀`,
`tiltFunctional P π₀ w = (1 + (chiSqDiv (Q.tilted (-w)) Q).toReal) / ∫ ω, π₀ ω ∂P`. -/
theorem tiltFunctional_eq_one_add_chiSqDiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    tiltFunctional P π₀ w =
      (1 + (chiSqDiv ((piZeroWeightedLaw P π₀).tilted (fun ω ↦ -w ω))
        (piZeroWeightedLaw P π₀)).toReal) / ∫ ω, π₀ ω ∂P := by
  let Q := piZeroWeightedLaw P π₀
  have hQ_prob := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
  have hQt_prob := isProbabilityMeasure_tilted_piZeroWeightedLaw hπ_meas hπ_ov hmom
  have hχ_ne := chiSqDiv_tilted_piZeroWeightedLaw_ne_top hπ_meas hπ_ov hmom
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  let Z : ℝ := (∫ ω', π₀ ω' * exp (-w ω') ∂P) / ∫ ω', π₀ ω' ∂P
  have hZ_pos : 0 < Z := div_pos (integral_mul_exp_neg_pos hπ_ov hmom) hp_pos
  have hsq_ae : (fun ω ↦ ((Q.tilted (fun ω ↦ -w ω)).rnDeriv Q ω).toReal ^ 2) =ᵐ[Q]
      fun ω ↦ exp (-2 * w ω) / Z ^ 2 := by
    filter_upwards [rnDeriv_tilted_piZeroWeightedLaw_ae hπ_meas hπ_ov hmom] with ω hω
    rw [hω, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), div_pow,
      show exp (-w ω) ^ 2 = exp (-2 * w ω) by rw [sq, ← Real.exp_add]; congr 1; ring]
  have hmoment := integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ_ne
  rw [integral_congr_ae hsq_ae, integral_div,
    integral_piZeroWeightedLaw hπ_meas hπ_ov (fun ω ↦ exp (-2 * w ω))] at hmoment
  rw [tiltFunctional_apply, add_comm 1 _, ← hmoment]
  dsimp [Z]; field_simp [(integral_mul_exp_neg_pos hπ_ov hmom).ne', hp_pos.ne']

/-- Lower bound `1 / E[π₀] ≤ Λ(γ)` (eq. (8)). -/
theorem inv_responseRate_le_tiltFunctional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    1 / ∫ ω, π₀ ω ∂P ≤ tiltFunctional P π₀ w := by
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  rw [tiltFunctional_eq_one_add_chiSqDiv hπ_meas hπ_ov hmom]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ENNReal.toReal_nonneg) hp_pos.le

/-- Equality `Λ(γ) = 1 / E[π₀]` holds if and only if `w` is `P`-a.s. constant
(eq. (8)). -/
theorem tiltFunctional_eq_inv_responseRate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    tiltFunctional P π₀ w = 1 / ∫ ω, π₀ ω ∂P ↔ ∃ c : ℝ, ∀ᵐ ω ∂P, w ω = c := by
  let Q := piZeroWeightedLaw P π₀
  have hQ_prob := isProbabilityMeasure_piZeroWeightedLaw hπ_meas hπ_ov
  have hQt_prob := isProbabilityMeasure_tilted_piZeroWeightedLaw hπ_meas hπ_ov hmom
  have hχ_ne := chiSqDiv_tilted_piZeroWeightedLaw_ne_top hπ_meas hπ_ov hmom
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  rw [tiltFunctional_eq_one_add_chiSqDiv hπ_meas hπ_ov hmom, div_left_inj₀ hp_pos.ne',
    add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left hχ_ne, chiSqDiv_eq_zero_iff]
  constructor
  · intro hQt_eq
    have h1 : (Q.tilted (fun ω ↦ -w ω)).rnDeriv Q =ᵐ[Q] 1 := by
      dsimp only [Q]; rw [hQt_eq]; exact (piZeroWeightedLaw P π₀).rnDeriv_self
    let Z : ℝ := (∫ ω', π₀ ω' * exp (-w ω') ∂P) / ∫ ω', π₀ ω' ∂P
    have hZ_pos : 0 < Z := div_pos (integral_mul_exp_neg_pos hπ_ov hmom) hp_pos
    refine ⟨-Real.log Z, (absolutelyContinuous_piZeroWeightedLaw hπ_meas hπ_ov).ae_le ?_⟩
    filter_upwards [rnDeriv_tilted_piZeroWeightedLaw_ae hπ_meas hπ_ov hmom, h1] with ω hω₁ hω₂
    have hlog := congrArg Real.log ((div_eq_one_iff_eq hZ_pos.ne').mp
      ((ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Real.exp_pos _).le hZ_pos.le) zero_le_one).mp
        (by simpa only [Pi.one_apply, ENNReal.ofReal_one] using hω₁.symm.trans hω₂)))
    rw [Real.log_exp] at hlog; linarith
  · rintro ⟨c, hc⟩
    have hQ_ae : (fun ω ↦ -w ω) =ᵐ[Q] fun _ ↦ -c := by
      filter_upwards [(piZeroWeightedLaw_absolutelyContinuous P π₀).ae_le hc] with ω hω
      simp [hω]
    change Q.tilted (fun ω ↦ -w ω) = Q
    rw [tilted_congr hQ_ae, tilted_const]

end ChiSqDivergence

end Papers.arxiv_2610_14695
