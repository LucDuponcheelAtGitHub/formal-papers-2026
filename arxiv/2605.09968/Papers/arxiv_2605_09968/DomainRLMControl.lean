module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_09968.DomainRLM
public import Papers.arxiv_2605_09968.StateDependentStopping

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: RLM Control Applications

This module formalizes Section 6 of Debashis Guha's preprint *"Consolidation-Expansion Operator
Mechanics: A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **RLM Stopping Criteria**:
   - `rlmStoppingTime` and `rlmExpectedStoppingTime`, instantiating noiseless and bounded-noise
     stopping and operational excess-loss bounds (`rlm_stopping_noiseless`,
     `rlm_operational_stopping_noiseless`, `rlm_stopping_noisy`, `rlm_operational_stopping_noisy`).
2. **Accumulated Order-Gap & Consolidation Trigger**:
   - `rlmAccumulatedOrderGap` and `rlmConsolidationTrigger`, monotonicity properties, noiseless
     and bounded-noise geometric envelopes (`rlmAccumulatedOrderGap_le_of_noiseless_contraction`,
     `not_rlmConsolidationTrigger_of_norm_le`, `rlmAccumulatedOrderGap_le_of_bounded_noise`),
     and decision-facing Lipschitz scaling (`rlmAccumulatedDecisionOrderGap_le`).
3. **Concrete Contractive Stopping Witness**:
   - `rlm_finTwo_contractive_stopping_witness`: end-to-end witness on `EuclideanSpace ℝ (Fin 2)`
     discharging `rlm_stopping_noiseless`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 6 (`sec:recursive_intelligence`), Equations `\eqref{eq:rlm_stopping}` and
    `\eqref{eq:rlm_recurse}`: `rlmStoppingTime`, `rlmExpectedStoppingTime`,
    `rlm_stopping_noiseless`, `rlm_operational_stopping_noiseless`, `rlm_stopping_noisy`,
    `rlm_operational_stopping_noisy`, `rlmAccumulatedOrderGap`, `rlmConsolidationTrigger`,
    `rlmAccumulatedOrderGap_le_of_noiseless_contraction`, `not_rlmConsolidationTrigger_of_norm_le`,
    `rlmAccumulatedOrderGap_le_of_bounded_noise`, `rlmAccumulatedDecisionOrderGap_le`,
    `rlm_finTwo_contractive_stopping_witness`.

## Formalization Notes

- As in Theorems `thm:stopping_det`(iii) and `thm:stopping_hp`(ii)--(iii), starting the RLM
  stopping search after the containment burn-in $t_0 = w + T_0(r)$ ensures that the stopping window
  lies inside the local sensitivity ball.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### Section 6: Recursive Intelligence Control Applications -/

section RLMControl

/-- Empirical RLM windowed stopping time starting from `t₀`. -/
noncomputable def rlmStoppingTime {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) : ℕ :=
  stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P S e t w ω) ε

/-- Definitional unfolding of `rlmStoppingTime`. -/
theorem rlmStoppingTime_def {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    rlmStoppingTime Q P S e t₀ w ε ω =
      stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P S e t w ω) ε :=
  rfl

/-- Pointwise evaluation of `rlmStoppingTime`. -/
@[simp, grind =]
theorem rlmStoppingTime_apply {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    rlmStoppingTime Q P S e t₀ w ε ω =
      stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P S e t w ω) ε :=
  rfl

/-- Expected-gap RLM windowed stopping time starting from `t₀`. -/
noncomputable def rlmExpectedStoppingTime {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (S : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) : ℕ :=
  stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE S t w ω) ε

/-- Definitional unfolding of `rlmExpectedStoppingTime`. -/
theorem rlmExpectedStoppingTime_def {X E Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (μE : Measure E) (S : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    rlmExpectedStoppingTime Q P μE S t₀ w ε ω =
      stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE S t w ω) ε :=
  rfl

/-- Pointwise evaluation of `rlmExpectedStoppingTime`. -/
@[simp, grind =]
theorem rlmExpectedStoppingTime_apply {X E Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (μE : Measure E) (S : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    rlmExpectedStoppingTime Q P μE S t₀ w ε ω =
      stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE S t w ω) ε :=
  rfl

/-- Noiseless idempotent RLM stopping guarantee under `P_e(SStar) = SStar` a.s.: establishes
stopping-time attainment `t₀ ≤ barTau ≤ w + noiselessStopSteps ...` with window value at most
`ε`, monotone distance decay, and final-iterate bound `‖S barTau ω - SStar‖ ≤ ε / μ_sens`. -/
theorem rlm_stopping_noiseless {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L r μ_sens ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : 0 < r) (hμ : 0 < μ_sens) (hε0 : 0 < ε) (hεr : ε ≤ 2 * (ρ * L) * r)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (hnondeg : ∀ S ∈ Metric.closedBall SStar r, μ_sens * ‖S - SStar‖ ≤ ∫ e', orderGap Q P S e' ∂μE)
    (S : ℕ → Ω → X) (e : ℕ → Ω → E) (S₀ : X)
    (hstep : ∀ t ω, S (t + 1) ω = Q (P (e t ω) (S t ω))) (hS0 : ∀ ω, S 0 ω = S₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' SStar - SStar‖) μE)
    (hW_exp : ∫ e', ‖P e' SStar - SStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    let t₀ := w + containmentTime ‖S₀ - SStar‖ r ρ 0 (ρ * L)
    (∀ᵐ ω ∂μ,
      let barTau := rlmExpectedStoppingTime Q P μE S t₀ w ε ω
      t₀ ≤ barTau ∧ barTau ≤ w + noiselessStopSteps ‖S₀ - SStar‖ ε (ρ * L) ∧
      expectedOrderGapWindow Q P μE S barTau w ω ≤ ε) ∧
    (∀ᵐ ω ∂μ, ∀ s, ‖S (s + 1) ω - SStar‖ ≤ ‖S s ω - SStar‖) ∧
    (∀ᵐ ω ∂μ, ‖S (rlmExpectedStoppingTime Q P μE S t₀ w ε ω) ω - SStar‖ ≤ ε / μ_sens) := by
  have hγ_pos : 0 < ρ * L := by
    by_contra! hγ_le
    have : 2 * (ρ * L) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  have hT_le : w + containmentTime ‖S₀ - SStar‖ r ρ 0 (ρ * L) ≤
      w + noiselessStopSteps ‖S₀ - SStar‖ ε (ρ * L) :=
    Nat.add_le_add_left (containmentTime_le_noiselessStopSteps (norm_nonneg _) hγ_pos hγ1 hε0 hεr) w
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rlmExpectedStoppingTime_apply] using
      stopping_det_time_bound μ μE Q P hQ_fix hρ0 hL0 hγ1 hε0 hQ hP S e S₀ hstep hS0 he_meas
        he_law hW_int hW_exp hw (w + containmentTime ‖S₀ - SStar‖ r ρ 0 (ρ * L)) hT_le
  · exact stopping_det_monotone μ μE Q P hQ_fix hρ0 hγ1 hQ hP S e hstep he_meas he_law
      hW_int hW_exp
  · simpa only [rlmExpectedStoppingTime_apply] using
      stopping_det_suboptimality μ μE Q P hQ_fix hρ0 hL0 hγ1 hr hμ hε0 hεr hQ hP hnondeg
        S e S₀ hstep hS0 he_meas he_law hW_int hW_exp hw

/-- Operational noiseless excess-loss bound for RLM answer extraction `answer : X → Z` and loss
`ℓ : Z → ℝ` under local smoothness. -/
theorem rlm_operational_stopping_noiseless {X Z E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) (answer : X → Z) (ℓ : Z → ℝ)
    {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L r μ_sens ε Msm rsm : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : 0 < r) (hμ : 0 < μ_sens) (hε0 : 0 < ε) (hεr : ε ≤ 2 * (ρ * L) * r)
    (hMsm : 0 ≤ Msm) (hrsm : ε / μ_sens ≤ rsm)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (hnondeg : ∀ S ∈ Metric.closedBall SStar r, μ_sens * ‖S - SStar‖ ≤ ∫ e', orderGap Q P S e' ∂μE)
    (hsmooth : ∀ S ∈ Metric.closedBall SStar rsm,
      ℓ (answer S) - ℓ (answer SStar) ≤ (Msm / 2) * ‖S - SStar‖ ^ 2)
    (S : ℕ → Ω → X) (e : ℕ → Ω → E) (S₀ : X)
    (hstep : ∀ t ω, S (t + 1) ω = Q (P (e t ω) (S t ω))) (hS0 : ∀ ω, S 0 ω = S₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' SStar - SStar‖) μE)
    (hW_exp : ∫ e', ‖P e' SStar - SStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    let t₀ := w + containmentTime ‖S₀ - SStar‖ r ρ 0 (ρ * L)
    ∀ᵐ ω ∂μ, ℓ (answer (S (rlmExpectedStoppingTime Q P μE S t₀ w ε ω) ω)) -
        ℓ (answer SStar) ≤ (Msm / 2) * (ε / μ_sens) ^ 2 := by
  simpa only [rlmExpectedStoppingTime_apply] using
    operational_stopping_noiseless μ μE Q P answer ℓ hQ_fix hρ0 hL0 hγ1 hr hμ hε0 hεr
      hMsm hrsm hQ hP hnondeg hsmooth S e S₀ hstep hS0 he_meas he_law hW_int hW_exp hw

/-- High-probability empirical RLM stopping guarantee under bounded noise `W_e ≤ M` a.s. for an
`ℱ`-adapted RLM state process `S` driven by `ℱ t`-independent i.i.d. events `e t` of law `μE`:
proves `1 - δ ≤ μ.real (hpGoodEvent ...)` and on `hpGoodEvent`, stopping-time attainment, windowed
distance bound, and final-iterate suboptimality bound. -/
theorem rlm_stopping_noisy {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L M r μ_sens ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hγ1 : ρ * L < 1) (hμ : 0 < μ_sens) (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (hnondeg : ∀ S ∈ Metric.closedBall SStar r, μ_sens * ‖S - SStar‖ ≤ ∫ e', orderGap Q P S e' ∂μE)
    (S : ℕ → Ω → X) (e : ℕ → Ω → E) (S₀ : X)
    (hstep : ∀ t ω, S (t + 1) ω = Q (P (e t ω) (S t ω))) (hS0 : ∀ ω, S 0 ω = S₀)
    (hS_adapt : StronglyAdapted ℱ S) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' SStar - SStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖S₀ - SStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖S₀ - SStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope ‖S₀ - SStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖S₀ - SStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (S s ω) e' ∂μE
    let t₀ := w + containmentTime ‖S₀ - SStar‖ r ρ M (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P S e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P S e g w T₀ η →
      let hatTau := rlmStoppingTime Q P S e t₀ w ε ω
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P S e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖S s ω - SStar‖ ≤ (ε + η) / μ_sens ∧
      ‖S hatTau ω - SStar‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)) := by
  simpa only [rlmStoppingTime_apply] using
    stopping_hp μ ℱ μE Q P hQ_fix hρ0 hL0 hγ_pos hγ1 hμ hε hcompat hδ0 hδ1 hQ hP hnondeg
      S e S₀ hstep hS0 hS_adapt he_adapt he_indep he_law hogap_meas hW_bound hw hw_cond

/-- Operational noisy excess-loss bound for RLM answer extraction `answer : X → Z` and loss
`ℓ : Z → ℝ` under local smoothness for an `ℱ`-adapted trajectory driven by `ℱ t`-independent i.i.d.
events `e t` of law `μE`: proves `1 - δ ≤ μ.real (hpGoodEvent ...)` and the excess-loss bound on
`hpGoodEvent`. -/
theorem rlm_operational_stopping_noisy {X Z E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (answer : X → Z) (ℓ : Z → ℝ)
    {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L M r μ_sens ε δ Msm rsm : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hγ1 : ρ * L < 1) (hμ : 0 < μ_sens) (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hMsm : 0 ≤ Msm)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (hnondeg : ∀ S ∈ Metric.closedBall SStar r, μ_sens * ‖S - SStar‖ ≤ ∫ e', orderGap Q P S e' ∂μE)
    (hsmooth : ∀ S ∈ Metric.closedBall SStar rsm,
      ℓ (answer S) - ℓ (answer SStar) ≤ (Msm / 2) * ‖S - SStar‖ ^ 2)
    (S : ℕ → Ω → X) (e : ℕ → Ω → E) (S₀ : X)
    (hstep : ∀ t ω, S (t + 1) ω = Q (P (e t ω) (S t ω))) (hS0 : ∀ ω, S 0 ω = S₀)
    (hS_adapt : StronglyAdapted ℱ S) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' SStar - SStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖S₀ - SStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖S₀ - SStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w)
    (hrsm : (ε + hpConcentrationRadius (hpEnvelope ‖S₀ - SStar‖ ρ L M) w
      ((w + hpStopSteps ‖S₀ - SStar‖ ε ρ L M : ℕ) : ℝ) δ) / μ_sens +
      ρ * M / (1 - ρ * L) ≤ rsm) :
    let K := hpEnvelope ‖S₀ - SStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖S₀ - SStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (S s ω) e' ∂μE
    let t₀ := w + containmentTime ‖S₀ - SStar‖ r ρ M (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P S e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P S e g w T₀ η →
      let hatTau := rlmStoppingTime Q P S e t₀ w ε ω
      ℓ (answer (S hatTau ω)) - ℓ (answer SStar) ≤
        (Msm / 2) * ((ε + η) / μ_sens + ρ * M / (1 - ρ * L)) ^ 2) := by
  simpa only [rlmStoppingTime_apply] using
    operational_stopping_noisy μ ℱ μE Q P answer ℓ hQ_fix hρ0 hL0 hγ_pos hγ1 hμ hε hcompat
      hδ0 hδ1 hMsm hQ hP hnondeg hsmooth S e S₀ hstep hS0 hS_adapt he_adapt he_indep he_law
      hogap_meas hW_bound hw hw_cond hrsm

/-- Accumulated order-gap over steps `τ, ..., t`. -/
noncomputable def rlmAccumulatedOrderGap {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico τ (t + 1), orderGap Q P (S i) (e i)

/-- Definitional unfolding of `rlmAccumulatedOrderGap`. -/
theorem rlmAccumulatedOrderGap_def {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) :
    rlmAccumulatedOrderGap Q P S e τ t =
      ∑ i ∈ Finset.Ico τ (t + 1), orderGap Q P (S i) (e i) :=
  rfl

/-- Pointwise evaluation of `rlmAccumulatedOrderGap`. -/
@[simp, grind =]
theorem rlmAccumulatedOrderGap_apply {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) :
    rlmAccumulatedOrderGap Q P S e τ t =
      ∑ i ∈ Finset.Ico τ (t + 1), orderGap Q P (S i) (e i) :=
  rfl

/-- Consolidation-scheduling trigger predicate `c < rlmAccumulatedOrderGap Q P S e τ t`. -/
def rlmConsolidationTrigger {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) (c : ℝ) : Prop :=
  c < rlmAccumulatedOrderGap Q P S e τ t

/-- Definitional unfolding of `rlmConsolidationTrigger`. -/
theorem rlmConsolidationTrigger_def {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) (c : ℝ) :
    rlmConsolidationTrigger Q P S e τ t c ↔ c < rlmAccumulatedOrderGap Q P S e τ t :=
  Iff.rfl

/-- Equivalence characterization of `rlmConsolidationTrigger`. -/
@[simp, grind =]
theorem rlmConsolidationTrigger_iff {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) (c : ℝ) :
    rlmConsolidationTrigger Q P S e τ t c ↔ c < rlmAccumulatedOrderGap Q P S e τ t :=
  Iff.rfl

/-- Nonnegativity of `rlmAccumulatedOrderGap`. -/
theorem rlmAccumulatedOrderGap_nonneg {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) :
    0 ≤ rlmAccumulatedOrderGap Q P S e τ t :=
  Finset.sum_nonneg fun _ _ ↦ orderGap_nonneg _ _ _ _

/-- Monotonicity of `rlmAccumulatedOrderGap` in the upper time index `t`. -/
theorem rlmAccumulatedOrderGap_mono_right {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) {τ t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    rlmAccumulatedOrderGap Q P S e τ t₁ ≤ rlmAccumulatedOrderGap Q P S e τ t₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
    fun _ _ _ ↦ orderGap_nonneg _ _ _ _

/-- Antitonicity of `rlmAccumulatedOrderGap` in the starting consolidation step `τ`. -/
theorem rlmAccumulatedOrderGap_anti_left {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) {τ₁ τ₂ t : ℕ} (hτ : τ₁ ≤ τ₂) :
    rlmAccumulatedOrderGap Q P S e τ₂ t ≤ rlmAccumulatedOrderGap Q P S e τ₁ t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hτ)
    fun _ _ _ ↦ orderGap_nonneg _ _ _ _

/-- Incremental step formula for `rlmAccumulatedOrderGap` when `τ ≤ t + 1`. -/
theorem rlmAccumulatedOrderGap_succ_eq {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) {τ t : ℕ} (hτ : τ ≤ t + 1) :
    rlmAccumulatedOrderGap Q P S e τ (t + 1) =
      rlmAccumulatedOrderGap Q P S e τ t + orderGap Q P (S (t + 1)) (e (t + 1)) := by
  rw [rlmAccumulatedOrderGap_def, rlmAccumulatedOrderGap_def, Finset.sum_Ico_succ_top hτ]

/-- Monotonicity of `rlmConsolidationTrigger` in `t`. -/
theorem rlmConsolidationTrigger_mono {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (S : ℕ → X) (e : ℕ → E) {τ t₁ t₂ : ℕ} {c : ℝ}
    (ht : t₁ ≤ t₂) (h : rlmConsolidationTrigger Q P S e τ t₁ c) :
    rlmConsolidationTrigger Q P S e τ t₂ c :=
  h.trans_le (rlmAccumulatedOrderGap_mono_right Q P S e ht)

private lemma sum_range_pow_eq {γ : ℝ} (hγ1 : γ < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, γ ^ k = (1 - γ ^ m) / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; field_simp; ring

private lemma sum_Ico_geom_eq {γ R : ℝ} (hγ1 : γ < 1) (τ t : ℕ) :
    ∑ i ∈ Finset.Ico τ (t + 1), 2 * γ ^ (i - τ + 1) * R =
      2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * R := by
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (t + 1 - τ), 2 * γ ^ (τ + k - τ + 1) * R
      = (2 * γ * R) * ∑ k ∈ Finset.range (t + 1 - τ), γ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left, pow_succ]; ring
    _ = 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * R := by
        rw [sum_range_pow_eq hγ1]; ring

/-- Monotone geometric order-gap decay and closed-form accumulated order-gap bounds under noiseless
contraction (`γ = ρ * L < 1`). -/
theorem rlmAccumulatedOrderGap_le_of_noiseless_contraction {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (S : ℕ → X) (e : ℕ → E)
    (hstep : ∀ i, S (i + 1) = Q (P (e i) (S i)))
    (hP_fix : ∀ i, P (e i) SStar = SStar) (τ t : ℕ) :
    (∀ i, τ ≤ i → orderGap Q P (S i) (e i) ≤ 2 * (ρ * L) ^ (i - τ + 1) * ‖S τ - SStar‖) ∧
    rlmAccumulatedOrderGap Q P S e τ t ≤
      2 * (ρ * L) * ((1 - (ρ * L) ^ (t + 1 - τ)) / (1 - ρ * L)) * ‖S τ - SStar‖ ∧
    rlmAccumulatedOrderGap Q P S e τ t ≤ (2 * (ρ * L) / (1 - ρ * L)) * ‖S τ - SStar‖ := by
  set γ : ℝ := ρ * L
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpath_step : ∀ s, ‖S (s + 1) - SStar‖ ≤ γ * ‖S s - SStar‖ + ρ * 0 := fun s ↦ by
    rw [hstep s, mul_zero, add_zero]
    have h := norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s)) (S s)
    rwa [hP_fix s, sub_self, norm_zero, mul_zero, add_zero] at h
  have hdecay : ∀ i, τ ≤ i → orderGap Q P (S i) (e i) ≤ 2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ := by
    intro i hi
    have hdist := geom_path_bound_from S SStar hγ0 hγ1 hpath_step τ (i - τ)
    rw [Nat.add_sub_of_le hi, mul_zero, zero_mul, add_zero] at hdist
    have hgap := orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP (e i)) (S i)
    rw [hP_fix i, sub_self, norm_zero, mul_zero, add_zero] at hgap
    calc orderGap Q P (S i) (e i)
        ≤ 2 * γ * ‖S i - SStar‖ := hgap
      _ ≤ 2 * γ * (γ ^ (i - τ) * ‖S τ - SStar‖) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ := by rw [pow_succ]; ring
  have hsum : rlmAccumulatedOrderGap Q P S e τ t ≤
      2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖ := by
    rw [rlmAccumulatedOrderGap_def]
    by_cases hτt : τ ≤ t + 1
    · calc ∑ i ∈ Finset.Ico τ (t + 1), orderGap Q P (S i) (e i)
          ≤ ∑ i ∈ Finset.Ico τ (t + 1), 2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ :=
            Finset.sum_le_sum fun i hi ↦ hdecay i (Finset.mem_Ico.mp hi).1
        _ = 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖ :=
            sum_Ico_geom_eq hγ1 τ t
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have hdiv0 : 0 ≤ (1 - γ ^ (t + 1 - τ)) / (1 - γ) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ0 hγ1.le)) h1γ.le
      positivity
  have hunif : 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖ ≤
      (2 * γ / (1 - γ)) * ‖S τ - SStar‖ := by
    have hfrac : (1 - γ ^ (t + 1 - τ)) / (1 - γ) ≤ 1 / (1 - γ) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 _)) h1γ.le
    calc 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖
        ≤ 2 * γ * (1 / (1 - γ)) * ‖S τ - SStar‖ := by gcongr
      _ = (2 * γ / (1 - γ)) * ‖S τ - SStar‖ := by ring
  exact ⟨hdecay, hsum, hsum.trans hunif⟩

/-- When `(2 * (ρ * L) / (1 - ρ * L)) * ‖S τ - SStar‖ ≤ c`, the consolidation trigger never
fires on the interval `[τ, t]`. -/
theorem not_rlmConsolidationTrigger_of_norm_le {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L c : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (S : ℕ → X) (e : ℕ → E)
    (hstep : ∀ i, S (i + 1) = Q (P (e i) (S i)))
    (hP_fix : ∀ i, P (e i) SStar = SStar) (τ t : ℕ)
    (hc : (2 * (ρ * L) / (1 - ρ * L)) * ‖S τ - SStar‖ ≤ c) :
    ¬ rlmConsolidationTrigger Q P S e τ t c := by
  rw [rlmConsolidationTrigger_iff, not_lt]
  exact ((rlmAccumulatedOrderGap_le_of_noiseless_contraction Q P hQ_fix hρ0 hL0 hγ1 hQ hP S e
    hstep hP_fix τ t).2.2).trans hc

/-- Bounded-noise accumulated order-gap bound under `∀ i, ‖P (e i) SStar - SStar‖ ≤ M`:
`rlmAccumulatedOrderGap Q P S e τ t ≤ (2 * γ / (1 - γ)) * ‖S τ - SStar‖ + (t + 1 - τ) * B_floor`.
-/
theorem rlmAccumulatedOrderGap_le_of_bounded_noise {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) {SStar : X} (hQ_fix : Q SStar = SStar)
    {ρ L M : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hM0 : 0 ≤ M)
    (hQ : ∀ S₁ S₂, ‖Q S₁ - Q S₂‖ ≤ ρ * ‖S₁ - S₂‖)
    (hP : ∀ e' S₁ S₂, ‖P e' S₁ - P e' S₂‖ ≤ L * ‖S₁ - S₂‖)
    (S : ℕ → X) (e : ℕ → E)
    (hstep : ∀ i, S (i + 1) = Q (P (e i) (S i)))
    (hP_bound : ∀ i, ‖P (e i) SStar - SStar‖ ≤ M) (τ t : ℕ) :
    rlmAccumulatedOrderGap Q P S e τ t ≤
      (2 * (ρ * L) / (1 - ρ * L)) * ‖S τ - SStar‖ +
        ((t + 1 - τ : ℕ) : ℝ) * boundedNoiseFloor ρ L M := by
  set γ : ℝ := ρ * L
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpath_step : ∀ s, ‖S (s + 1) - SStar‖ ≤ γ * ‖S s - SStar‖ + ρ * M := fun s ↦ by
    rw [hstep s]
    calc ‖Q (P (e s) (S s)) - SStar‖
        ≤ γ * ‖S s - SStar‖ + ρ * ‖P (e s) SStar - SStar‖ :=
          norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s)) (S s)
      _ ≤ γ * ‖S s - SStar‖ + ρ * M := by gcongr; exact hP_bound s
  have hterm : ∀ i, τ ≤ i → orderGap Q P (S i) (e i) ≤
      2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ + boundedNoiseFloor ρ L M := by
    intro i hi
    have hdist := geom_path_bound_from S SStar hγ0 hγ1 hpath_step τ (i - τ)
    rw [Nat.add_sub_of_le hi] at hdist
    have hfrac : (1 - γ ^ (i - τ)) / (1 - γ) ≤ 1 / (1 - γ) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 _)) h1γ.le
    have hdist' : ‖S i - SStar‖ ≤ γ ^ (i - τ) * ‖S τ - SStar‖ + ρ * M / (1 - γ) := by
      calc ‖S i - SStar‖
          ≤ γ ^ (i - τ) * ‖S τ - SStar‖ + ρ * M * ((1 - γ ^ (i - τ)) / (1 - γ)) := hdist
        _ ≤ γ ^ (i - τ) * ‖S τ - SStar‖ + ρ * M * (1 / (1 - γ)) := by gcongr
        _ = γ ^ (i - τ) * ‖S τ - SStar‖ + ρ * M / (1 - γ) := by ring
    have hgap := orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP (e i)) (S i)
    calc orderGap Q P (S i) (e i)
        ≤ 2 * γ * ‖S i - SStar‖ + (1 + ρ) * ‖P (e i) SStar - SStar‖ := hgap
      _ ≤ 2 * γ * (γ ^ (i - τ) * ‖S τ - SStar‖ + ρ * M / (1 - γ)) + (1 + ρ) * M := by
          gcongr; exact hP_bound i
      _ = 2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ + boundedNoiseFloor ρ L M := by
          rw [boundedNoiseFloor_def, pow_succ]; dsimp only [γ]; ring
  rw [rlmAccumulatedOrderGap_def]
  by_cases hτt : τ ≤ t + 1
  · calc ∑ i ∈ Finset.Ico τ (t + 1), orderGap Q P (S i) (e i)
        ≤ ∑ i ∈ Finset.Ico τ (t + 1),
            (2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖ + boundedNoiseFloor ρ L M) :=
          Finset.sum_le_sum fun i hi ↦ hterm i (Finset.mem_Ico.mp hi).1
      _ = (∑ i ∈ Finset.Ico τ (t + 1), 2 * γ ^ (i - τ + 1) * ‖S τ - SStar‖) +
            ((t + 1 - τ : ℕ) : ℝ) * boundedNoiseFloor ρ L M := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖ +
            ((t + 1 - τ : ℕ) : ℝ) * boundedNoiseFloor ρ L M := by
          rw [sum_Ico_geom_eq hγ1 τ t]
      _ ≤ (2 * γ / (1 - γ)) * ‖S τ - SStar‖ + ((t + 1 - τ : ℕ) : ℝ) * boundedNoiseFloor ρ L M := by
          have hfrac : (1 - γ ^ (t + 1 - τ)) / (1 - γ) ≤ 1 / (1 - γ) :=
            div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 _)) h1γ.le
          have hle : 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖ ≤
              (2 * γ / (1 - γ)) * ‖S τ - SStar‖ := by
            calc 2 * γ * ((1 - γ ^ (t + 1 - τ)) / (1 - γ)) * ‖S τ - SStar‖
                ≤ 2 * γ * (1 / (1 - γ)) * ‖S τ - SStar‖ := by gcongr
              _ = (2 * γ / (1 - γ)) * ‖S τ - SStar‖ := by ring
          linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, show t + 1 - τ = 0 by omega,
      Nat.cast_zero, zero_mul, add_zero]
    positivity

/-- Decision-facing accumulated order-gap bound for a `K_ans`-Lipschitz answer extractor
`answer : X → Z`. -/
theorem rlmAccumulatedDecisionOrderGap_le {X Z E : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z]
    (Q : X → X) (P : E → X → X) {answer : X → Z} {K_ans : ℝ≥0}
    (hans : LipschitzWith K_ans answer) (S : ℕ → X) (e : ℕ → E) (τ t : ℕ) :
    ∑ i ∈ Finset.Ico τ (t + 1), decisionOrderGap Q P answer (S i) (e i) ≤
      (K_ans : ℝ) * rlmAccumulatedOrderGap Q P S e τ t := by
  rw [rlmAccumulatedOrderGap_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ decisionOrderGap_le_of_lipschitz Q P hans (S i) (e i)

private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- End-to-end concrete contractive RLM stopping witness on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms: `Q = (3/4) P_M + (1/2) P_{Mᗮ}` (`ρ = 3/4`) and `P_e = I ± (1/4) R_skew`
(`L = 5/4`, `γ = 15/16 < 1`) satisfy `orderGap Q P S e = (1/16) * ‖S‖` everywhere and discharge
`rlm_stopping_noiseless`. -/
theorem rlm_finTwo_contractive_stopping_witness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e : ℕ → Ω → Bool) (he_meas : ∀ t, AEMeasurable (e t) μ)
    (he_law : ∀ t, Measure.map (e t) μ = ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool))
    (S₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      Q 0 = 0 ∧
      (∀ t ω, S 0 ω = S₀ ∧ S (t + 1) ω = Q (P (e t ω) (S t ω))) ∧
      (∀ᵐ ω ∂μ, ‖S (rlmExpectedStoppingTime Q P ((2 : ℝ≥0∞)⁻¹ • Measure.count) S
        (1 + containmentTime ‖S₀‖ 2 (3 / 4) 0 (15 / 16)) 1 (1 / 16) ω) ω‖ ≤ 1) := by
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Submodule ℝ X₂ := Submodule.span ℝ {b 0}
  let Q_op : X₂ →L[ℝ] X₂ := (3 / 4 : ℝ) • M.starProjection + (1 / 2 : ℝ) • Mᗮ.starProjection
  let R_skew : X₂ →L[ℝ] X₂ := (1 / 4 : ℝ) •
    (ContinuousLinearMap.smulRight (innerSL ℝ (b 0)) (b 1) -
      ContinuousLinearMap.smulRight (innerSL ℝ (b 1)) (b 0))
  let e_add : Bool → (X₂ →L[ℝ] X₂) := fun c ↦ if c then R_skew else -R_skew
  let P : Bool → X₂ → X₂ := fun c ↦ rlmLinearExpansion 0 (e_add c)
  let S : ℕ → Ω → X₂ := fun t ω ↦ opMechTrajectory Q_op P (fun k ↦ e k ω) S₀ t
  have hμ_prob := isProbabilityMeasure_boolUniformMeasure
  have hb0_orth : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hQ_fix : Q_op 0 = 0 := map_zero Q_op
  have hQ_lip : ∀ S₁ S₂ : X₂, ‖Q_op S₁ - Q_op S₂‖ ≤ (3 / 4 : ℝ) * ‖S₁ - S₂‖ := by
    intro S₁ S₂; rw [← map_sub]; set x := S₁ - S₂
    have horth : ⟪(3 / 4 : ℝ) • M.starProjection x, (1 / 2 : ℝ) • Mᗮ.starProjection x⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        M.inner_right_of_mem_orthogonal (M.starProjection_apply_mem x)
          (Mᗮ.starProjection_apply_mem x), mul_zero, mul_zero]
    have hsq : ‖Q_op x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖x‖) ^ 2 := by
      change ‖(3 / 4 : ℝ) • M.starProjection x + (1 / 2 : ℝ) • Mᗮ.starProjection x‖ ^ 2 ≤ _
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      have h1 : ((3 / 4 : ℝ) * ‖M.starProjection x‖) ^ 2 =
          (9 / 16 : ℝ) * ‖M.starProjection x‖ ^ 2 := by ring
      have h2 : ((1 / 2 : ℝ) * ‖Mᗮ.starProjection x‖) ^ 2 ≤
          (9 / 16 : ℝ) * ‖Mᗮ.starProjection x‖ ^ 2 := by nlinarith [sq_nonneg ‖Mᗮ.starProjection x‖]
      have h3 : ((3 / 4 : ℝ) * ‖x‖) ^ 2 = (9 / 16 : ℝ) * ‖x‖ ^ 2 := by ring
      rw [h1, h3, M.norm_sq_eq_add_norm_sq_starProjection x]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hR_coord : ∀ x : X₂,
      R_skew x 0 = -(1 / 4 : ℝ) * x 1 ∧ R_skew x 1 = (1 / 4 : ℝ) * x 0 := fun x ↦ by
    have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by
      simp [b, EuclideanSpace.basisFun_apply]
    have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by
      simp [b, EuclideanSpace.basisFun_apply]
    have hi0 : ⟪b 0, x⟫_ℝ = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    have hi1 : ⟪b 1, x⟫_ℝ = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
    refine ⟨?_, ?_⟩
    · have h0 : R_skew x 0 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 0 - x 1 * (b 0 : X₂) 0) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h0, h01.1, h10.1]; ring
    · have h1 : R_skew x 1 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 1 - x 1 * (b 0 : X₂) 1) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h1, h01.2, h10.2]; ring
  have hR_norm : ∀ x : X₂, ‖R_skew x‖ = (1 / 4 : ℝ) * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, (hR_coord x).1, (hR_coord x).2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hP_lip : ∀ c S₁ S₂, ‖P c S₁ - P c S₂‖ ≤ (5 / 4 : ℝ) * ‖S₁ - S₂‖ := fun c S₁ S₂ ↦ by
    have hec : ‖e_add c‖ ≤ 1 / 4 := by
      have hR : ‖R_skew‖ ≤ 1 / 4 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ (hR_norm x).le
      dsimp only [e_add]; split_ifs <;> [exact hR; simpa using hR]
    exact (norm_rlmLinearExpansion_sub_le 0 (e_add c) S₁ S₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hcomm_norm : ∀ x : X₂, ‖commutatorJacobian Q_op R_skew x‖ = (1 / 16 : ℝ) * ‖x‖ := by
    intro x
    have hQ_eq : Q_op =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X₂ + (1 / 4 : ℝ) • M.starProjection :=
      ContinuousLinearMap.ext fun y ↦ by
        have hid := M.starProjection_add_starProjection_orthogonal y
        simp only [Q_op, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        have hsmul : (1 / 2 : ℝ) • y =
            (1 / 2 : ℝ) • (M.starProjection y + Mᗮ.starProjection y) := by
          rw [hid]
        rw [hsmul, smul_add]
        module
    have hcomm_eq : commutatorJacobian Q_op R_skew x =
        (1 / 4 : ℝ) • commutatorJacobian M.starProjection R_skew x := by
      rw [hQ_eq]
      simp only [commutatorJacobian_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, map_smul, smul_sub]
      module
    have hP_b0 : M.starProjection (b 0) = b 0 :=
      M.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))
    have hP_b1 : M.starProjection (b 1) = 0 := by
      rw [M.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      intro u hu; rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
      rw [inner_smul_left, RCLike.conj_to_real, hb0_orth, mul_zero]
    have hrepr : ∀ y : X₂, y = ⟪b 0, y⟫_ℝ • b 0 + ⟪b 1, y⟫_ℝ • b 1 := fun y ↦ by
      have hr := b.sum_repr' y; rw [Fin.sum_univ_two] at hr; exact hr.symm
    have hPx : M.starProjection x = x 0 • b 0 := by
      conv_lhs => rw [hrepr x, map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero, add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0]
    have hPRx : M.starProjection (R_skew x) = (-(1 / 4 : ℝ) * x 1) • b 0 := by
      conv_lhs => rw [hrepr (R_skew x), map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero,
        add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ (R_skew x) 0, (hR_coord x).1]
    have hRb0 : R_skew (b 0) = (1 / 4 : ℝ) • b 1 := by
      simp [R_skew, b.norm_eq_one 0]
    have hRPx : R_skew (M.starProjection x) = ((1 / 4 : ℝ) * x 0) • b 1 := by
      rw [hPx, map_smul, hRb0, smul_smul]; ring_nf
    have hinner_sq : ‖commutatorJacobian M.starProjection R_skew x‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [commutatorJacobian_apply, hPRx, hRPx, mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
      have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
      have hc0 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 0 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 0 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 0 := rfl
      have hc1 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 1 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 1 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, h01.1, h01.2, h10.1, h10.2]
      ring
    rw [hcomm_eq, norm_smul, Real.norm_of_nonneg (by norm_num),
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hinner_sq]
    ring
  have hogap_eq : ∀ x : X₂, ∀ c : Bool, orderGap Q_op P x c = (1 / 16 : ℝ) * ‖x‖ := fun x c ↦ by
    rw [orderGap_eq_norm]
    have hlin : Q_op (P c x) - P c (Q_op x) = commutatorJacobian Q_op (e_add c) x := by
      simp only [P, rlmLinearExpansion_def, sub_zero, zero_add, map_add,
        ContinuousLinearMap.id_apply, commutatorJacobian_apply, add_apply]
      abel
    rw [hlin]; dsimp only [e_add]; split_ifs
    · exact hcomm_norm x
    · rw [show commutatorJacobian Q_op (-R_skew) x = -commutatorJacobian Q_op R_skew x by
        simp only [commutatorJacobian_apply, neg_apply, map_neg]; abel, norm_neg]
      exact hcomm_norm x
  have hnondeg : ∀ x ∈ Metric.closedBall (0 : X₂) 2,
      (1 / 16 : ℝ) * ‖x - 0‖ ≤ ∫ c, orderGap Q_op P x c ∂boolUniformMeasure := fun x _ ↦ by
    simp_rw [hogap_eq, integral_const, probReal_univ, one_smul, sub_zero, le_rfl]
  have hW_exp : ∫ c, ‖P c 0 - 0‖ ∂boolUniformMeasure ≤ 0 := by
    have h0 : ∀ c, ‖P c 0 - 0‖ = 0 := fun c ↦ by simp [P]
    simp_rw [h0, integral_zero, le_rfl]
  have hstop := rlm_stopping_noiseless μ boolUniformMeasure Q_op P hQ_fix (ρ := 3 / 4) (L := 5 / 4)
    (r := 2) (μ_sens := 1 / 16) (ε := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ_lip hP_lip hnondeg
    S e S₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl) he_meas he_law Integrable.of_finite hW_exp
    (w := 1) Nat.one_pos
  refine ⟨Q_op, P, S, hQ_fix, fun t ω ↦ ⟨rfl, rfl⟩, ?_⟩
  filter_upwards [hstop.2.2] with ω hω
  have hnorm_eq : ‖S₀‖ = ‖S₀ - 0‖ := by rw [sub_zero]
  have hγ_eq : (3 / 4 : ℝ) * (5 / 4 : ℝ) = 15 / 16 := by norm_num
  have hdiv_eq : (1 / 16 : ℝ) / (1 / 16 : ℝ) = 1 := by norm_num
  change ‖S (rlmExpectedStoppingTime (⇑Q_op) P boolUniformMeasure S
    (1 + containmentTime ‖S₀‖ 2 (3 / 4) 0 (15 / 16)) 1 (1 / 16) ω) ω‖ ≤ 1
  rw [hnorm_eq, ← hγ_eq]
  simpa [sub_zero, hdiv_eq] using hω

end RLMControl

end Papers.arxiv_2605_09968
