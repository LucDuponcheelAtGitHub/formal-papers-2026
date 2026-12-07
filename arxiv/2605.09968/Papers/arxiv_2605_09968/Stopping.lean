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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2605_09968.Framework

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Windowed Stopping & Conditional Bridges

This module formalizes the windowed stopping rules, canonical `WithTop ℕ` stopping times,
noiseless stopping guarantees, and conditional-expectation bridges of Section 4.7 (and Section 4.8
kernel conditioning) of Debashis Guha's preprint *"Consolidation-Expansion Operator Mechanics:
A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Windowed Order-Gaps and Stopping Times (Section 4.7)**:
   - `expectedOrderGapWindow`, `empiricalOrderGapWindow`, and `stoppingTimeFrom` (with
     `le_stoppingTimeFrom`, `stoppingTimeFrom_le`, and `apply_stoppingTimeFrom_le`).
   - `stoppingTimeWithTopFrom`, `stoppingTimeWithTopFrom_eq_coe`, and
     `stoppingTimeWithTopFrom_eq_top_iff`.
   - `expectedStoppingTimeWithTop` (`expectedStoppingTimeWithTop_eq_coe`) and
     `empiricalStoppingTimeWithTop` (`empiricalStoppingTimeWithTop_eq_coe`).
   - `stronglyAdapted_expectedOrderGapWindow`, `stronglyAdapted_empiricalOrderGapWindow`,
     `isStoppingTime_expectedStoppingTimeWithTop`, and
     `isStoppingTime_empiricalStoppingTimeWithTop`.
2. **Noiseless Stopping Guarantees (Section 4.7)**:
   - `noiselessStopSteps`, `noiselessStopSteps_of_le`, and `noiselessStopSteps_eq_ceil`.
   - `integral_orderGap_le_of_ae_bound`, `geom_mul_le_of_ceil`,
     `geom_decay_le_of_containmentTime`, `geom_path_bound_from`, and `geom_path_uniform_bound`.
   - `stopping_det_eq_w_of_two_mul_gamma_le`, `stopping_det_eq_w_of_degenerate`,
     `containmentTime_le_noiselessStopSteps`, `stopping_det_time_bound`, `stopping_det_monotone`,
     `stopping_det_suboptimality`, `stopping_det_suboptimality_of_init_mem`, and
     `operational_stopping_noiseless`.
3. **Conditional-Expectation Bridges (Sections 4.7--4.8)**:
   - `state_dependent_cond_bridge` and `iid_cond_bridge`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.7 (`sec:theory_stopping`), Equations `\eqref{eq:expected_window}` and
    `\eqref{eq:realized_window}`, and lines 1103--1106 (adaptedness and stopping-time property):
    `expectedOrderGapWindow`, `empiricalOrderGapWindow`, `stoppingTimeFrom`,
    `stoppingTimeWithTopFrom`, `expectedStoppingTimeWithTop`, `empiricalStoppingTimeWithTop`,
    `stronglyAdapted_expectedOrderGapWindow`, `stronglyAdapted_empiricalOrderGapWindow`,
    `isStoppingTime_expectedStoppingTimeWithTop`, `isStoppingTime_empiricalStoppingTimeWithTop`.
  - Section 4.7, Theorem `thm:stopping_det` (Equation `\eqref{eq:stop_time_det}`, lines 1169--1170)
    and noiseless part of Corollary `cor:op_stopping`:
    `noiselessStopSteps`, `stopping_det_eq_w_of_two_mul_gamma_le`,
    `stopping_det_eq_w_of_degenerate`, `containmentTime_le_noiselessStopSteps`,
    `stopping_det_time_bound`, `stopping_det_monotone`, `stopping_det_suboptimality`,
    `stopping_det_suboptimality_of_init_mem`, `operational_stopping_noiseless`.
  - Sections 4.7--4.8 (`thm:stopping_hp` and `thm:stopping_cond` conditional expectation $g_s$):
    `state_dependent_cond_bridge`, `iid_cond_bridge`.

## Formalization Notes

- In Theorem `thm:stopping_det`(iii), the upper bound $\bar\tau_\varepsilon \leq w + N_\varepsilon$
  combines with $N_\varepsilon \geq T_0^{\mathrm{det}}(r)$ rather than lower-bounding
  $\bar\tau_\varepsilon - w \geq T_0^{\mathrm{det}}(r)$ when $R_0 > r$. Starting the stopping
  search after burn-in $t_0 = w + T_0^{\mathrm{det}}(r)$ (`stopping_det_suboptimality`,
  `operational_stopping_noiseless`) or initializing inside $\overline{B}(\theta^\star, r)$
  (`stopping_det_suboptimality_of_init_mem`) ensures the stopping window lies inside the local
  sensitivity ball.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### Section 4.7: Windowed Order-Gaps and Stopping Rules -/

section WindowedStopping

/-- Expected order-gap averaged over the trailing window `[t - w, t - 1]`. -/
noncomputable def expectedOrderGapWindow {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E)
    (θ : ℕ → Ω → X) (t w : ℕ) (ω : Ω) : ℝ :=
  ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, ∫ e', orderGap Q P (θ s ω) e' ∂μE

/-- Definitional unfolding of `expectedOrderGapWindow`. -/
theorem expectedOrderGapWindow_def {X E Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : ℕ → Ω → X) (t w : ℕ) (ω : Ω) :
    expectedOrderGapWindow Q P μE θ t w ω =
      ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, ∫ e', orderGap Q P (θ s ω) e' ∂μE := rfl

/-- Pointwise evaluation formula for `expectedOrderGapWindow`. -/
@[simp, grind =]
theorem expectedOrderGapWindow_apply {X E Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : ℕ → Ω → X) (t w : ℕ) (ω : Ω) :
    expectedOrderGapWindow Q P μE θ t w ω =
      ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, ∫ e', orderGap Q P (θ s ω) e' ∂μE := rfl

/-- Empirical order-gap averaged over the trailing window `[t - w, t - 1]`. -/
noncomputable def empiricalOrderGapWindow {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (t w : ℕ) (ω : Ω) : ℝ :=
  ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, orderGap Q P (θ s ω) (e s ω)

/-- Definitional unfolding of `empiricalOrderGapWindow`. -/
theorem empiricalOrderGapWindow_def {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (t w : ℕ) (ω : Ω) :
    empiricalOrderGapWindow Q P θ e t w ω =
      ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, orderGap Q P (θ s ω) (e s ω) := rfl

/-- Pointwise evaluation formula for `empiricalOrderGapWindow`. -/
@[simp, grind =]
theorem empiricalOrderGapWindow_apply {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (t w : ℕ) (ω : Ω) :
    empiricalOrderGapWindow Q P θ e t w ω =
      ((w : ℝ)⁻¹) * ∑ s ∈ Finset.Ico (t - w) t, orderGap Q P (θ s ω) (e s ω) := rfl

/-- First time `t ≥ t₀` at which the scalar signal `f t` drops to or below threshold `ε`. -/
noncomputable def stoppingTimeFrom (t₀ : ℕ) (f : ℕ → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | t₀ ≤ t ∧ f t ≤ ε}

/-- Definitional unfolding of `stoppingTimeFrom`. -/
theorem stoppingTimeFrom_def (t₀ : ℕ) (f : ℕ → ℝ) (ε : ℝ) :
    stoppingTimeFrom t₀ f ε = sInf {t : ℕ | t₀ ≤ t ∧ f t ≤ ε} := rfl

/-- Evaluation formula for `stoppingTimeFrom`. -/
@[simp, grind =]
theorem stoppingTimeFrom_apply (t₀ : ℕ) (f : ℕ → ℝ) (ε : ℝ) :
    stoppingTimeFrom t₀ f ε = sInf {t : ℕ | t₀ ≤ t ∧ f t ≤ ε} := rfl

/-- If `{t | t₀ ≤ t ∧ f t ≤ ε}` is nonempty, then `t₀ ≤ stoppingTimeFrom t₀ f ε`. -/
theorem le_stoppingTimeFrom {t₀ : ℕ} {f : ℕ → ℝ} {ε : ℝ}
    (h : ∃ t, t₀ ≤ t ∧ f t ≤ ε) : t₀ ≤ stoppingTimeFrom t₀ f ε :=
  (Nat.sInf_mem (s := {t : ℕ | t₀ ≤ t ∧ f t ≤ ε}) h).1

/-- If `t₀ ≤ t` and `f t ≤ ε`, then `stoppingTimeFrom t₀ f ε ≤ t`. -/
theorem stoppingTimeFrom_le {t₀ : ℕ} {f : ℕ → ℝ} {ε : ℝ} {t : ℕ}
    (ht₀ : t₀ ≤ t) (hft : f t ≤ ε) : stoppingTimeFrom t₀ f ε ≤ t :=
  Nat.sInf_le ⟨ht₀, hft⟩

/-- If `{t | t₀ ≤ t ∧ f t ≤ ε}` is nonempty, then `f (stoppingTimeFrom t₀ f ε) ≤ ε`. -/
theorem apply_stoppingTimeFrom_le {t₀ : ℕ} {f : ℕ → ℝ} {ε : ℝ}
    (h : ∃ t, t₀ ≤ t ∧ f t ≤ ε) : f (stoppingTimeFrom t₀ f ε) ≤ ε :=
  (Nat.sInf_mem (s := {t : ℕ | t₀ ≤ t ∧ f t ≤ ε}) h).2

/-- First time `t ≥ t₀` (valued in `WithTop ℕ`, taking `⊤` when never reached) at which the
real-valued process `u` enters `Set.Iic ε`. -/
noncomputable def stoppingTimeWithTopFrom {Ω : Type*} (t₀ : ℕ) (u : ℕ → Ω → ℝ) (ε : ℝ) :
    Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter u (Set.Iic ε) t₀

/-- Definitional unfolding of `stoppingTimeWithTopFrom`. -/
theorem stoppingTimeWithTopFrom_def {Ω : Type*} (t₀ : ℕ) (u : ℕ → Ω → ℝ) (ε : ℝ) :
    stoppingTimeWithTopFrom t₀ u ε = MeasureTheory.hittingAfter u (Set.Iic ε) t₀ := rfl

/-- Pointwise evaluation of `stoppingTimeWithTopFrom` via `MeasureTheory.hittingAfter`. -/
@[simp, grind =]
theorem stoppingTimeWithTopFrom_apply {Ω : Type*} (t₀ : ℕ) (u : ℕ → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    stoppingTimeWithTopFrom t₀ u ε ω = MeasureTheory.hittingAfter u (Set.Iic ε) t₀ ω := rfl

/-- When `u t ω ≤ ε` for some `t ≥ t₀`, `stoppingTimeWithTopFrom` coerces `stoppingTimeFrom`. -/
theorem stoppingTimeWithTopFrom_eq_coe {Ω : Type*} {t₀ : ℕ} {u : ℕ → Ω → ℝ} {ε : ℝ} {ω : Ω}
    (h : ∃ t, t₀ ≤ t ∧ u t ω ≤ ε) :
    stoppingTimeWithTopFrom t₀ u ε ω = (stoppingTimeFrom t₀ (fun t ↦ u t ω) ε : WithTop ℕ) := by
  classical
  rw [stoppingTimeWithTopFrom_def, MeasureTheory.hittingAfter_def]
  simp only [Set.mem_Iic]
  rw [ite_eq_left h, stoppingTimeFrom_def]
  rfl

/-- `stoppingTimeWithTopFrom t₀ u ε ω = ⊤` if and only if `ε < u t ω` for every `t ≥ t₀`. -/
theorem stoppingTimeWithTopFrom_eq_top_iff {Ω : Type*} {t₀ : ℕ} {u : ℕ → Ω → ℝ} {ε : ℝ} {ω : Ω} :
    stoppingTimeWithTopFrom t₀ u ε ω = ⊤ ↔ ∀ t, t₀ ≤ t → ε < u t ω := by
  rw [stoppingTimeWithTopFrom_apply, MeasureTheory.hittingAfter_eq_top_iff]
  simp only [Set.mem_Iic, not_le]

/-- Expected windowed order-gap stopping time valued in `WithTop ℕ`, equal to the first time
`t ≥ t₀` at which `expectedOrderGapWindow Q P μE θ t w` is at most `ε` (and `⊤` if never). -/
noncomputable def expectedStoppingTimeWithTop {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) : Ω → WithTop ℕ :=
  stoppingTimeWithTopFrom t₀ (fun t ω ↦ expectedOrderGapWindow Q P μE θ t w ω) ε

/-- Definitional unfolding of `expectedStoppingTimeWithTop`. -/
theorem expectedStoppingTimeWithTop_def {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) :
    expectedStoppingTimeWithTop Q P μE θ t₀ w ε =
      stoppingTimeWithTopFrom t₀ (fun t ω ↦ expectedOrderGapWindow Q P μE θ t w ω) ε := rfl

/-- Pointwise evaluation of `expectedStoppingTimeWithTop`. -/
@[simp, grind =]
theorem expectedStoppingTimeWithTop_apply {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : ℕ → Ω → X)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    expectedStoppingTimeWithTop Q P μE θ t₀ w ε ω =
      stoppingTimeWithTopFrom t₀ (fun t ω' ↦ expectedOrderGapWindow Q P μE θ t w ω') ε ω := rfl

/-- Coercion bridge between `expectedStoppingTimeWithTop` and `stoppingTimeFrom` when the expected
windowed order-gap drops to or below `ε` at some `t ≥ t₀`. -/
theorem expectedStoppingTimeWithTop_eq_coe {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace E] {Q : X → X} {P : E → X → X} {μE : Measure E} {θ : ℕ → Ω → X}
    {t₀ w : ℕ} {ε : ℝ} {ω : Ω}
    (h : ∃ t, t₀ ≤ t ∧ expectedOrderGapWindow Q P μE θ t w ω ≤ ε) :
    expectedStoppingTimeWithTop Q P μE θ t₀ w ε ω =
      (stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε : WithTop ℕ) :=
  stoppingTimeWithTopFrom_eq_coe h

/-- Empirical windowed order-gap stopping time valued in `WithTop ℕ`, equal to the first time
`t ≥ t₀` at which `empiricalOrderGapWindow Q P θ e t w` is at most `ε` (and `⊤` if never). -/
noncomputable def empiricalStoppingTimeWithTop {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) : Ω → WithTop ℕ :=
  stoppingTimeWithTopFrom t₀ (fun t ω ↦ empiricalOrderGapWindow Q P θ e t w ω) ε

/-- Definitional unfolding of `empiricalStoppingTimeWithTop`. -/
theorem empiricalStoppingTimeWithTop_def {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) :
    empiricalStoppingTimeWithTop Q P θ e t₀ w ε =
      stoppingTimeWithTopFrom t₀ (fun t ω ↦ empiricalOrderGapWindow Q P θ e t w ω) ε := rfl

/-- Pointwise evaluation of `empiricalStoppingTimeWithTop`. -/
@[simp, grind =]
theorem empiricalStoppingTimeWithTop_apply {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (t₀ w : ℕ) (ε : ℝ) (ω : Ω) :
    empiricalStoppingTimeWithTop Q P θ e t₀ w ε ω =
      stoppingTimeWithTopFrom t₀ (fun t ω' ↦ empiricalOrderGapWindow Q P θ e t w ω') ε ω := rfl

/-- Coercion bridge between `empiricalStoppingTimeWithTop` and `stoppingTimeFrom` when the
empirical windowed order-gap drops to or below `ε` at some `t ≥ t₀`. -/
theorem empiricalStoppingTimeWithTop_eq_coe {X E Ω : Type*} [PseudoMetricSpace X]
    {Q : X → X} {P : E → X → X} {θ : ℕ → Ω → X} {e : ℕ → Ω → E}
    {t₀ w : ℕ} {ε : ℝ} {ω : Ω}
    (h : ∃ t, t₀ ≤ t ∧ empiricalOrderGapWindow Q P θ e t w ω ≤ ε) :
    empiricalStoppingTimeWithTop Q P θ e t₀ w ε ω =
      (stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε : WithTop ℕ) :=
  stoppingTimeWithTopFrom_eq_coe h

/-- If the state process `θ` is `ℱ`-strongly adapted on a Borel pseudo-metric space and the joint
`orderGap` map is strongly measurable against an s-finite measure `μE`, then the trailing expected
order-gap window process `expectedOrderGapWindow Q P μE θ · w` is `ℱ`-strongly adapted. -/
theorem stronglyAdapted_expectedOrderGapWindow {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (Q : X → X) (P : E → X → X) (μE : Measure E) [SFinite μE]
    (θ : ℕ → Ω → X) (hθ_adapt : StronglyAdapted ℱ θ)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2)) (w : ℕ) :
    StronglyAdapted ℱ (fun t ω ↦ expectedOrderGapWindow Q P μE θ t w ω) := by
  have hint_meas : StronglyMeasurable (fun x : X ↦ ∫ e', orderGap Q P x e' ∂μE) :=
    hogap_meas.integral_prod_right'
  intro t
  simp_rw [expectedOrderGapWindow_def]
  refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_)
  have hs_le : s ≤ t := (Finset.mem_Ico.mp hs).2.le
  exact hint_meas.comp_measurable (hθ_adapt.stronglyMeasurable_le hs_le).measurable

/-- If the state process `θ` is `ℱ`-strongly adapted on a Borel pseudo-metric space, each event
`e s` is `ℱ (s + 1)`-measurable, and the joint `orderGap` map is strongly measurable, then the
trailing empirical order-gap window process `empiricalOrderGapWindow Q P θ e · w` is
`ℱ`-strongly adapted. -/
theorem stronglyAdapted_empiricalOrderGapWindow {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ s, Measurable[ℱ (s + 1)] (e s))
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2)) (w : ℕ) :
    StronglyAdapted ℱ (fun t ω ↦ empiricalOrderGapWindow Q P θ e t w ω) := by
  intro t
  simp_rw [empiricalOrderGapWindow_def]
  refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_)
  have hst : s < t := (Finset.mem_Ico.mp hs).2
  have hθs : Measurable[ℱ t] (θ s) := (hθ_adapt.stronglyMeasurable_le hst.le).measurable
  have hes : Measurable[ℱ t] (e s) := (he_adapt s).mono (ℱ.mono hst) le_rfl
  exact hogap_meas.comp_measurable (hθs.prodMk hes)

/-- Under `StronglyAdapted ℱ θ` and joint strong measurability of `orderGap`, the expected
windowed stopping time `expectedStoppingTimeWithTop Q P μE θ t₀ w ε` is an `ℱ`-stopping time. -/
theorem isStoppingTime_expectedStoppingTimeWithTop {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (Q : X → X) (P : E → X → X) (μE : Measure E) [SFinite μE]
    (θ : ℕ → Ω → X) (hθ_adapt : StronglyAdapted ℱ θ)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (t₀ w : ℕ) (ε : ℝ) :
    IsStoppingTime ℱ (expectedStoppingTimeWithTop Q P μE θ t₀ w ε) := by
  rw [expectedStoppingTimeWithTop_def, stoppingTimeWithTopFrom_def]
  exact (stronglyAdapted_expectedOrderGapWindow ℱ Q P μE θ hθ_adapt
    hogap_meas w).adapted.isStoppingTime_hittingAfter measurableSet_Iic

/-- Under `StronglyAdapted ℱ θ`, `ℱ (s + 1)`-measurability of `e s`, and joint strong
measurability of `orderGap`, the empirical windowed stopping time
`empiricalStoppingTimeWithTop Q P θ e t₀ w ε` is an `ℱ`-stopping time. -/
theorem isStoppingTime_empiricalStoppingTimeWithTop {X E Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ s, Measurable[ℱ (s + 1)] (e s))
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (t₀ w : ℕ) (ε : ℝ) :
    IsStoppingTime ℱ (empiricalStoppingTimeWithTop Q P θ e t₀ w ε) := by
  rw [empiricalStoppingTimeWithTop_def, stoppingTimeWithTopFrom_def]
  exact (stronglyAdapted_empiricalOrderGapWindow ℱ Q P θ e hθ_adapt he_adapt
    hogap_meas w).adapted.isStoppingTime_hittingAfter measurableSet_Iic

end WindowedStopping

/-! ### Section 4.7: Noiseless Stopping Guarantees -/

section NoiselessStopping

/-- Deterministic stopping step budget `N_ε` in the noiseless regime (`σ = 0`). -/
noncomputable def noiselessStopSteps (R₀ ε γ : ℝ) : ℕ :=
  if 2 * γ * R₀ ≤ ε then 0
  else if γ = 0 then 0
  else Nat.ceil (Real.log (2 * γ * R₀ / ε) / Real.log (1 / γ))

/-- Definitional unfolding of `noiselessStopSteps`. -/
theorem noiselessStopSteps_def (R₀ ε γ : ℝ) :
    noiselessStopSteps R₀ ε γ =
      if 2 * γ * R₀ ≤ ε then 0
      else if γ = 0 then 0
      else Nat.ceil (Real.log (2 * γ * R₀ / ε) / Real.log (1 / γ)) := rfl

/-- Evaluation formula for `noiselessStopSteps`. -/
@[simp, grind =]
theorem noiselessStopSteps_apply (R₀ ε γ : ℝ) :
    noiselessStopSteps R₀ ε γ =
      if 2 * γ * R₀ ≤ ε then 0
      else if γ = 0 then 0
      else Nat.ceil (Real.log (2 * γ * R₀ / ε) / Real.log (1 / γ)) := rfl

/-- `noiselessStopSteps` vanishes when `2 * γ * R₀ ≤ ε`. -/
theorem noiselessStopSteps_of_le {R₀ ε γ : ℝ} (h : 2 * γ * R₀ ≤ ε) :
    noiselessStopSteps R₀ ε γ = 0 := by
  rw [noiselessStopSteps_def]; split_ifs; rfl

/-- Explicit logarithmic ceiling formula for `noiselessStopSteps` when `γ ≠ 0` and
`ε < 2 * γ * R₀`. -/
theorem noiselessStopSteps_eq_ceil {R₀ ε γ : ℝ} (hγ0 : γ ≠ 0) (h : ε < 2 * γ * R₀) :
    noiselessStopSteps R₀ ε γ =
      Nat.ceil (Real.log (2 * γ * R₀ / ε) / Real.log (1 / γ)) := by
  rw [noiselessStopSteps_def]; split_ifs with h1
  · linarith
  · rfl

private lemma ae_norm_W_eq_zero_of_iid {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} {μE : Measure E}
    (P : E → X → X) (θStar : X) (e : ℕ → Ω → E)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) :
    (∀ s, ∀ᵐ ω ∂μ, ‖P (e s ω) θStar - θStar‖ = 0) ∧
    (∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ 0) := by
  have h0 : ∫ e', ‖P e' θStar - θStar‖ ∂μE = 0 :=
    le_antisymm hW_exp (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨fun s ↦ ?_, ((integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hW_int).mp h0).mono
    fun _ h ↦ h.le⟩
  have hmap : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) (Measure.map (e s) μ) := he_law s ▸ hW_int
  have hint := (integrable_map_measure hmap.aestronglyMeasurable (he_meas s)).mp hmap
  have heq : ∫ ω, ‖P (e s ω) θStar - θStar‖ ∂μ = ∫ e', ‖P e' θStar - θStar‖ ∂μE := by
    rw [← integral_map (he_meas s) hmap.aestronglyMeasurable, he_law s]
  exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint).mp (heq ▸ h0)

/-- Expected order-gap upper bound from an almost-everywhere equilibrium residual bound `M` under a
probability measure `ν`. -/
lemma integral_orderGap_le_of_ae_bound {X E : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hW : ∀ᵐ e' ∂ν, ‖P e' θStar - θStar‖ ≤ M) (x : X) :
    ∫ e', orderGap Q P x e' ∂ν ≤ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * M := by
  by_cases hmeas : AEStronglyMeasurable (fun e' ↦ orderGap Q P x e') ν
  · have hdom : Integrable (fun _ : E ↦ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * M) ν :=
      integrable_const _
    have hpw : ∀ᵐ e' ∂ν, orderGap Q P x e' ≤ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * M := by
      filter_upwards [hW] with e' he'
      calc orderGap Q P x e'
          ≤ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * ‖P e' θStar - θStar‖ :=
            orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP e') x
        _ ≤ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * M := by gcongr
    have hogap_int : Integrable (fun e' ↦ orderGap Q P x e') ν :=
      hdom.mono' hmeas (hpw.mono fun e' he' ↦ by
        rwa [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)])
    exact (integral_mono_ae hogap_int hdom hpw).trans_eq (by simp)
  · rw [integral_undef (fun hi ↦ hmeas hi.aestronglyMeasurable)]; positivity

/-- If `0 < γ < 1`, `0 < R₀`, `0 < δ`, and `Real.log (R₀ / δ) / Real.log (1 / γ) ≤ N`, then
`γ ^ N * R₀ ≤ δ`. -/
lemma geom_mul_le_of_ceil {R₀ δ γ : ℝ} {N : ℕ}
    (hR0 : 0 < R₀) (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hN : Real.log (R₀ / δ) / Real.log (1 / γ) ≤ (N : ℝ)) : γ ^ N * R₀ ≤ δ := by
  have hlog_γ : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ0 hγ1)
  have hlog_le : Real.log (R₀ / δ) ≤ (N : ℝ) * Real.log (1 / γ) := (div_le_iff₀ hlog_γ).mp hN
  rw [Real.log_div hR0.ne' hδ.ne', one_div, Real.log_inv] at hlog_le
  have hlog_pow : Real.log (γ ^ N * R₀) ≤ Real.log δ := by
    rw [Real.log_mul (pow_pos hγ0 N).ne' hR0.ne', Real.log_pow]; linarith
  exact (Real.log_le_log_iff (mul_pos (pow_pos hγ0 N) hR0) hδ).mp hlog_pow

/-- Geometric decay bound `γ ^ t * R₀ ≤ r - ρ * M / (1 - γ)` for `t ≥ containmentTime`. -/
lemma geom_decay_le_of_containmentTime {R₀ r ρ M γ : ℝ} {t : ℕ}
    (hR0 : 0 ≤ R₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ρ * M / (1 - γ) < r)
    (ht : containmentTime R₀ r ρ M γ ≤ t) : γ ^ t * R₀ ≤ r - ρ * M / (1 - γ) := by
  set δ : ℝ := r - ρ * M / (1 - γ); have hδ0 : 0 < δ := sub_pos.mpr hr
  by_cases hR0_le : R₀ ≤ δ
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1.le) hR0).trans (by simpa using hR0_le)
  · have hR0_gt : δ < R₀ := lt_of_not_ge hR0_le
    by_cases hγ_eq : γ = 0
    · have ht1 : 1 ≤ t := by
        have hR0_gt0 : r - ρ * M < R₀ := by simpa [δ, hγ_eq] using hR0_gt
        rw [containmentTime_def, hγ_eq] at ht; simp only [sub_zero, div_one] at ht
        split_ifs at ht <;> [linarith; exact ht]
      rw [hγ_eq, zero_pow (by omega), zero_mul]; exact hδ0.le
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_eq)
      rw [containmentTime_eq_ceil hγ_pos hR0_gt] at ht
      exact geom_mul_le_of_ceil (hδ0.trans hR0_gt) hδ0 hγ_pos hγ1 (Nat.ceil_le.mp ht)

/-- Unrolled inhomogeneous geometric recursion bound starting from step `s₀`. -/
lemma geom_path_bound_from {X : Type*} [NormedAddCommGroup X]
    (z : ℕ → X) (c : X) {γ ρ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstep : ∀ s, ‖z (s + 1) - c‖ ≤ γ * ‖z s - c‖ + ρ * M) (s₀ k : ℕ) :
    ‖z (s₀ + k) - c‖ ≤ γ ^ k * ‖z s₀ - c‖ + ρ * M * ((1 - γ ^ k) / (1 - γ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1γ_ne : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
    calc ‖z (s₀ + (k + 1)) - c‖ = ‖z ((s₀ + k) + 1) - c‖ := by rw [add_assoc]
      _ ≤ γ * ‖z (s₀ + k) - c‖ + ρ * M := hstep (s₀ + k)
      _ ≤ γ * (γ ^ k * ‖z s₀ - c‖ + ρ * M * ((1 - γ ^ k) / (1 - γ))) + ρ * M :=
          add_le_add (mul_le_mul_of_nonneg_left ih hγ0) le_rfl
      _ = γ ^ (k + 1) * ‖z s₀ - c‖ + ρ * M * ((1 - γ ^ (k + 1)) / (1 - γ)) := by
          field_simp; ring

/-- Uniform pathwise radius bound `‖z s - c‖ ≤ R₀ + ρ * M / (1 - γ)` for all `s`. -/
lemma geom_path_uniform_bound {X : Type*} [NormedAddCommGroup X]
    (z : ℕ → X) (c : X) {γ ρ M R₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMQ0 : 0 ≤ ρ * M)
    (hz0 : ‖z 0 - c‖ ≤ R₀) (hstep : ∀ s, ‖z (s + 1) - c‖ ≤ γ * ‖z s - c‖ + ρ * M) (s : ℕ) :
    ‖z s - c‖ ≤ R₀ + ρ * M / (1 - γ) := by
  have h0 := geom_path_bound_from z c hγ0 hγ1 hstep 0 s; rw [zero_add] at h0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow : γ ^ s ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have hfrac : (1 - γ ^ s) / (1 - γ) ≤ 1 / (1 - γ) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 s)) h1γ.le
  calc ‖z s - c‖ ≤ γ ^ s * ‖z 0 - c‖ + ρ * M * ((1 - γ ^ s) / (1 - γ)) := h0
    _ ≤ 1 * R₀ + ρ * M * (1 / (1 - γ)) := by gcongr
    _ = R₀ + ρ * M / (1 - γ) := by rw [one_mul, mul_one_div]

private lemma stopping_det_core {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hε0 : 0 < ε)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, (∀ s, ‖θ s ω - θStar‖ ≤ (ρ * L) ^ s * ‖θ₀ - θStar‖) ∧
      (∀ s, ‖θ (s + 1) ω - θStar‖ ≤ ‖θ s ω - θStar‖) ∧
      expectedOrderGapWindow Q P μE θ
        (w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L)) w ω ≤ ε := by
  set γ : ℝ := ρ * L; set R₀ : ℝ := ‖θ₀ - θStar‖
  set N : ℕ := noiselessStopSteps R₀ ε γ; set T : ℕ := w + N
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have hstep_bound : 2 * γ ^ (N + 1) * R₀ ≤ ε := by
    dsimp only [N]; rw [noiselessStopSteps_def]; split_ifs with h1 h2
    · simpa using h1
    · simp [h2, hε0.le]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm h2)
      have hε_lt : ε < 2 * γ * R₀ := lt_of_not_ge h1
      have hR0_pos : 0 < R₀ := by
        by_contra! hR0_le
        have : 2 * γ * R₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hR0_le; linarith
      set M_c := Nat.ceil (Real.log (2 * γ * R₀ / ε) / Real.log (1 / γ))
      have hgeom : γ ^ M_c * (2 * γ * R₀) ≤ ε :=
        geom_mul_le_of_ceil (by positivity) hε0 hγ_pos hγ1 (Nat.le_ceil _)
      exact le_of_eq_of_le (by ring) hgeom
  obtain ⟨hW_ae, hW_μE⟩ := ae_norm_W_eq_zero_of_iid P θStar e he_meas he_law hW_int hW_exp
  filter_upwards [ae_all_iff.mpr hW_ae] with ω hω
  have hdist : ∀ s, ‖θ s ω - θStar‖ ≤ γ ^ s * R₀ := fun s ↦ by
    induction s with
    | zero => simp [R₀, hθ0 ω]
    | succ s ih =>
      calc ‖θ (s + 1) ω - θStar‖ = ‖Q (P (e s ω) (θ s ω)) - θStar‖ := by rw [hstep s ω]
        _ ≤ γ * ‖θ s ω - θStar‖ + ρ * ‖P (e s ω) θStar - θStar‖ :=
            norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s ω)) (θ s ω)
        _ ≤ γ * (γ ^ s * R₀) := by rw [hω s, mul_zero, add_zero]; gcongr
        _ = γ ^ (s + 1) * R₀ := by ring
  have hmono : ∀ s, ‖θ (s + 1) ω - θStar‖ ≤ ‖θ s ω - θStar‖ := fun s ↦ by
    calc ‖θ (s + 1) ω - θStar‖ = ‖Q (P (e s ω) (θ s ω)) - θStar‖ := by rw [hstep s ω]
      _ ≤ γ * ‖θ s ω - θStar‖ + ρ * ‖P (e s ω) θStar - θStar‖ :=
          norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s ω)) (θ s ω)
      _ ≤ 1 * ‖θ s ω - θStar‖ := by
          rw [hω s, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_right hγ1.le (norm_nonneg _)
      _ = ‖θ s ω - θStar‖ := one_mul _
  refine ⟨hdist, hmono, ?_⟩; rw [expectedOrderGapWindow_def]
  have hterm : ∀ s ∈ Finset.Ico (T - w) T, ∫ e', orderGap Q P (θ s ω) e' ∂μE ≤ ε := by
    intro s hs; have hNs : N ≤ s := by rw [Finset.mem_Ico] at hs; omega
    have hpow_le : γ ^ (s + 1) ≤ γ ^ (N + 1) := pow_le_pow_of_le_one hγ0 hγ1.le (by omega)
    have hgap : ∫ e', orderGap Q P (θ s ω) e' ∂μE ≤ 2 * γ * ‖θ s ω - θStar‖ := by
      simpa using integral_orderGap_le_of_ae_bound μE Q P hQ_fix hρ0 hL0 le_rfl hQ hP hW_μE
        (θ s ω)
    have hmul : 2 * γ * ‖θ s ω - θStar‖ ≤ 2 * γ ^ (N + 1) * R₀ := by
      calc 2 * γ * ‖θ s ω - θStar‖ ≤ 2 * γ * (γ ^ s * R₀) :=
            mul_le_mul_of_nonneg_left (hdist s) (by positivity)
        _ = 2 * γ ^ (s + 1) * R₀ := by ring
        _ ≤ 2 * γ ^ (N + 1) * R₀ := by gcongr
    exact hgap.trans (hmul.trans hstep_bound)
  have hcard : (Finset.Ico (T - w) T).card = w := by rw [Nat.card_Ico]; omega
  have hsum : ∑ s ∈ Finset.Ico (T - w) T, ∫ e', orderGap Q P (θ s ω) e' ∂μE ≤ (w : ℝ) * ε :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, hcard, nsmul_eq_mul])
  calc (w : ℝ)⁻¹ * ∑ s ∈ Finset.Ico (T - w) T, ∫ e', orderGap Q P (θ s ω) e' ∂μE
      ≤ (w : ℝ)⁻¹ * ((w : ℝ) * ε) := by gcongr
    _ = ε := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hw.ne') ε

/-- In the noiseless regime with window length `w ≥ 1`, when `2 * (ρ * L) * ‖θ₀ - θStar‖ ≤ ε`,
the expected-gap stopping rule from `w` terminates immediately at `w` with window value at most `ε`
almost surely. -/
theorem stopping_det_eq_w_of_two_mul_gamma_le {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hε0 : 0 < ε)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0)
    (hle : 2 * (ρ * L) * ‖θ₀ - θStar‖ ≤ ε) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, stoppingTimeFrom w (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε = w ∧
      expectedOrderGapWindow Q P μE θ w w ω ≤ ε := by
  have hN0 : noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L) = 0 := noiselessStopSteps_of_le hle
  filter_upwards [stopping_det_core μ μE Q P hQ_fix hρ0 hL0 hγ1 hε0 hQ hP θ e θ₀
    hstep hθ0 he_meas he_law hW_int hW_exp hw] with ω ⟨_, _, hwin⟩
  rw [hN0, add_zero] at hwin
  exact ⟨le_antisymm (stoppingTimeFrom_le le_rfl hwin) (le_stoppingTimeFrom ⟨w, le_rfl, hwin⟩),
    hwin⟩

/-- In the degenerate noiseless case `ρ * L = 0 ∨ ‖θ₀ - θStar‖ = 0` with `w ≥ 1`, the expected-gap
stopping rule from `w` terminates immediately at `w` almost surely. -/
theorem stopping_det_eq_w_of_degenerate {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hε0 : 0 < ε)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0)
    (hdeg : ρ * L = 0 ∨ ‖θ₀ - θStar‖ = 0) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, stoppingTimeFrom w (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε = w := by
  have hle : 2 * (ρ * L) * ‖θ₀ - θStar‖ ≤ ε := by
    rcases hdeg with hγ | hR0
    · simp [hγ, hε0.le]
    · simp [hR0, hε0.le]
  exact (stopping_det_eq_w_of_two_mul_gamma_le μ μE Q P hQ_fix hρ0 hL0 hγ1 hε0 hQ hP θ e θ₀
    hstep hθ0 he_meas he_law hW_int hW_exp hle hw).mono fun _ h ↦ h.1

/-- In the noiseless regime with `0 < γ < 1` and `0 < ε ≤ 2 * γ * r`, the deterministic containment
time into `Metric.closedBall θStar r` is at most `noiselessStopSteps R₀ ε γ`. -/
theorem containmentTime_le_noiselessStopSteps {R₀ r ρ ε γ : ℝ}
    (hR0 : 0 ≤ R₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hεr : ε ≤ 2 * γ * r) :
    containmentTime R₀ r ρ 0 γ ≤ noiselessStopSteps R₀ ε γ := by
  have hsub : r - ρ * 0 / (1 - γ) = r := by ring
  rw [containmentTime_def, hsub]; split_ifs with hRr hγ_eq
  · exact Nat.zero_le _
  · exact absurd hγ_eq hγ0.ne'
  · have hr_gt : r < R₀ := lt_of_not_ge hRr
    have hr_pos : 0 < r := by
      by_contra! hr0
      have : 2 * γ * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hr0; linarith
    have hε_lt : ε < 2 * γ * R₀ :=
      lt_of_le_of_lt hεr (mul_lt_mul_of_pos_left hr_gt (by positivity))
    rw [noiselessStopSteps_eq_ceil hγ0.ne' hε_lt]; refine Nat.ceil_mono ?_
    have hlog_γ : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ0 hγ1)
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (hr_pos.trans hr_gt) hr_pos) ?_) hlog_γ.le
    rw [div_le_div_iff₀ hr_pos hε0]
    calc R₀ * ε ≤ R₀ * (2 * γ * r) := mul_le_mul_of_nonneg_left hεr hR0
      _ = 2 * γ * R₀ * r := by ring

/-- Noiseless stopping-time bound: for any window length `w ≥ 1` and initial check time `t₀` with
`t₀ ≤ w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L)`, the expected-gap stopping time `barTau`
satisfies `t₀ ≤ barTau ≤ w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L)` and achieves
`expectedOrderGapWindow Q P μE θ barTau w ω ≤ ε` almost surely. -/
theorem stopping_det_time_bound {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hε0 : 0 < ε)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0)
    {w : ℕ} (hw : 0 < w) (t₀ : ℕ) (ht₀_le : t₀ ≤ w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L)) :
    ∀ᵐ ω ∂μ,
      let barTau := stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε
      t₀ ≤ barTau ∧ barTau ≤ w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L) ∧
        expectedOrderGapWindow Q P μE θ barTau w ω ≤ ε := by
  filter_upwards [stopping_det_core μ μE Q P hQ_fix hρ0 hL0 hγ1 hε0 hQ hP θ e θ₀
    hstep hθ0 he_meas he_law hW_int hW_exp hw] with ω ⟨_, _, hwin⟩
  have hne : ∃ t, t₀ ≤ t ∧ expectedOrderGapWindow Q P μE θ t w ω ≤ ε :=
    ⟨w + noiselessStopSteps ‖θ₀ - θStar‖ ε (ρ * L), ht₀_le, hwin⟩
  exact ⟨le_stoppingTimeFrom hne, stoppingTimeFrom_le ht₀_le hwin, apply_stoppingTimeFrom_le hne⟩

/-- Almost-sure monotone decrease of distance to `θStar` in the noiseless regime (`σ = 0`). -/
theorem stopping_det_monotone {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) :
    ∀ᵐ ω ∂μ, ∀ s, ‖θ (s + 1) ω - θStar‖ ≤ ‖θ s ω - θStar‖ := by
  obtain ⟨hW_ae, _⟩ := ae_norm_W_eq_zero_of_iid P θStar e he_meas he_law hW_int hW_exp
  filter_upwards [ae_all_iff.mpr hW_ae] with ω hω s
  calc ‖θ (s + 1) ω - θStar‖ = ‖Q (P (e s ω) (θ s ω)) - θStar‖ := by rw [hstep s ω]
    _ ≤ (ρ * L) * ‖θ s ω - θStar‖ + ρ * ‖P (e s ω) θStar - θStar‖ :=
        norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s ω)) (θ s ω)
    _ ≤ 1 * ‖θ s ω - θStar‖ := by
        rw [hω s, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hγ1.le (norm_nonneg _)
    _ = ‖θ s ω - θStar‖ := one_mul _

/-- Noiseless suboptimality bound at stopping with post-transient burn-in
`t₀ = w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L)`: under local order-gap sensitivity on
`Metric.closedBall θStar r` and `ε ≤ 2 * (ρ * L) * r`, the stopped iterate satisfies
`‖θ τ ω - θStar‖ ≤ ε / μ_sens` almost surely. -/
theorem stopping_det_suboptimality {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L r μ_sens ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : 0 < r) (hμ : 0 < μ_sens) (hε0 : 0 < ε) (hεr : ε ≤ 2 * (ρ * L) * r)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, ‖θ (stoppingTimeFrom (w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L))
        (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε) ω - θStar‖ ≤ ε / μ_sens := by
  set γ : ℝ := ρ * L; set R₀ : ℝ := ‖θ₀ - θStar‖
  set T_det : ℕ := containmentTime R₀ r ρ 0 γ; set t₀ : ℕ := w + T_det
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have hγ_pos : 0 < γ := by
    by_contra! hγ_le
    have : 2 * γ * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le; linarith
  have hT_le : T_det ≤ noiselessStopSteps R₀ ε γ :=
    containmentTime_le_noiselessStopSteps (norm_nonneg _) hγ_pos hγ1 hε0 hεr
  filter_upwards [stopping_det_core μ μE Q P hQ_fix hρ0 hL0 hγ1 hε0 hQ hP θ e θ₀
    hstep hθ0 he_meas he_law hW_int hW_exp hw] with ω ⟨hω_dist, hω_mono, hω_win⟩
  set tau : ℕ := stoppingTimeFrom t₀ (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε
  have hne : ∃ t, t₀ ≤ t ∧ expectedOrderGapWindow Q P μE θ t w ω ≤ ε :=
    ⟨w + noiselessStopSteps R₀ ε γ, Nat.add_le_add_left hT_le w, hω_win⟩
  have ht₀_tau : t₀ ≤ tau := le_stoppingTimeFrom hne
  have hwin_le : expectedOrderGapWindow Q P μE θ tau w ω ≤ ε := apply_stoppingTimeFrom_le hne
  have hanti : Antitone (fun s ↦ ‖θ s ω - θStar‖) := antitone_nat_of_succ_le hω_mono
  have hterm : ∀ s ∈ Finset.Ico (tau - w) tau,
      μ_sens * ‖θ tau ω - θStar‖ ≤ ∫ e', orderGap Q P (θ s ω) e' ∂μE := by
    intro s hs; have hs_ico := Finset.mem_Ico.mp hs
    have hs_mem : θ s ω ∈ Metric.closedBall θStar r := by
      rw [mem_closedBall_iff_norm]
      have hdec := geom_decay_le_of_containmentTime (norm_nonneg (θ₀ - θStar)) hγ0 hγ1
        (by simpa using hr : ρ * 0 / (1 - γ) < r) (show containmentTime R₀ r ρ 0 γ ≤ s by omega)
      simp only [mul_zero, zero_div, sub_zero] at hdec; exact (hω_dist s).trans hdec
    exact (mul_le_mul_of_nonneg_left (hanti hs_ico.2.le) hμ.le).trans (hnondeg (θ s ω) hs_mem)
  have hcard : (Finset.Ico (tau - w) tau).card = w := by rw [Nat.card_Ico]; omega
  have hsum_le : (w : ℝ) * (μ_sens * ‖θ tau ω - θStar‖) ≤
      ∑ s ∈ Finset.Ico (tau - w) tau, ∫ e', orderGap Q P (θ s ω) e' ∂μE := by
    simpa [Finset.sum_const, hcard, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hmul_le : μ_sens * ‖θ tau ω - θStar‖ ≤ ε := by
    calc μ_sens * ‖θ tau ω - θStar‖
        = (w : ℝ)⁻¹ * ((w : ℝ) * (μ_sens * ‖θ tau ω - θStar‖)) :=
          (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hw.ne') _).symm
      _ ≤ (w : ℝ)⁻¹ * ∑ s ∈ Finset.Ico (tau - w) tau, ∫ e', orderGap Q P (θ s ω) e' ∂μE := by
          gcongr
      _ = expectedOrderGapWindow Q P μE θ tau w ω := (expectedOrderGapWindow_def _ _ _ _ _ _ _).symm
      _ ≤ ε := hwin_le
  exact (le_div_iff₀' hμ).mpr hmul_le

/-- Noiseless suboptimality bound at stopping starting directly from `w` when the initial state
already satisfies `‖θ₀ - θStar‖ ≤ r`. -/
theorem stopping_det_suboptimality_of_init_mem {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L r μ_sens ε : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : 0 < r) (hμ : 0 < μ_sens) (hε0 : 0 < ε) (hεr : ε ≤ 2 * (ρ * L) * r)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X) (hinit : ‖θ₀ - θStar‖ ≤ r)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, ‖θ (stoppingTimeFrom w (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε) ω -
        θStar‖ ≤ ε / μ_sens := by
  have hT0 : containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L) = 0 :=
    containmentTime_of_le (by simpa using hinit)
  simpa [hT0] using stopping_det_suboptimality μ μE Q P hQ_fix hρ0 hL0 hγ1 hr hμ hε0 hεr
    hQ hP hnondeg θ e θ₀ hstep hθ0 he_meas he_law hW_int hW_exp hw

/-- Operational excess-loss bound in the noiseless regime under local quadratic smoothness of
`ℓ ∘ π` around `θStar`. -/
theorem operational_stopping_noiseless {X Z E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (μE : Measure E)
    [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) (π : X → Z) (ℓ : Z → ℝ)
    {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L r μ_sens ε Msm rsm : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : 0 < r) (hμ : 0 < μ_sens) (hε0 : 0 < ε) (hεr : ε ≤ 2 * (ρ * L) * r)
    (hMsm : 0 ≤ Msm) (hrsm : ε / μ_sens ≤ rsm)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (hsmooth : ∀ x ∈ Metric.closedBall θStar rsm,
      ℓ (π x) - ℓ (π θStar) ≤ (Msm / 2) * ‖x - θStar‖ ^ 2)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (he_meas : ∀ t, AEMeasurable (e t) μ) (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0) {w : ℕ} (hw : 0 < w) :
    ∀ᵐ ω ∂μ, ℓ (π (θ (stoppingTimeFrom (w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L))
        (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε) ω)) - ℓ (π θStar) ≤
        (Msm / 2) * (ε / μ_sens) ^ 2 := by
  have hsub := stopping_det_suboptimality μ μE Q P hQ_fix hρ0 hL0 hγ1 hr hμ hε0 hεr
    hQ hP hnondeg θ e θ₀ hstep hθ0 he_meas he_law hW_int hW_exp hw
  filter_upwards [hsub] with ω hω
  set tau : ℕ := stoppingTimeFrom (w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L))
    (fun t ↦ expectedOrderGapWindow Q P μE θ t w ω) ε
  have hmem : θ tau ω ∈ Metric.closedBall θStar rsm := by
    rw [mem_closedBall_iff_norm]; exact hω.trans hrsm
  exact (hsmooth (θ tau ω) hmem).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (by positivity))

end NoiselessStopping

/-! ### Conditional-Expectation Bridges for State-Dependent and I.I.D. Sampling -/

section ConditionalExpectationBridge

private structure FtWrap (Ω : Type*) (m : MeasurableSpace Ω) where
  val : Ω

private instance instMeasurableSpaceFtWrap {Ω : Type*} (m : MeasurableSpace Ω) :
    MeasurableSpace (FtWrap Ω m) :=
  m.comap FtWrap.val

/-- Conditional-expectation and essential-bound bridge for an `ℱ`-adapted state process `θ` and
an `ℱ (t + 1)`-measurable event `e t` sampled conditionally from a Markov kernel `Pcond (θ t ω)`
given `ℱ t`. -/
lemma state_dependent_cond_bridge {X E Ω : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Pcond : Kernel X E) [IsMarkovKernel Pcond] (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (hcond_law : ∀ t {A : Set Ω} {B : Set E},
      MeasurableSet[ℱ t] A → MeasurableSet B →
      μ (A ∩ e t ⁻¹' B) = ∫⁻ ω in A, Pcond (θ t ω) B ∂μ)
    (f : X × E → ℝ) (hf_meas : StronglyMeasurable f)
    {C : ℝ} (t : ℕ) (hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂(Pcond (θ t ω)), |f (θ t ω, e')| ≤ C) :
    (∀ᵐ ω ∂μ, |f (θ t ω, e t ω)| ≤ C) ∧
    Integrable (fun ω ↦ f (θ t ω, e t ω)) μ ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ e', f (θ t ω, e') ∂(Pcond (θ t ω))) ∧
    μ[fun ω ↦ f (θ t ω, e t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∫ e', f (θ t ω, e') ∂(Pcond (θ t ω)) := by
  let Ωt := FtWrap Ω (ℱ t)
  let toΩt : Ω → Ωt := FtWrap.mk
  have htoΩt_mΩ : Measurable toΩt := fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ ℱ.le t A hA
  have het_meas : Measurable (e t) := (he_adapt t).mono (ℱ.le (t + 1)) le_rfl
  have hθt_Ωt : Measurable (fun x : Ωt ↦ θ t x.val) := fun B hB ↦ ⟨_, hθ_meas t hB, rfl⟩
  let μt : Measure Ωt := μ.map toΩt
  let κt : Kernel Ωt E := Pcond.comap (fun x : Ωt ↦ θ t x.val) hθt_Ωt
  let ν₁ : Measure (Ωt × E) := μ.map (fun ω ↦ (toΩt ω, e t ω))
  let ν₂ : Measure (Ωt × E) := μt ⊗ₘ κt
  have hpair_meas : Measurable (fun ω ↦ (toΩt ω, e t ω)) := htoΩt_mΩ.prodMk het_meas
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hpair_meas .univ]; exact measure_lt_top μ .univ⟩
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by rw [Measure.map_apply htoΩt_mΩ .univ]; exact measure_lt_top μ .univ⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_prod (fun {At B} hAt hB ↦ ?_)
    obtain ⟨A, hA, rfl⟩ := hAt
    have hpre_m : MeasurableSet (FtWrap.val ⁻¹' A) := ⟨A, hA, rfl⟩
    have h1 : ν₁ ((FtWrap.val ⁻¹' A) ×ˢ B) = μ (A ∩ e t ⁻¹' B) := by
      rw [Measure.map_apply hpair_meas (hpre_m.prod hB)]; rfl
    have h2 : ν₂ ((FtWrap.val ⁻¹' A) ×ˢ B) = ∫⁻ ω in A, Pcond (θ t ω) B ∂μ := by
      rw [Measure.compProd_apply (hpre_m.prod hB)]
      have hlint : ∫⁻ x : Ωt, κt x (Prod.mk x ⁻¹' ((FtWrap.val ⁻¹' A) ×ˢ B)) ∂μt =
          ∫⁻ x : Ωt, (FtWrap.val ⁻¹' A).indicator (fun y : Ωt ↦ Pcond (θ t y.val) B) x ∂μt := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ FtWrap.val ⁻¹' A <;> simp [κt, Kernel.comap_apply, hx]
      rw [hlint]
      have hmap_l := lintegral_map (μ := μ)
        (Measurable.indicator ((Pcond.measurable_coe hB).comp hθt_Ωt) hpre_m) htoΩt_mΩ
      change ∫⁻ x : Ωt, (FtWrap.val ⁻¹' A).indicator (fun y : Ωt ↦ Pcond (θ t y.val) B) x
          ∂Measure.map toΩt μ = _ at hmap_l
      rw [hmap_l, ← lintegral_indicator (ℱ.le t A hA)]
      rfl
    rw [h1, h2, hcond_law t hA hB]
  let F : Ωt × E → ℝ := fun p ↦ f (θ t p.1.val, p.2)
  have hF_meas : StronglyMeasurable F :=
    hf_meas.comp_measurable ((hθt_Ωt.comp measurable_fst).prodMk measurable_snd)
  have hS_meas : MeasurableSet {p | C < |F p|} :=
    measurableSet_lt measurable_const hF_meas.norm.measurable
  have hν₂_zero : ν₂ {p | C < |F p|} = 0 := by
    rw [Measure.compProd_apply hS_meas]
    let T : Set Ωt := {x | κt x (Prod.mk x ⁻¹' {p | C < |F p|}) ≠ 0}
    have hT_meas : MeasurableSet T :=
      MeasurableSet.compl (measurableSet_eq_fun
        (Kernel.measurable_kernel_prodMk_left hS_meas) measurable_const)
    have hae_zero : ∀ᵐ x ∂μt, κt x (Prod.mk x ⁻¹' {p | C < |F p|}) = 0 := by
      rw [ae_iff]; change μt T = 0
      rw [Measure.map_apply htoΩt_mΩ hT_meas]
      have hsub_T : toΩt ⁻¹' T ⊆ {ω | ¬ ∀ᵐ e' ∂(Pcond (θ t ω)), |f (θ t ω, e')| ≤ C} := by
        intro ω hω; simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, ne_eq] at hω ⊢
        rw [ae_iff]
        simpa [κt, Kernel.comap_apply, toΩt, F] using hω
      exact measure_mono_null hsub_T (ae_iff.mp hbdd)
    rw [lintegral_congr_ae hae_zero]; simp
  have hν₁_zero : ν₁ {p | C < |F p|} = 0 := hν_eq ▸ hν₂_zero
  have hbdd_ω : ∀ᵐ ω ∂μ, |f (θ t ω, e t ω)| ≤ C := by
    rw [ae_iff]
    have hpre : {ω | ¬ |f (θ t ω, e t ω)| ≤ C} =
        (fun ω ↦ (toΩt ω, e t ω)) ⁻¹' {p | C < |F p|} := by ext ω; simp [F, toΩt]
    rw [hpre, ← Measure.map_apply hpair_meas hS_meas]; exact hν₁_zero
  have hθ_mΩ : Measurable (θ t) := (hθ_meas t).mono (ℱ.le t) le_rfl
  have hf_int : Integrable (fun ω ↦ f (θ t ω, e t ω)) μ :=
    Integrable.of_bound (hf_meas.comp_measurable (hθ_mΩ.prodMk het_meas)).aestronglyMeasurable
      C (hbdd_ω.mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  have hg_meas : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ e', f (θ t ω, e') ∂(Pcond (θ t ω))) :=
    (hf_meas.integral_kernel_prod_right (f := Function.curry f)).comp_measurable (hθ_meas t)
  refine ⟨hbdd_ω, hf_int, hg_meas, ?_⟩
  have hg_int : Integrable (fun ω ↦ ∫ e', f (θ t ω, e') ∂(Pcond (θ t ω))) μ := by
    refine Integrable.of_bound (hg_meas.mono (ℱ.le t)).aestronglyMeasurable C ?_
    filter_upwards [hbdd] with ω hω; rw [Real.norm_eq_abs]
    calc |∫ e', f (θ t ω, e') ∂(Pcond (θ t ω))|
        ≤ ∫ e', |f (θ t ω, e')| ∂(Pcond (θ t ω)) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, C ∂(Pcond (θ t ω)) :=
          integral_mono_ae (Integrable.of_bound
            (hf_meas.comp_measurable measurable_prodMk_left).norm.aestronglyMeasurable C
            (hω.mono fun e' he' ↦ by rwa [Real.norm_of_nonneg (abs_nonneg _)]))
            (integrable_const C) hω
      _ = C := by simp
  have hF_int : Integrable F ν₂ := by
    rw [← hν_eq]; refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    rw [ae_iff]
    have hpre : {p | ¬ ‖F p‖ ≤ C} = {p | C < |F p|} := by ext p; simp [Real.norm_eq_abs]
    rw [hpre]; exact hν₁_zero
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hf_int
    (fun A _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_)
    hg_meas.aestronglyMeasurable).symm
  have hpre_m : MeasurableSet (FtWrap.val ⁻¹' A) := ⟨A, hA, rfl⟩
  let G_A : Ωt × E → ℝ := ((FtWrap.val ⁻¹' A) ×ˢ Set.univ).indicator F
  have hGA_int : Integrable G_A ν₂ := hF_int.indicator (hpre_m.prod MeasurableSet.univ)
  have hLHS : ∫ ω in A, f (θ t ω, e t ω) ∂μ = ∫ p, G_A p ∂ν₂ := by
    rw [← integral_indicator (ℱ.le t A hA), ← hν_eq,
      integral_map hpair_meas.aemeasurable
        (hF_meas.indicator (hpre_m.prod MeasurableSet.univ)).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hωA : ω ∈ A <;> simp [F, toΩt, hωA]
  have hRHS : ∫ ω in A, (∫ e', f (θ t ω, e') ∂(Pcond (θ t ω))) ∂μ = ∫ p, G_A p ∂ν₂ := by
    dsimp only [ν₂]; rw [Measure.integral_compProd hGA_int]
    have hinner : ∀ x : Ωt, ∫ e', G_A (x, e') ∂(κt x) =
        (FtWrap.val ⁻¹' A).indicator
          (fun y : Ωt ↦ ∫ e', f (θ t y.val, e') ∂(Pcond (θ t y.val))) x := by
      intro x; by_cases hx : x ∈ FtWrap.val ⁻¹' A <;> simp [G_A, F, κt, Kernel.comap_apply, hx]
    simp_rw [hinner]
    have hg_Ωt : Measurable (fun y : Ωt ↦ ∫ e', f (θ t y.val, e') ∂(Pcond (θ t y.val))) :=
      fun B hB ↦ ⟨_, hg_meas.measurable hB, rfl⟩
    rw [integral_map htoΩt_mΩ.aemeasurable
      (Measurable.indicator hg_Ωt hpre_m).aestronglyMeasurable, ← integral_indicator (ℱ.le t A hA)]
    rfl
  exact hRHS.trans hLHS.symm

/-- Conditional-expectation and essential-bound bridge for an `ℱ`-adapted state process `θ` and an
`ℱ (t + 1)`-measurable event stream `e` such that each `e t` has law `μE` and is independent of
`ℱ t`, derived by specializing `state_dependent_cond_bridge` to `Kernel.const X μE`. -/
lemma iid_cond_bridge {X E Ω : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE] (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (f : X × E → ℝ) (hf_meas : StronglyMeasurable f)
    {C : ℝ} (t : ℕ) (hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂μE, |f (θ t ω, e')| ≤ C) :
    (∀ᵐ ω ∂μ, |f (θ t ω, e t ω)| ≤ C) ∧
    Integrable (fun ω ↦ f (θ t ω, e t ω)) μ ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ e', f (θ t ω, e') ∂μE) ∧
    μ[fun ω ↦ f (θ t ω, e t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∫ e', f (θ t ω, e') ∂μE := by
  have hcond_law : ∀ s {A : Set Ω} {B : Set E},
      MeasurableSet[ℱ s] A → MeasurableSet B →
      μ (A ∩ e s ⁻¹' B) = ∫⁻ ω in A, (Kernel.const X μE (θ s ω)) B ∂μ := by
    intro s A B hA hB
    have hes_meas : Measurable (e s) := (he_adapt s).mono (ℱ.le (s + 1)) le_rfl
    calc μ (A ∩ e s ⁻¹' B)
        = μ A * μ (e s ⁻¹' B) := (Indep_iff _ _ μ).mp (he_indep s) A (e s ⁻¹' B) hA ⟨B, hB, rfl⟩
      _ = μ A * μE B := by rw [← Measure.map_apply hes_meas hB, he_law s]
      _ = μE B * μ A := mul_comm _ _
      _ = ∫⁻ ω in A, (Kernel.const X μE (θ s ω)) B ∂μ := by
          simp only [Kernel.const_apply, MeasureTheory.setLIntegral_const]
  simpa only [Kernel.const_apply] using
    state_dependent_cond_bridge μ ℱ (Kernel.const X μE) θ e hθ_meas he_adapt hcond_law
      f hf_meas t (by simpa only [Kernel.const_apply] using hbdd)

end ConditionalExpectationBridge

end Papers.arxiv_2605_09968
