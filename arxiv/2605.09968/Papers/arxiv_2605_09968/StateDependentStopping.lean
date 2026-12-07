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

public import Papers.arxiv_2605_09968.EmpiricalStopping

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Effective-Equilibrium & State-Dependent Stopping

This module formalizes Corollary `cor:stop_eff_eq` of Section 4.7 and Section 4.8 of Debashis
Guha's preprint *"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive
Learning"* (`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Stopping at the Effective Equilibrium (Section 4.7)**:
   - `effective_equilibrium_drift_le`: single-step drift bound
     `‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * (M_inf + σ_inf)` at an effective equilibrium
     `θStarInf = ∫ e', Q (P e' θStarInf) ∂μE`.
   - `effective_equilibrium_containment`: trajectory containment around `θStarInf`.
   - `stopping_at_effective_equilibrium`: high-probability empirical windowed stopping centered at
     `θStarInf` for an `ℱ`-adapted trajectory driven by `ℱ t`-independent i.i.d. events.
2. **State-Dependent Sampling Extension (Section 4.8)**:
   - `contraction_state_dependent`: trajectory and order-gap contraction under uniform conditional
     moment bounds for a state-dependent Markov kernel `Pcond`.
   - `stopping_state_dependent`: high-probability empirical windowed stopping under state-dependent
     Markov kernel sampling `Pcond`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.7 (`sec:theory_stopping`), Corollary `cor:stop_eff_eq`:
    `effective_equilibrium_drift_le`, `effective_equilibrium_containment`,
    `stopping_at_effective_equilibrium`.
  - Section 4.8 (`sec:state_dependent`), Assumption `ass:cond_moments`, Theorem
    `thm:contraction_cond`, and Theorem `thm:stopping_cond`:
    `contraction_state_dependent`, `stopping_state_dependent`.

## Formalization Notes

- In Corollary `cor:stop_eff_eq`, since $\theta^\star_\infty$ fixes $T(\theta) =
  \mathbb{E}_e[Q(P_e(\theta))]$ rather than $Q$, $\|Q(P_e(\theta^\star_\infty)) -
  \theta^\star_\infty\|$ is bounded by $\rho M_{Q,\infty}$ (in particular $M_{Q,\infty} =
  M^\infty + \sigma^\infty$, proved in `effective_equilibrium_drift_le`) rather than
  $\rho \|P_e(\theta^\star_\infty) - \theta^\star_\infty\|$.
- As in Theorem `thm:stopping_hp`(ii)--(iii), starting the empirical stopping search after burn-in
  $t_0 = w + T_0(r)$ ensures the stopping window lies inside the local sensitivity ball in
  `stopping_at_effective_equilibrium` and `stopping_state_dependent`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### Section 4.7 (cont.): Stopping at the Effective Equilibrium -/

section EffectiveEquilibriumStopping

/-- At an effective equilibrium `θStarInf = ∫ e', Q (P e' θStarInf) ∂μE`, the single-step
drift `‖Q (P e' θStarInf) - θStarInf‖` is bounded by `ρ * (M_inf + σ_inf)`. -/
theorem effective_equilibrium_drift_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStarInf : X) (hT_fix : ∫ e', Q (P e' θStarInf) ∂μE = θStarInf)
    {ρ M_inf σ_inf : ℝ} (hρ0 : 0 ≤ ρ) (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hQP_int : Integrable (fun e' ↦ Q (P e' θStarInf)) μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStarInf - θStarInf‖) μE)
    (hW_exp : ∫ e', ‖P e' θStarInf - θStarInf‖ ∂μE ≤ σ_inf)
    (hW_bound : ∀ e', ‖P e' θStarInf - θStarInf‖ ≤ M_inf) (e' : E) :
    ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * (M_inf + σ_inf) := by
  calc ‖Q (P e' θStarInf) - θStarInf‖
      = ‖∫ e'', (Q (P e' θStarInf) - Q (P e'' θStarInf)) ∂μE‖ := by
          rw [integral_sub (integrable_const _) hQP_int, integral_const, probReal_univ, one_smul,
            hT_fix]
    _ ≤ ∫ e'', ρ * (‖P e' θStarInf - θStarInf‖ + ‖P e'' θStarInf - θStarInf‖) ∂μE := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_const _).add hW_int |>.const_mul ρ)
            (Filter.Eventually.of_forall fun e'' ↦ (hQ _ _).trans ?_))
          rw [← sub_sub_sub_cancel_right (P e' θStarInf) (P e'' θStarInf) θStarInf]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hρ0
    _ = ρ * (‖P e' θStarInf - θStarInf‖ + ∫ e'', ‖P e'' θStarInf - θStarInf‖ ∂μE) := by
          rw [integral_const_mul, integral_add (integrable_const _) hW_int]; simp
    _ ≤ ρ * (M_inf + σ_inf) := by gcongr; exact hW_bound e'

/-- Trajectory containment around the effective equilibrium `θStarInf` under the drift envelope
`∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf`. -/
theorem effective_equilibrium_containment {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (μ : Measure Ω) (Q : X → X) (P : E → X → X) (θStarInf : X)
    {ρ L M_Q_inf r_inf : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hQ_inf : ∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hr : ρ * M_Q_inf / (1 - ρ * L) < r_inf) :
    ∀ᵐ ω ∂μ, ∀ t ≥ containmentTime ‖θ₀ - θStarInf‖ r_inf ρ M_Q_inf (ρ * L),
      ‖θ t ω - θStarInf‖ ≤ r_inf := by
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE; have hMQ0 : 0 ≤ ρ * M_Q_inf := (norm_nonneg _).trans (hQ_inf e₀)
    set γ : ℝ := ρ * L; set R₀ : ℝ := ‖θ₀ - θStarInf‖
    have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hstep_le : ∀ s, ‖θ (s + 1) ω - θStarInf‖ ≤ γ * ‖θ s ω - θStarInf‖ + ρ * M_Q_inf := by
      intro s
      calc ‖θ (s + 1) ω - θStarInf‖
          = ‖(Q (P (e s ω) (θ s ω)) - Q (P (e s ω) θStarInf)) +
              (Q (P (e s ω) θStarInf) - θStarInf)‖ := by rw [hstep s ω, sub_add_sub_cancel]
        _ ≤ ρ * (L * ‖θ s ω - θStarInf‖) + ρ * M_Q_inf :=
            (norm_add_le _ _).trans (add_le_add ((hQ _ _).trans
              (mul_le_mul_of_nonneg_left (hP (e s ω) _ _) hρ0)) (hQ_inf (e s ω)))
        _ = γ * ‖θ s ω - θStarInf‖ + ρ * M_Q_inf := by ring
    intro t ht
    have h0 := geom_path_bound_from (fun i ↦ θ i ω) θStarInf hγ0 hγ1 hstep_le 0 t
    rw [zero_add] at h0
    have hfrac : (1 - γ ^ t) / (1 - γ) ≤ 1 / (1 - γ) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 t)) h1γ.le
    have hdec := geom_decay_le_of_containmentTime (norm_nonneg (θ₀ - θStarInf)) hγ0 hγ1 hr ht
    calc ‖θ t ω - θStarInf‖
        ≤ γ ^ t * ‖θ 0 ω - θStarInf‖ + ρ * M_Q_inf * ((1 - γ ^ t) / (1 - γ)) := h0
      _ ≤ γ ^ t * R₀ + ρ * M_Q_inf * (1 / (1 - γ)) := by gcongr; rw [hθ0 ω]
      _ = γ ^ t * R₀ + ρ * M_Q_inf / (1 - γ) := by rw [mul_one_div]
      _ ≤ (r_inf - ρ * M_Q_inf / (1 - γ)) + ρ * M_Q_inf / (1 - γ) := by gcongr
      _ = r_inf := sub_add_cancel r_inf (ρ * M_Q_inf / (1 - γ))
  · exact Filter.Eventually.of_forall fun ω ↦ False.elim (hE ⟨e 0 ω⟩)

private lemma ae_effective_equilibrium_orderGap_le {X E : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E)
    (Q : X → X) (P : E → X → X) (θStarInf : X)
    {ρ L M_inf σ_inf M_Q_inf : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hσinf0 : 0 ≤ σ_inf) (hMQ : M_inf + σ_inf ≤ M_Q_inf)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hQ_dist : ‖θStarInf - Q θStarInf‖ ≤ ρ * σ_inf)
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStarInf - θStarInf‖ ≤ M_inf)
    (hQ_inf : ∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf) (x : X) :
    ∀ᵐ e' ∂μE, orderGap Q P x e' ≤ 2 * (ρ * L) * ‖x - θStarInf‖ + (1 + ρ) * M_Q_inf := by
  filter_upwards [hW_bound] with e' he'
  rw [orderGap_eq_norm]
  have h1 : ‖Q (P e' x) - Q (P e' θStarInf)‖ ≤ (ρ * L) * ‖x - θStarInf‖ :=
    (hQ _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hP e' _ _) hρ0)
  have h4 : ‖P e' θStarInf - P e' (Q θStarInf)‖ ≤ (ρ * L) * σ_inf :=
    (hP e' _ _).trans (by
      rw [mul_comm ρ L, mul_assoc]; exact mul_le_mul_of_nonneg_left hQ_dist hL0)
  have h5 : ‖P e' (Q θStarInf) - P e' (Q x)‖ ≤ (ρ * L) * ‖x - θStarInf‖ :=
    (hP e' _ _).trans (by
      rw [mul_comm ρ L, mul_assoc, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hQ _ _) hL0)
  have hconst : M_inf + ρ * M_Q_inf + (ρ * L) * σ_inf ≤ (1 + ρ) * M_Q_inf := by
    have hγσ : (ρ * L) * σ_inf ≤ 1 * σ_inf := mul_le_mul_of_nonneg_right hγ1.le hσinf0; linarith
  calc ‖Q (P e' x) - P e' (Q x)‖
      = ‖(Q (P e' x) - Q (P e' θStarInf)) + ((Q (P e' θStarInf) - θStarInf) +
          ((θStarInf - P e' θStarInf) + ((P e' θStarInf - P e' (Q θStarInf)) +
          (P e' (Q θStarInf) - P e' (Q x)))))‖ := by congr 1; abel
    _ ≤ ‖Q (P e' x) - Q (P e' θStarInf)‖ + (‖Q (P e' θStarInf) - θStarInf‖ +
          (‖θStarInf - P e' θStarInf‖ + (‖P e' θStarInf - P e' (Q θStarInf)‖ +
          ‖P e' (Q θStarInf) - P e' (Q x)‖))) :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
          (add_le_add le_rfl ((norm_add_le _ _).trans
            (add_le_add le_rfl (norm_add_le _ _))))))
    _ ≤ (ρ * L) * ‖x - θStarInf‖ + (ρ * M_Q_inf + (‖P e' θStarInf - θStarInf‖ +
          ((ρ * L) * σ_inf + (ρ * L) * ‖x - θStarInf‖))) := by
        rw [norm_sub_rev θStarInf]; gcongr; exact hQ_inf e'
    _ ≤ 2 * (ρ * L) * ‖x - θStarInf‖ + (1 + ρ) * M_Q_inf := by linarith

private lemma effective_equilibrium_orderGap_le {X E : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStarInf : X)
    {ρ L M_inf σ_inf M_Q_inf : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hσinf0 : 0 ≤ σ_inf) (hMQ : M_inf + σ_inf ≤ M_Q_inf) (hMQ0 : 0 ≤ M_Q_inf)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hQ_dist : ‖θStarInf - Q θStarInf‖ ≤ ρ * σ_inf)
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStarInf - θStarInf‖ ≤ M_inf)
    (hQ_inf : ∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf) (x : X) :
    ∫ e', orderGap Q P x e' ∂μE ≤ 2 * (ρ * L) * ‖x - θStarInf‖ + (1 + ρ) * M_Q_inf := by
  by_cases hmeas : AEStronglyMeasurable (fun e' ↦ orderGap Q P x e') μE
  · have hdom : Integrable (fun _ : E ↦ 2 * (ρ * L) * ‖x - θStarInf‖ + (1 + ρ) * M_Q_inf) μE :=
      integrable_const _
    have hpw := ae_effective_equilibrium_orderGap_le μE Q P θStarInf hρ0 hL0 hγ1 hσinf0 hMQ
      hQ hP hQ_dist hW_bound hQ_inf x
    have hogap_int : Integrable (fun e' ↦ orderGap Q P x e') μE :=
      hdom.mono' hmeas (hpw.mono fun e' he' ↦ by
        rwa [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)])
    exact (integral_mono_ae hogap_int hdom hpw).trans_eq (by simp)
  · rw [integral_undef (fun hi ↦ hmeas hi.aestronglyMeasurable)]; positivity

/-- High-probability empirical windowed stopping centered at the effective equilibrium `θStarInf`
for an `ℱ`-adapted trajectory driven by `ℱ t`-independent i.i.d. events `e t` of law `μE` under the
post-consolidation drift envelope `∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf` with
`M_inf + σ_inf ≤ M_Q_inf`. -/
theorem stopping_at_effective_equilibrium {X E Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) (θStarInf : X)
    (hT_fix : ∫ e', Q (P e' θStarInf) ∂μE = θStarInf)
    {ρ L M_inf σ_inf M_Q_inf r_inf μ_inf ε δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hQP_int : Integrable (fun e' ↦ Q (P e' θStarInf)) μE)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStarInf - θStarInf‖) μE)
    (hW_exp : ∫ e', ‖P e' θStarInf - θStarInf‖ ∂μE ≤ σ_inf)
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStarInf - θStarInf‖ ≤ M_inf)
    (hQ_inf : ∀ e', ‖Q (P e' θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf)
    (hMQ : M_inf + σ_inf ≤ M_Q_inf) (hμ : 0 < μ_inf)
    (hnondeg : ∀ x ∈ Metric.closedBall θStarInf r_inf,
      μ_inf * ‖x - θStarInf‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (hε : boundedNoiseFloor ρ L M_Q_inf < ε)
    (hcompat : ρ * M_Q_inf / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M_Q_inf) / 4 ≤ r_inf)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStarInf‖ ρ L M_Q_inf) ^ 2 /
      (ε - boundedNoiseFloor ρ L M_Q_inf) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStarInf‖ ε ρ L M_Q_inf : ℕ) : ℝ) / δ) ≤ w) :
    let K_inf := hpEnvelope ‖θ₀ - θStarInf‖ ρ L M_Q_inf
    let T₀_inf := w + hpStopSteps ‖θ₀ - θStarInf‖ ε ρ L M_Q_inf
    let η_inf := hpConcentrationRadius K_inf w T₀_inf δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    let t₀_inf := w + containmentTime ‖θ₀ - θStarInf‖ r_inf ρ M_Q_inf (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀_inf η_inf) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀_inf η_inf →
      let hatTau := stoppingTimeFrom t₀_inf (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀_inf ≤ hatTau ∧ hatTau ≤ T₀_inf ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStarInf‖ ≤
        (ε + η_inf) / μ_inf ∧
      ‖θ hatTau ω - θStarInf‖ ≤ (ε + η_inf) / μ_inf + ρ * M_Q_inf / (1 - ρ * L)) := by
  have hMinf0 : 0 ≤ M_inf := by obtain ⟨e', he'⟩ := hW_bound.exists; exact (norm_nonneg _).trans he'
  have hσinf0 : 0 ≤ σ_inf := (integral_nonneg fun _ ↦ norm_nonneg _).trans hW_exp
  have hMQ0 : 0 ≤ M_Q_inf := by linarith
  have hQ_dist : ‖θStarInf - Q θStarInf‖ ≤ ρ * σ_inf := by
    calc ‖θStarInf - Q θStarInf‖
        = ‖∫ e'', (Q (P e'' θStarInf) - Q θStarInf) ∂μE‖ := by
            rw [integral_sub hQP_int (integrable_const _), integral_const, probReal_univ, one_smul,
              hT_fix]
      _ ≤ ∫ e'', ρ * ‖P e'' θStarInf - θStarInf‖ ∂μE :=
          (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hW_int.const_mul ρ)
            (Filter.Eventually.of_forall fun e'' ↦ hQ _ _))
      _ ≤ ρ * σ_inf := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hW_exp hρ0
  have hstep_pw : ∀ ω s, ‖θ (s + 1) ω - θStarInf‖ ≤ (ρ * L) * ‖θ s ω - θStarInf‖ + ρ * M_Q_inf :=
    fun ω s ↦ by
      calc ‖θ (s + 1) ω - θStarInf‖
          = ‖(Q (P (e s ω) (θ s ω)) - Q (P (e s ω) θStarInf)) +
              (Q (P (e s ω) θStarInf) - θStarInf)‖ := by rw [hstep s ω, sub_add_sub_cancel]
        _ ≤ ρ * (L * ‖θ s ω - θStarInf‖) + ρ * M_Q_inf :=
            (norm_add_le _ _).trans (add_le_add ((hQ _ _).trans
              (mul_le_mul_of_nonneg_left (hP (e s ω) _ _) hρ0)) (hQ_inf (e s ω)))
        _ = (ρ * L) * ‖θ s ω - θStarInf‖ + ρ * M_Q_inf := by ring
  have hstep_c : ∀ s, ∀ᵐ ω ∂μ,
      ‖θ (s + 1) ω - θStarInf‖ ≤ (ρ * L) * ‖θ s ω - θStarInf‖ + ρ * M_Q_inf :=
    fun s ↦ Filter.Eventually.of_forall fun ω ↦ hstep_pw ω s
  have hdist_ae : ∀ᵐ ω ∂μ, ∀ s,
      ‖θ s ω - θStarInf‖ ≤ ‖θ₀ - θStarInf‖ + ρ * M_Q_inf / (1 - ρ * L) :=
    Filter.Eventually.of_forall fun ω s ↦
      geom_path_uniform_bound (fun i ↦ θ i ω) θStarInf (mul_nonneg hρ0 hL0) hγ1
        (mul_nonneg hρ0 hMQ0) (by rw [hθ0 ω]) (hstep_pw ω) s
  have hogap_pw : ∀ x, ∀ᵐ e' ∂μE,
      orderGap Q P x e' ≤ 2 * (ρ * L) * ‖x - θStarInf‖ + (1 + ρ) * M_Q_inf :=
    fun x ↦ ae_effective_equilibrium_orderGap_le μE Q P θStarInf hρ0 hL0 hγ1 hσinf0 hMQ
      hQ hP hQ_dist hW_bound hQ_inf x
  have hg_upper : ∀ s, ∀ᵐ ω ∂μ, (∫ e', orderGap Q P (θ s ω) e' ∂μE) ≤
      2 * (ρ * L) * ‖θ s ω - θStarInf‖ + (1 + ρ) * M_Q_inf :=
    fun s ↦ Filter.Eventually.of_forall fun ω ↦
      effective_equilibrium_orderGap_le μE Q P θStarInf hρ0 hL0 hγ1 hσinf0 hMQ hMQ0
        hQ hP hQ_dist hW_bound hQ_inf (θ s ω)
  have hr_lt : ρ * M_Q_inf / (1 - ρ * L) < r_inf := by
    have : 0 < (ε - boundedNoiseFloor ρ L M_Q_inf) / 4 := div_pos (sub_pos.mpr hε) (by norm_num)
    linarith
  exact ⟨prob_hpGoodEvent_ge_of_iid μ ℱ μE Q P θ e θStarInf (norm_nonneg _) hρ0 hL0 hγ1 hMQ0 hw
    (Nat.le_add_right w _) hδ0 hδ1 hθ_adapt he_adapt he_indep he_law hogap_meas
    hdist_ae hogap_pw,
    stopping_hp_of_bounds μ Q P θ e (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) θStarInf
      hρ0 hL0 hγ1 hMQ0 hr_lt hμ hε hw ‖θ₀ - θStarInf‖ (norm_nonneg _) (fun ω ↦ by rw [hθ0 ω])
      hstep_c hg_upper (fun s ↦ Filter.Eventually.of_forall fun ω hω ↦ hnondeg (θ s ω) hω) hw_cond
      (containmentTime_le_hpStopSteps (norm_nonneg _) hγ_pos hγ1 hε hcompat)⟩

end EffectiveEquilibriumStopping

/-! ### Section 4.8: Extension to State-Dependent Sampling -/

section StateDependentSampling

/-- Contraction of trajectory distance and order-gap under state-dependent sampling (`Pcond`) with
uniform conditional moment bounds (`∀ θ', ∫ e', ‖P e' θStar - θStar‖ ∂(Pcond θ') ≤ σ` and
`∀ θ', ∀ᵐ e' ∂(Pcond θ'), ‖P e' θStar - θStar‖ ≤ M`). -/
theorem contraction_state_dependent {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Pcond : Kernel X E) [IsMarkovKernel Pcond] (Q : X → X) (P : E → X → X)
    {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ M : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (hcond_law : ∀ t {A : Set Ω} {B : Set E},
      MeasurableSet[ℱ t] A → MeasurableSet B →
      μ (A ∩ e t ⁻¹' B) = ∫⁻ ω in A, Pcond (θ t ω) B ∂μ)
    (hW_meas : Measurable (fun e' ↦ ‖P e' θStar - θStar‖))
    (hW_exp : ∀ θ', ∫ e', ‖P e' θStar - θStar‖ ∂(Pcond θ') ≤ σ)
    (hW_bound : ∀ θ', ∀ᵐ e' ∂(Pcond θ'), ‖P e' θStar - θStar‖ ≤ M)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) μ)
    (hogap_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ orderGap Q P (θ t ω) (e t ω)) μ) :
    (∀ t, ∫ ω, ‖θ t ω - θStar‖ ∂μ ≤
      (ρ * L) ^ t * (∫ ω, ‖θ 0 ω - θStar‖ ∂μ) +
        ρ * σ * ((1 - (ρ * L) ^ t) / (1 - ρ * L))) ∧
    (∀ t, ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂μ ≤
      2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂μ) + (1 + ρ) * σ) ∧
    (σ = 0 → ∀ᵐ ω ∂μ, ∀ t,
      ‖θ t ω - θStar‖ ≤ (ρ * L) ^ t * ‖θ 0 ω - θStar‖ ∧
        orderGap Q P (θ t ω) (e t ω) ≤ 2 * (ρ * L) ^ (t + 1) * ‖θ 0 ω - θStar‖) := by
  let fW : X × E → ℝ := fun p ↦ ‖P p.2 θStar - θStar‖
  have hfW_meas : StronglyMeasurable fW := (hW_meas.comp measurable_snd).stronglyMeasurable
  have hθ_meas : ∀ t, Measurable[ℱ t] (θ t) := fun t ↦ (hθ_adapt t).measurable
  have hbridge : ∀ t,
      Integrable (fun ω ↦ ‖P (e t ω) θStar - θStar‖) μ ∧
      ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂μ ≤ σ := by
    intro t
    have hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂(Pcond (θ t ω)), |fW (θ t ω, e')| ≤ M := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      filter_upwards [hW_bound (θ t ω)] with e' he'
      simpa [fW, abs_of_nonneg (norm_nonneg _)] using he'
    obtain ⟨_, hfW_int, _, hfW_cond⟩ :=
      state_dependent_cond_bridge μ ℱ Pcond θ e hθ_meas he_adapt hcond_law fW hfW_meas t hbdd
    refine ⟨hfW_int, ?_⟩
    calc ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂μ
        = ∫ ω, μ[fun ω' ↦ ‖P (e t ω') θStar - θStar‖ | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
      _ = ∫ ω, (∫ e', ‖P e' θStar - θStar‖ ∂(Pcond (θ t ω))) ∂μ :=
          integral_congr_ae hfW_cond
      _ ≤ ∫ _ : Ω, σ ∂μ :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (integrable_const σ) (Filter.Eventually.of_forall fun ω ↦ hW_exp (θ t ω))
      _ = σ := by simp
  have hθ_aesm : ∀ t, AEStronglyMeasurable (θ t) μ :=
    fun t ↦ ((hθ_adapt t).mono (ℱ.le t)).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact contraction_expectation_trajectory μ Q P hQ_fix hρ0 hL0 hγ1 hQ hP θ e hstep hθ0
      (fun s ↦ (hbridge s).1) (fun s ↦ (hbridge s).2) hθ_aesm t
  · intro t
    exact contraction_expectation_orderGap μ Q P hQ_fix hρ0 hL0 hQ hP θ e hstep hθ0
      (fun s ↦ (hbridge s).1) (fun s ↦ (hbridge s).2) hθ_aesm t (hogap_meas t)
  · intro hσ0
    exact contraction_as_noiseless μ Q P hQ_fix hρ0 hL0 hQ hP θ e hstep
      (fun s ↦ (hbridge s).1) (fun s ↦ hσ0 ▸ (hbridge s).2)

/-- Empirical windowed stopping theorem under state-dependent sampling (`Pcond`) with uniform
conditional moment bounds and conditional local order-gap sensitivity. -/
theorem stopping_state_dependent {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Pcond : Kernel X E) [IsMarkovKernel Pcond] (Q : X → X) (P : E → X → X)
    {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M r μ_sens ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hγ1 : ρ * L < 1) (hμ : 0 < μ_sens) (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hW_meas : Measurable (fun e' ↦ ‖P e' θStar - θStar‖))
    (hW_bound : ∀ θ', ∀ᵐ e' ∂(Pcond θ'), ‖P e' θStar - θStar‖ ≤ M)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r,
      μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂(Pcond x))
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hcond_law : ∀ t {A : Set Ω} {B : Set E},
      MeasurableSet[ℱ t] A → MeasurableSet B →
      μ (A ∩ e t ⁻¹' B) = ∫⁻ ω in A, Pcond (θ t ω) B ∂μ) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂(Pcond (θ s ω))
    let t₀ := w + containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L)
    μ.real (hpGoodEvent Q P θ e g w T₀ η)ᶜ ≤ δ ∧
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ≤ (ε + η) / μ_sens ∧
      ‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨e', he'⟩ := (hW_bound θStar).exists; exact (norm_nonneg _).trans he'
  set γ : ℝ := ρ * L; set R₀ : ℝ := ‖θ₀ - θStar‖; set K : ℝ := hpEnvelope R₀ ρ L M
  set N : ℕ := hpStopSteps R₀ ε ρ L M; set T₀ : ℕ := w + N
  set η : ℝ := hpConcentrationRadius K w T₀ δ
  set g : ℕ → Ω → ℝ := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂(Pcond (θ s ω))
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have hθ_meas : ∀ t, Measurable[ℱ t] (θ t) := fun t ↦ (hθ_adapt t).measurable
  let fW : X × E → ℝ := fun p ↦ ‖P p.2 θStar - θStar‖
  have hfW_meas : StronglyMeasurable fW := (hW_meas.comp measurable_snd).stronglyMeasurable
  have hW_ae : ∀ s, ∀ᵐ ω ∂μ, ‖P (e s ω) θStar - θStar‖ ≤ M := by
    intro s
    have hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂(Pcond (θ s ω)), |fW (θ s ω, e')| ≤ M := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      filter_upwards [hW_bound (θ s ω)] with e' he'
      simpa [fW, abs_of_nonneg (norm_nonneg _)] using he'
    simpa [fW] using
      (state_dependent_cond_bridge μ ℱ Pcond θ e hθ_meas he_adapt hcond_law fW hfW_meas s hbdd).1
  have hstep_c : ∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - θStar‖ ≤ γ * ‖θ s ω - θStar‖ + ρ * M := by
    intro s; filter_upwards [hW_ae s] with ω hω
    rw [hstep s ω]
    calc ‖Q (P (e s ω) (θ s ω)) - θStar‖
        ≤ γ * ‖θ s ω - θStar‖ + ρ * ‖P (e s ω) θStar - θStar‖ :=
          norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s ω)) (θ s ω)
      _ ≤ γ * ‖θ s ω - θStar‖ + ρ * M := by gcongr
  have hdist_ae : ∀ᵐ ω ∂μ, ∀ s, ‖θ s ω - θStar‖ ≤ R₀ + ρ * M / (1 - γ) := by
    filter_upwards [ae_all_iff.mpr hstep_c] with ω hω s
    exact geom_path_uniform_bound (fun i ↦ θ i ω) θStar hγ0 hγ1 (mul_nonneg hρ0 hM0)
      (by rw [hθ0 ω]) hω s
  have hogap_bridge : ∀ s,
      (∀ᵐ ω ∂μ, orderGap Q P (θ s ω) (e s ω) ≤ K) ∧
      StronglyMeasurable[ℱ s] (g s) ∧
      μ[fun ω ↦ orderGap Q P (θ s ω) (e s ω) | ℱ s] =ᵐ[μ] g s := by
    intro s
    have hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂(Pcond (θ s ω)), |orderGap Q P (θ s ω) e'| ≤ K := by
      filter_upwards [hdist_ae] with ω hω
      filter_upwards [hW_bound (θ s ω)] with e' he'
      rw [abs_of_nonneg (orderGap_nonneg _ _ _ _)]
      calc orderGap Q P (θ s ω) e'
          ≤ 2 * γ * ‖θ s ω - θStar‖ + (1 + ρ) * ‖P e' θStar - θStar‖ :=
            orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP e') (θ s ω)
        _ ≤ 2 * γ * (R₀ + ρ * M / (1 - γ)) + (1 + ρ) * M := by gcongr; exact hω s
        _ = K := by dsimp only [K, γ]; rw [hpEnvelope_def]; ring
    obtain ⟨h1, _, h3, h4⟩ := state_dependent_cond_bridge μ ℱ Pcond θ e hθ_meas he_adapt hcond_law
      (fun p : X × E ↦ orderGap Q P p.1 p.2) hogap_meas s hbdd
    exact ⟨h1.mono fun ω hω ↦ le_trans (le_abs_self _) hω, h3, h4⟩
  have hg_upper : ∀ s, ∀ᵐ ω ∂μ, g s ω ≤ 2 * γ * ‖θ s ω - θStar‖ + (1 + ρ) * M :=
    fun s ↦ Filter.Eventually.of_forall fun ω ↦
      integral_orderGap_le_of_ae_bound (Pcond (θ s ω)) Q P hQ_fix hρ0 hL0 hM0
        hQ hP (hW_bound (θ s ω)) (θ s ω)
  have hK0 : 0 ≤ K := by dsimp only [K]; rw [hpEnvelope_def]; positivity
  have hbound_diff : ∀ s, ∀ᵐ ω ∂μ, |orderGap Q P (θ s ω) (e s ω) - g s ω| ≤ K := by
    intro s; filter_upwards [(hogap_bridge s).1, hdist_ae] with ω hω1 hω2
    have hg_nonneg : 0 ≤ g s ω := integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
    have hg_le_K : g s ω ≤ K := by
      calc g s ω
          ≤ 2 * γ * ‖θ s ω - θStar‖ + (1 + ρ) * M :=
            integral_orderGap_le_of_ae_bound (Pcond (θ s ω)) Q P hQ_fix hρ0 hL0 hM0
              hQ hP (hW_bound (θ s ω)) (θ s ω)
        _ ≤ 2 * γ * (R₀ + ρ * M / (1 - γ)) + (1 + ρ) * M := by gcongr; exact hω2 s
        _ = K := by dsimp only [K, γ]; rw [hpEnvelope_def]; ring
    exact abs_sub_le_of_nonneg_of_le (orderGap_nonneg _ _ _ _) hω1 hg_nonneg hg_le_K
  have hogap_step_meas : ∀ s,
      StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ orderGap Q P (θ s ω) (e s ω)) :=
    fun s ↦ hogap_meas.comp_measurable
      (((hθ_meas s).mono (ℱ.mono (Nat.le_succ s)) le_rfl).prodMk (he_adapt s))
  have hprob_compl := prob_compl_hpGoodEvent_le μ ℱ Q P θ e g hK0 hw (Nat.le_add_right w N) hδ0 hδ1
    hogap_step_meas (fun s ↦ (hogap_bridge s).2.1) (fun s ↦ (hogap_bridge s).2.2) hbound_diff
  have hprob_ge := prob_hpGoodEvent_ge μ ℱ Q P θ e g hK0 hw (Nat.le_add_right w N) hδ0 hδ1
    hogap_step_meas (fun s ↦ (hogap_bridge s).2.1) (fun s ↦ (hogap_bridge s).2.2) hbound_diff
  have hr : ρ * M / (1 - γ) < r := by
    have : 0 < (ε - boundedNoiseFloor ρ L M) / 4 := div_pos (sub_pos.mpr hε) (by norm_num); linarith
  exact ⟨hprob_compl, hprob_ge, stopping_hp_of_bounds μ Q P θ e g θStar hρ0 hL0 hγ1 hM0 hr hμ hε hw
    R₀ (norm_nonneg _) (fun ω ↦ by rw [hθ0 ω]) hstep_c hg_upper
    (fun s ↦ Filter.Eventually.of_forall fun ω hω ↦ hnondeg (θ s ω) hω) hw_cond
    (containmentTime_le_hpStopSteps (norm_nonneg _) hγ_pos hγ1 hε hcompat)⟩

end StateDependentSampling

end Papers.arxiv_2605_09968
