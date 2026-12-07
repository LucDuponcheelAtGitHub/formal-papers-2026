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

public import Papers.arxiv_2605_09968.Stopping

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Azuma

/-!
# Consolidation-Expansion Operator Mechanics: High-Probability Empirical Stopping

This module formalizes the bounded-noise high-probability empirical windowed stopping theory and
noisy operational excess-loss corollary of Section 4.7 of Debashis Guha's preprint
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Envelope, Step Budget, and Azuma--Hoeffding Concentration (Section 4.7)**:
   - `hpEnvelope`, `hpStopSteps`, `hpStopSteps_of_le`, `hpStopSteps_eq_ceil`,
     `hpConcentrationRadius`, `hpGoodEvent`, and `mem_hpGoodEvent_iff`.
   - `prob_compl_hpGoodEvent_le`, `prob_hpGoodEvent_ge`, and `prob_hpGoodEvent_ge_of_iid`.
2. **High-Probability Stopping Guarantees (Section 4.7)**:
   - `containmentTime_le_hpStopSteps` and `stopping_hp_of_bounds`.
   - `stopping_hp_time_bound`, `stopping_hp`, and `stopping_hp_of_init_mem`.
3. **Operational Stopping in the Bounded-Noise Regime (Section 4.7)**:
   - `operational_stopping_noisy`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.7 (`sec:theory_stopping`), Theorem `thm:stopping_hp` (Equations
    `\eqref{eq:w_condition}`, `\eqref{eq:noisy_compat}`, `\eqref{eq:gs_pathwise}`, and
    `\eqref{eq:two_sided}`):
    `hpEnvelope`, `hpStopSteps`, `hpConcentrationRadius`, `hpGoodEvent`,
    `prob_compl_hpGoodEvent_le`, `prob_hpGoodEvent_ge`, `prob_hpGoodEvent_ge_of_iid`,
    `containmentTime_le_hpStopSteps`, `stopping_hp_of_bounds`,
    `stopping_hp_time_bound`, `stopping_hp`, `stopping_hp_of_init_mem`.
  - Section 4.7, noisy high-probability part of Corollary `cor:op_stopping`:
    `operational_stopping_noisy`.

## Formalization Notes

- In Theorem `thm:stopping_hp`(ii)--(iii), the upper bound $\hat\tau_\varepsilon \leq T_0 =
  w + N_{\varepsilon,M}$ combines with $N_{\varepsilon,M} \geq T_0(r)$ rather than lower-bounding
  $\hat\tau_\varepsilon - w \geq T_0(r)$ when $R_0 > r - \rho M / (1 - \gamma)$. Starting the
  stopping search after post-transient burn-in $t_0 = w + T_0(r)$ (`stopping_hp`,
  `operational_stopping_noisy`) or initializing inside
  $\overline{B}(\theta^\star, r - \rho M / (1 - \gamma))$ (`stopping_hp_of_init_mem`) ensures the
  stopping window lies inside the local sensitivity ball.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### Section 4.7: High-Probability Empirical Windowed Stopping -/

section HighProbabilityStopping

/-- Pathwise order-gap envelope `K = 2 * ρ * L * (R₀ + ρ * M / (1 - ρ * L)) + (1 + ρ) * M`. -/
noncomputable def hpEnvelope (R₀ ρ L M : ℝ) : ℝ :=
  2 * ρ * L * (R₀ + ρ * M / (1 - ρ * L)) + (1 + ρ) * M

/-- Definitional unfolding of `hpEnvelope`. -/
theorem hpEnvelope_def (R₀ ρ L M : ℝ) :
    hpEnvelope R₀ ρ L M = 2 * ρ * L * (R₀ + ρ * M / (1 - ρ * L)) + (1 + ρ) * M := rfl

/-- Evaluation formula for `hpEnvelope`. -/
@[simp, grind =]
theorem hpEnvelope_apply (R₀ ρ L M : ℝ) :
    hpEnvelope R₀ ρ L M = 2 * ρ * L * (R₀ + ρ * M / (1 - ρ * L)) + (1 + ρ) * M := rfl

/-- Deterministic stopping step budget `N_{ε,M}` in the bounded-noise regime. -/
noncomputable def hpStopSteps (R₀ ε ρ L M : ℝ) : ℕ :=
  if 4 * R₀ ≤ ε - boundedNoiseFloor ρ L M then 0
  else if ρ * L = 0 then 0
  else Nat.ceil (Real.log (4 * R₀ / (ε - boundedNoiseFloor ρ L M)) / Real.log (1 / (ρ * L)))

/-- Definitional unfolding of `hpStopSteps`. -/
theorem hpStopSteps_def (R₀ ε ρ L M : ℝ) :
    hpStopSteps R₀ ε ρ L M =
      if 4 * R₀ ≤ ε - boundedNoiseFloor ρ L M then 0
      else if ρ * L = 0 then 0
      else Nat.ceil (Real.log (4 * R₀ / (ε - boundedNoiseFloor ρ L M)) / Real.log (1 / (ρ * L))) :=
  rfl

/-- Evaluation formula for `hpStopSteps`. -/
@[simp, grind =]
theorem hpStopSteps_apply (R₀ ε ρ L M : ℝ) :
    hpStopSteps R₀ ε ρ L M =
      if 4 * R₀ ≤ ε - boundedNoiseFloor ρ L M then 0
      else if ρ * L = 0 then 0
      else Nat.ceil (Real.log (4 * R₀ / (ε - boundedNoiseFloor ρ L M)) / Real.log (1 / (ρ * L))) :=
  rfl

/-- `hpStopSteps` vanishes when `4 * R₀ ≤ ε - boundedNoiseFloor ρ L M`. -/
theorem hpStopSteps_of_le {R₀ ε ρ L M : ℝ} (h : 4 * R₀ ≤ ε - boundedNoiseFloor ρ L M) :
    hpStopSteps R₀ ε ρ L M = 0 := by
  rw [hpStopSteps_def]; split_ifs; rfl

/-- Explicit logarithmic ceiling formula for `hpStopSteps` when `ρ * L ≠ 0` and
`ε - boundedNoiseFloor ρ L M < 4 * R₀`. -/
theorem hpStopSteps_eq_ceil {R₀ ε ρ L M : ℝ} (hγ0 : ρ * L ≠ 0)
    (h : ε - boundedNoiseFloor ρ L M < 4 * R₀) :
    hpStopSteps R₀ ε ρ L M =
      Nat.ceil (Real.log (4 * R₀ / (ε - boundedNoiseFloor ρ L M)) / Real.log (1 / (ρ * L))) := by
  rw [hpStopSteps_def]; split_ifs with h1
  · linarith
  · rfl

/-- Martingale concentration radius `η = K * Real.sqrt (2 * Real.log (2 * T₀ / δ) / w)`. -/
noncomputable def hpConcentrationRadius (K w T₀ δ : ℝ) : ℝ :=
  K * Real.sqrt (2 * Real.log (2 * T₀ / δ) / w)

/-- Definitional unfolding of `hpConcentrationRadius`. -/
theorem hpConcentrationRadius_def (K w T₀ δ : ℝ) :
    hpConcentrationRadius K w T₀ δ = K * Real.sqrt (2 * Real.log (2 * T₀ / δ) / w) := rfl

/-- Evaluation formula for `hpConcentrationRadius`. -/
@[simp, grind =]
theorem hpConcentrationRadius_apply (K w T₀ δ : ℝ) :
    hpConcentrationRadius K w T₀ δ = K * Real.sqrt (2 * Real.log (2 * T₀ / δ) / w) := rfl

/-- Uniform two-sided concentration event over `t ∈ Finset.Icc w T₀` comparing the empirical
windowed order-gap against the conditional expectation window average. -/
def hpGoodEvent {X E Ω : Type*} [PseudoMetricSpace X] (Q : X → X) (P : E → X → X)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ) (w T₀ : ℕ) (η : ℝ) : Set Ω :=
  {ω | ∀ t ∈ Finset.Icc w T₀,
    |empiricalOrderGapWindow Q P θ e t w ω - (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω| ≤
      η}

/-- Definitional unfolding of `hpGoodEvent`. -/
theorem hpGoodEvent_def {X E Ω : Type*} [PseudoMetricSpace X] (Q : X → X) (P : E → X → X)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ) (w T₀ : ℕ) (η : ℝ) :
    hpGoodEvent Q P θ e g w T₀ η =
      {ω | ∀ t ∈ Finset.Icc w T₀,
        |empiricalOrderGapWindow Q P θ e t w ω -
          (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω| ≤ η} := rfl

/-- Characterization of membership in `hpGoodEvent`. -/
@[simp, grind =]
theorem mem_hpGoodEvent_iff {X E Ω : Type*} [PseudoMetricSpace X] (Q : X → X) (P : E → X → X)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ) (w T₀ : ℕ) (η : ℝ) (ω : Ω) :
    ω ∈ hpGoodEvent Q P θ e g w T₀ η ↔
      ∀ t ∈ Finset.Icc w T₀,
        |empiricalOrderGapWindow Q P θ e t w ω -
          (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω| ≤ η := Iff.rfl

private lemma integrable_of_condExp_ae_eq_of_abs_sub_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X g : Ω → ℝ} (hX_meas : AEStronglyMeasurable X μ)
    (hcond : μ[X | m] =ᵐ[μ] g) {K : ℝ} (hbound : ∀ᵐ ω ∂μ, |X ω - g ω| ≤ K) :
    Integrable X μ ∧ Integrable g μ := by
  by_cases hX_int : Integrable X μ
  · exact ⟨hX_int, integrable_condExp.congr hcond⟩
  · have hg0 : g =ᵐ[μ] 0 := hcond.symm.trans (condExp_of_not_integrable hX_int).eventuallyEq
    have hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K := by
      filter_upwards [hbound, hg0] with ω hω hgω
      simp only [Pi.zero_apply] at hgω; rw [hgω, sub_zero] at hω; rwa [Real.norm_eq_abs]
    exact absurd (Integrable.of_bound hX_meas K hX_bdd) hX_int

private lemma window_diff_eq_sum_range {X E Ω : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    {w t : ℕ} (hwt : w ≤ t) (ω : Ω) :
    empiricalOrderGapWindow Q P θ e t w ω -
        (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω =
      ∑ j ∈ Finset.range w,
        (orderGap Q P (θ (t - w + j) ω) (e (t - w + j) ω) - g (t - w + j) ω) / w := by
  rw [empiricalOrderGapWindow_def, one_div, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hwt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Azuma--Hoeffding union bound for the concentration event `hpGoodEvent`:
`μ.real (hpGoodEvent Q P θ e g w T₀ (hpConcentrationRadius K w T₀ δ))ᶜ ≤ δ`. -/
theorem prob_compl_hpGoodEvent_le {X E Ω : Type*} [PseudoMetricSpace X]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    {K : ℝ} (hK : 0 ≤ K) {w T₀ : ℕ} (hw : 0 < w) (hwT : w ≤ T₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hogap_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ orderGap Q P (θ s ω) (e s ω)))
    (hg_meas : ∀ s, StronglyMeasurable[ℱ s] (g s))
    (hcond : ∀ s, μ[fun ω ↦ orderGap Q P (θ s ω) (e s ω) | ℱ s] =ᵐ[μ] g s)
    (hbound : ∀ s, ∀ᵐ ω ∂μ, |orderGap Q P (θ s ω) (e s ω) - g s ω| ≤ K) :
    μ.real (hpGoodEvent Q P θ e g w T₀ (hpConcentrationRadius K w T₀ δ))ᶜ ≤ δ := by
  set η : ℝ := hpConcentrationRadius K w T₀ δ
  have hη0 : 0 ≤ η := mul_nonneg hK (Real.sqrt_nonneg _)
  have hint : ∀ s, Integrable (fun ω ↦ orderGap Q P (θ s ω) (e s ω)) μ ∧ Integrable (g s) μ :=
    fun s ↦ integrable_of_condExp_ae_eq_of_abs_sub_le
      ((hogap_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable (hcond s) (hbound s)
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hη_zero : η = 0 := by simp [η]
    have hae_good : ∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η := by
      have hae_s : ∀ s, ∀ᵐ ω ∂μ, orderGap Q P (θ s ω) (e s ω) - g s ω = 0 :=
        fun s ↦ (hbound s).mono fun ω hω ↦ abs_nonpos_iff.mp hω
      filter_upwards [ae_all_iff.mpr hae_s] with ω hω
      rw [hpGoodEvent_def, Set.mem_ofPred_eq, hη_zero]; intro t ht
      rw [window_diff_eq_sum_range Q P θ e g (Finset.mem_Icc.mp ht).1 ω]
      have hsum0 : ∑ j ∈ Finset.range w,
          (orderGap Q P (θ (t - w + j) ω) (e (t - w + j) ω) - g (t - w + j) ω) / w = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hω (t - w + j), zero_div]
      rw [hsum0, abs_zero]
    have hcompl0 : μ (hpGoodEvent Q P θ e g w T₀ η)ᶜ = 0 := by
      rw [ae_iff] at hae_good; exact hae_good
    rw [measureReal_def, hcompl0, ENNReal.toReal_zero]; exact hδ0.le
  · let bad : ℕ → Set Ω := fun t ↦ {ω | η ≤ |empiricalOrderGapWindow Q P θ e t w ω -
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω|}
    have hsub : (hpGoodEvent Q P θ e g w T₀ η)ᶜ ⊆ ⋃ t ∈ Finset.Icc w T₀, bad t := by
      intro ω hω; rw [Set.mem_compl_iff, hpGoodEvent_def, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, ht⟩ := hω; rw [not_imp, not_le] at ht; exact Set.mem_biUnion ht.1 ht.2.le
    have h1T : (1 : ℝ) ≤ T₀ := by exact_mod_cast hw.trans_le hwT
    have hT0_pos : (0 : ℝ) < T₀ := by linarith
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have hsingle : ∀ t ∈ Finset.Icc w T₀, μ.real (bad t) ≤ δ / T₀ := by
      intro t ht; rw [Finset.mem_Icc] at ht
      let ℱ' : Filtration ℕ mΩ :=
        { seq := fun j ↦ ℱ (t - w + j + 1), mono' := fun i j hij ↦ ℱ.mono (by omega),
          le' := fun i ↦ ℱ.le (t - w + i + 1) }
      let Y : ℕ → Ω → ℝ := fun j ω ↦
        (orderGap Q P (θ (t - w + j) ω) (e (t - w + j) ω) - g (t - w + j) ω) / w
      let b : ℕ → ℝ≥0 := fun _ ↦ ⟨K / w, div_nonneg hK hw_pos.le⟩
      have hY_adapt : StronglyAdapted ℱ' Y := fun j ↦ by
        simp_rw [Y, div_eq_inv_mul]
        exact stronglyMeasurable_const.mul
          ((hogap_meas (t - w + j)).sub ((hg_meas (t - w + j)).mono (ℱ.mono (Nat.le_succ _))))
      have hY_bound : ∀ j < w, ∀ᵐ ω ∂μ, |Y j ω| ≤ (b j : ℝ) := by
        intro j _; filter_upwards [hbound (t - w + j)] with ω hω
        dsimp only [Y, b, NNReal.coe_mk]; rw [abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right hω hw_pos.le
      have hY_mean0 : ∫ ω, Y 0 ω ∂μ = 0 := by
        let s₀ : ℕ := t - w + 0
        have heq_int : ∫ ω, orderGap Q P (θ s₀ ω) (e s₀ ω) ∂μ = ∫ ω, g s₀ ω ∂μ := by
          rw [← integral_condExp (ℱ.le s₀)]; exact integral_congr_ae (hcond s₀)
        rw [integral_div (w : ℝ), integral_sub (hint s₀).1 (hint s₀).2, heq_int, sub_self, zero_div]
      have hY_mean : ∀ j < w - 1, μ[Y (j + 1) | ℱ' j] =ᵐ[μ] 0 := by
        intro j _; let s : ℕ := t - w + j + 1
        have hs_eq : t - w + (j + 1) = s := by omega
        have hY_eq : Y (j + 1) = (w : ℝ)⁻¹ • (fun ω ↦ orderGap Q P (θ s ω) (e s ω) - g s ω) := by
          ext ω; simp [Y, hs_eq, div_eq_inv_mul]
        have hg_self : μ[g s | ℱ s] =ᵐ[μ] g s :=
          (condExp_of_stronglyMeasurable (ℱ.le s) (hg_meas s) (hint s).2).eventuallyEq
        change μ[Y (j + 1) | ℱ s] =ᵐ[μ] 0; rw [hY_eq]
        refine (condExp_smul (m := ℱ s) (w : ℝ)⁻¹ _).trans ?_
        have hsub_ce : μ[fun ω ↦ orderGap Q P (θ s ω) (e s ω) - g s ω | ℱ s] =ᵐ[μ] 0 := by
          refine (condExp_sub (m := ℱ s) (hint s).1 (hint s).2).trans ?_
          filter_upwards [hcond s, hg_self] with ω h1 h2; simp [h1, h2]
        filter_upwards [hsub_ce] with ω hω; simp [hω]
      have hazuma :=
        TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
          (μ := μ) hY_adapt w hY_bound hY_mean0 hY_mean hη0
      have hbad_eq : bad t = {ω | η ≤ |∑ j ∈ Finset.range w, Y j ω|} := by
        ext ω; simp only [bad, Y, Set.mem_ofPred_eq, window_diff_eq_sum_range Q P θ e g ht.1 ω]
      rw [hbad_eq]; refine hazuma.trans ?_
      have hlog_nonneg : 0 ≤ Real.log (2 * T₀ / δ) := by
        refine Real.log_nonneg ?_; rw [one_le_div hδ0]; linarith
      have hη_sq : η ^ 2 = K ^ 2 * (2 * Real.log (2 * T₀ / δ) / w) := by
        dsimp only [η]; rw [hpConcentrationRadius_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_b : ∑ j ∈ Finset.range w, (b j : ℝ) ^ 2 = K ^ 2 / w := by
        simp only [b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        change (w : ℝ) * (K / w) ^ 2 = K ^ 2 / w; field_simp
      have hexp_eq : -η ^ 2 / (2 * ∑ j ∈ Finset.range w, (b j : ℝ) ^ 2) =
          -Real.log (2 * T₀ / δ) := by rw [hη_sq, hsum_b]; field_simp
      rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity)]
      exact le_of_eq (by field_simp)
    have hcard_le : ((Finset.Icc w T₀).card : ℝ) ≤ T₀ := by
      rw [Nat.card_Icc]; exact_mod_cast (show T₀ + 1 - w ≤ T₀ by omega)
    have hsum_le : ∑ t ∈ Finset.Icc w T₀, μ.real (bad t) ≤ (T₀ : ℝ) * (δ / T₀) := by
      calc ∑ t ∈ Finset.Icc w T₀, μ.real (bad t)
          ≤ ∑ t ∈ Finset.Icc w T₀, δ / T₀ := Finset.sum_le_sum hsingle
        _ = ((Finset.Icc w T₀).card : ℝ) * (δ / T₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T₀ : ℝ) * (δ / T₀) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc μ.real (hpGoodEvent Q P θ e g w T₀ η)ᶜ
        ≤ μ.real (⋃ t ∈ Finset.Icc w T₀, bad t) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ t ∈ Finset.Icc w T₀, μ.real (bad t) :=
          measureReal_biUnion_finset_le (Finset.Icc w T₀) bad
      _ ≤ (T₀ : ℝ) * (δ / T₀) := hsum_le
      _ = δ := mul_div_cancel₀ δ hT0_pos.ne'

/-- Lower bound `1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ (hpConcentrationRadius K w T₀ δ))`. -/
theorem prob_hpGoodEvent_ge {X E Ω : Type*} [PseudoMetricSpace X]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    {K : ℝ} (hK : 0 ≤ K) {w T₀ : ℕ} (hw : 0 < w) (hwT : w ≤ T₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hogap_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ orderGap Q P (θ s ω) (e s ω)))
    (hg_meas : ∀ s, StronglyMeasurable[ℱ s] (g s))
    (hcond : ∀ s, μ[fun ω ↦ orderGap Q P (θ s ω) (e s ω) | ℱ s] =ᵐ[μ] g s)
    (hbound : ∀ s, ∀ᵐ ω ∂μ, |orderGap Q P (θ s ω) (e s ω) - g s ω| ≤ K) :
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ (hpConcentrationRadius K w T₀ δ)) := by
  set η : ℝ := hpConcentrationRadius K w T₀ δ; set G : Set Ω := hpGoodEvent Q P θ e g w T₀ η
  have hG_eq : G = ⋂ t ∈ Finset.Icc w T₀, {ω | |empiricalOrderGapWindow Q P θ e t w ω -
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω| ≤ η} := by
    ext ω; simp [G, hpGoodEvent_def]
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]; refine Finset.measurableSet_biInter (Finset.Icc w T₀) fun t _ ↦ ?_
    have hemp_meas : Measurable (fun ω ↦ empiricalOrderGapWindow Q P θ e t w ω) := by
      simp_rw [empiricalOrderGapWindow_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
        (hogap_meas s).measurable.mono (ℱ.le (s + 1)) le_rfl)
    have hg_sum_meas : Measurable (fun ω ↦ (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (t - w) t, g s ω) :=
      measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
        (hg_meas s).measurable.mono (ℱ.le s) le_rfl)
    exact measurableSet_le (hemp_meas.sub hg_sum_meas).norm measurable_const
  have hcompl := prob_compl_hpGoodEvent_le μ ℱ Q P θ e g hK hw hwT hδ0 hδ1
    hogap_meas hg_meas hcond hbound
  have hcompl_eq : μ.real Gᶜ = 1 - μ.real G := by rw [measureReal_compl hG_meas, probReal_univ]
  linarith

/-- Lower bound `1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ (hpConcentrationRadius K w T₀ δ))`
for an `ℱ`-adapted state process `θ` driven by `ℱ t`-independent events `e t` of common law `μE`
around an abstract center `c` under pathwise containment and an almost-everywhere pointwise
order-gap upper bound. -/
lemma prob_hpGoodEvent_ge_of_iid {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (c : X)
    {R₀ ρ L M δ : ℝ} (hR0 : 0 ≤ R₀) (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hM0 : 0 ≤ M) {w T₀ : ℕ} (hw : 0 < w) (hwT : w ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hdist_ae : ∀ᵐ ω ∂μ, ∀ s, ‖θ s ω - c‖ ≤ R₀ + ρ * M / (1 - ρ * L))
    (hogap_pw : ∀ x, ∀ᵐ e' ∂μE, orderGap Q P x e' ≤ 2 * (ρ * L) * ‖x - c‖ + (1 + ρ) * M) :
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e
      (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) w T₀
      (hpConcentrationRadius (hpEnvelope R₀ ρ L M) w T₀ δ)) := by
  set γ : ℝ := ρ * L
  set K : ℝ := hpEnvelope R₀ ρ L M
  set g : ℕ → Ω → ℝ := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hK0 : 0 ≤ K := by dsimp only [K]; rw [hpEnvelope_def]; positivity
  have hθ_meas : ∀ t, Measurable[ℱ t] (θ t) := fun t ↦ (hθ_adapt t).measurable
  have hogap_bridge : ∀ s,
      (∀ᵐ ω ∂μ, orderGap Q P (θ s ω) (e s ω) ≤ K) ∧
      StronglyMeasurable[ℱ s] (g s) ∧
      μ[fun ω ↦ orderGap Q P (θ s ω) (e s ω) | ℱ s] =ᵐ[μ] g s := by
    intro s
    have hbdd : ∀ᵐ ω ∂μ, ∀ᵐ e' ∂μE, |orderGap Q P (θ s ω) e'| ≤ K := by
      filter_upwards [hdist_ae] with ω hω
      filter_upwards [hogap_pw (θ s ω)] with e' he'
      rw [abs_of_nonneg (orderGap_nonneg _ _ _ _)]
      calc orderGap Q P (θ s ω) e'
          ≤ 2 * γ * ‖θ s ω - c‖ + (1 + ρ) * M := he'
        _ ≤ 2 * γ * (R₀ + ρ * M / (1 - γ)) + (1 + ρ) * M := by gcongr; exact hω s
        _ = K := by dsimp only [K, γ]; rw [hpEnvelope_def]; ring
    obtain ⟨h1, _, h3, h4⟩ := iid_cond_bridge μ ℱ μE θ e hθ_meas he_adapt he_indep he_law
      (fun p : X × E ↦ orderGap Q P p.1 p.2) hogap_meas s hbdd
    exact ⟨h1.mono fun ω hω ↦ (le_abs_self _).trans hω, h3, h4⟩
  have hogap_int_le : ∀ x : X, ∫ e', orderGap Q P x e' ∂μE ≤ 2 * γ * ‖x - c‖ + (1 + ρ) * M := by
    intro x
    have hdom : Integrable (fun _ : E ↦ 2 * γ * ‖x - c‖ + (1 + ρ) * M) μE := integrable_const _
    have hmeas_x : StronglyMeasurable (fun e' ↦ orderGap Q P x e') :=
      hogap_meas.comp_measurable measurable_prodMk_left
    have hint_x : Integrable (fun e' ↦ orderGap Q P x e') μE :=
      hdom.mono' hmeas_x.aestronglyMeasurable ((hogap_pw x).mono fun e' he' ↦ by
        rwa [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)])
    exact (integral_mono_ae hint_x hdom (hogap_pw x)).trans_eq (by simp)
  have hbound_diff : ∀ s, ∀ᵐ ω ∂μ, |orderGap Q P (θ s ω) (e s ω) - g s ω| ≤ K := by
    intro s; filter_upwards [(hogap_bridge s).1, hdist_ae] with ω hω1 hω2
    have hg_nonneg : 0 ≤ g s ω := integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
    have hg_le_K : g s ω ≤ K := by
      calc g s ω
          ≤ 2 * γ * ‖θ s ω - c‖ + (1 + ρ) * M := hogap_int_le (θ s ω)
        _ ≤ 2 * γ * (R₀ + ρ * M / (1 - γ)) + (1 + ρ) * M := by gcongr; exact hω2 s
        _ = K := by dsimp only [K, γ]; rw [hpEnvelope_def]; ring
    exact abs_sub_le_of_nonneg_of_le (orderGap_nonneg _ _ _ _) hω1 hg_nonneg hg_le_K
  have hogap_step_meas : ∀ s,
      StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ orderGap Q P (θ s ω) (e s ω)) :=
    fun s ↦ hogap_meas.comp_measurable
      (((hθ_meas s).mono (ℱ.mono (Nat.le_succ s)) le_rfl).prodMk (he_adapt s))
  exact prob_hpGoodEvent_ge μ ℱ Q P θ e g hK0 hw hwT hδ0 hδ1
    hogap_step_meas (fun s ↦ (hogap_bridge s).2.1) (fun s ↦ (hogap_bridge s).2.2) hbound_diff

/-- Under noisy compatibility `ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r`, the
containment time into `Metric.closedBall c r` is at most `hpStopSteps R₀ ε ρ L M`. -/
lemma containmentTime_le_hpStopSteps {R₀ r ρ L M ε : ℝ}
    (hR0 : 0 ≤ R₀) (hγ0 : 0 < ρ * L) (hγ1 : ρ * L < 1)
    (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r) :
    containmentTime R₀ r ρ M (ρ * L) ≤ hpStopSteps R₀ ε ρ L M := by
  set γ : ℝ := ρ * L; set δ_r : ℝ := r - ρ * M / (1 - γ); set Δ : ℝ := ε - boundedNoiseFloor ρ L M
  have hΔ0 : 0 < Δ := sub_pos.mpr hε
  have h4 : Δ / 4 ≤ δ_r := by dsimp only [δ_r, Δ]; linarith
  have hδ_pos : 0 < δ_r := by linarith
  rw [containmentTime_def]; split_ifs with hRr hγ_eq
  · exact Nat.zero_le _
  · exact absurd hγ_eq hγ0.ne'
  · have hRr_gt : δ_r < R₀ := lt_of_not_ge hRr
    have hΔ_lt : Δ < 4 * R₀ := by linarith
    rw [hpStopSteps_eq_ceil hγ0.ne' hΔ_lt]; refine Nat.ceil_mono ?_
    have hlog_γ : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ0 hγ1)
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (hδ_pos.trans hRr_gt) hδ_pos) ?_) hlog_γ.le
    rw [div_le_div_iff₀ hδ_pos hΔ0]
    have h4' : Δ ≤ 4 * δ_r := by linarith
    calc R₀ * Δ ≤ R₀ * (4 * δ_r) := mul_le_mul_of_nonneg_left h4' hR0
      _ = 4 * R₀ * δ_r := by ring

private lemma stopping_hp_T₀_le {X E Ω : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    (c : X) {ρ L M ε δ R₀ : ℝ} {w : ℕ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hM0 : 0 ≤ M)
    (hε : boundedNoiseFloor ρ L M < ε) (hw : 0 < w) (hR0_nonneg : 0 ≤ R₀)
    (hw_cond : 8 * (hpEnvelope R₀ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps R₀ ε ρ L M : ℕ) : ℝ) / δ) ≤ w)
    (ω : Ω) (hω0 : ‖θ 0 ω - c‖ ≤ R₀)
    (hω_step : ∀ s, ‖θ (s + 1) ω - c‖ ≤ (ρ * L) * ‖θ s ω - c‖ + ρ * M)
    (hω_g : ∀ s, g s ω ≤ 2 * (ρ * L) * ‖θ s ω - c‖ + (1 + ρ) * M)
    (hωG : ω ∈ hpGoodEvent Q P θ e g w (w + hpStopSteps R₀ ε ρ L M)
      (hpConcentrationRadius (hpEnvelope R₀ ρ L M) w
        ((w + hpStopSteps R₀ ε ρ L M : ℕ) : ℝ) δ)) :
    empiricalOrderGapWindow Q P θ e (w + hpStopSteps R₀ ε ρ L M) w ω ≤ ε := by
  set γ : ℝ := ρ * L; set K : ℝ := hpEnvelope R₀ ρ L M
  set N : ℕ := hpStopSteps R₀ ε ρ L M; set T₀ : ℕ := w + N
  set η : ℝ := hpConcentrationRadius K w T₀ δ; set Δ : ℝ := ε - boundedNoiseFloor ρ L M
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hΔ0 : 0 < Δ := sub_pos.mpr hε
  have hK0 : 0 ≤ K := by dsimp only [K]; rw [hpEnvelope_def]; positivity
  have hη_le : η ≤ Δ / 2 := by
    rcases eq_or_lt_of_le hK0 with hK_eq | hK_pos
    · have : η = 0 := by simp [η, ← hK_eq]
      linarith
    · have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
      have hdiv_le : 2 * Real.log (2 * (T₀ : ℝ) / δ) / w ≤ (Δ / (2 * K)) ^ 2 := by
        rw [div_le_iff₀ hw_pos]
        have hmul := mul_le_mul_of_nonneg_left hw_cond (by positivity : 0 ≤ (Δ / (2 * K)) ^ 2)
        have heq : (Δ / (2 * K)) ^ 2 * (8 * K ^ 2 / Δ ^ 2 * Real.log (2 * (T₀ : ℝ) / δ)) =
            2 * Real.log (2 * (T₀ : ℝ) / δ) := by field_simp; ring
        linarith
      calc η = K * Real.sqrt (2 * Real.log (2 * (T₀ : ℝ) / δ) / w) := rfl
        _ ≤ K * Real.sqrt ((Δ / (2 * K)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hK0
        _ = Δ / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  have hstep_bound : 2 * γ ^ (N + 1) * R₀ ≤ Δ / 2 := by
    dsimp only [N]; rw [hpStopSteps_def]; split_ifs with h1 h2
    · rw [pow_one]
      calc 2 * γ * R₀ ≤ 2 * 1 * R₀ := mul_le_mul_of_nonneg_right (by linarith) hR0_nonneg
        _ ≤ Δ / 2 := by linarith
    · have hγ_eq : γ = 0 := h2; rw [pow_one, hγ_eq, mul_zero, zero_mul]; linarith
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm h2)
      have hΔ_lt : Δ < 4 * R₀ := lt_of_not_ge h1
      have hR0_pos : 0 < R₀ := by
        by_contra! hR0_le
        have : 4 * R₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hR0_le; linarith
      set M_c := Nat.ceil (Real.log (4 * R₀ / Δ) / Real.log (1 / γ))
      have hgeom : γ ^ M_c * (4 * R₀) ≤ Δ :=
        geom_mul_le_of_ceil (by positivity) hΔ0 hγ_pos hγ1 (Nat.le_ceil _)
      calc 2 * γ ^ (M_c + 1) * R₀ = γ * (γ ^ M_c * (4 * R₀)) / 2 := by ring
        _ ≤ 1 * Δ / 2 := div_le_div_of_nonneg_right
            (mul_le_mul hγ1.le hgeom (by positivity) zero_le_one) (by norm_num)
        _ = Δ / 2 := by ring
  rw [hpGoodEvent_def, Set.mem_ofPred_eq] at hωG
  have hT₀_mem : T₀ ∈ Finset.Icc w T₀ := Finset.mem_Icc.mpr ⟨Nat.le_add_right w N, le_rfl⟩
  have hupper : empiricalOrderGapWindow Q P θ e T₀ w ω -
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (T₀ - w) T₀, g s ω ≤ η :=
    (abs_sub_le_iff.mp (hωG T₀ hT₀_mem)).1
  have hg_term : ∀ s ∈ Finset.Ico (T₀ - w) T₀, g s ω ≤ Δ / 2 + boundedNoiseFloor ρ L M := by
    intro s hs; have hNs : N ≤ s := by rw [Finset.mem_Ico] at hs; omega
    have hdist_s : ‖θ s ω - c‖ ≤ γ ^ s * R₀ + ρ * M / (1 - γ) := by
      have h0 := geom_path_bound_from (fun i ↦ θ i ω) c hγ0 hγ1 hω_step 0 s; rw [zero_add] at h0
      have hfrac : (1 - γ ^ s) / (1 - γ) ≤ 1 / (1 - γ) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 s)) h1γ.le
      calc ‖θ s ω - c‖ ≤ γ ^ s * ‖θ 0 ω - c‖ + ρ * M * ((1 - γ ^ s) / (1 - γ)) := h0
        _ ≤ γ ^ s * R₀ + ρ * M * (1 / (1 - γ)) := by gcongr
        _ = γ ^ s * R₀ + ρ * M / (1 - γ) := by rw [mul_one_div]
    have hpow_le : γ ^ (s + 1) ≤ γ ^ (N + 1) := pow_le_pow_of_le_one hγ0 hγ1.le (by omega)
    calc g s ω ≤ 2 * γ * ‖θ s ω - c‖ + (1 + ρ) * M := hω_g s
      _ ≤ 2 * γ * (γ ^ s * R₀ + ρ * M / (1 - γ)) + (1 + ρ) * M := by gcongr
      _ = 2 * γ ^ (s + 1) * R₀ + boundedNoiseFloor ρ L M := by
          rw [boundedNoiseFloor_def]; dsimp only [γ]; ring
      _ ≤ 2 * γ ^ (N + 1) * R₀ + boundedNoiseFloor ρ L M := by gcongr
      _ ≤ Δ / 2 + boundedNoiseFloor ρ L M := by gcongr
  have hcard : (Finset.Ico (T₀ - w) T₀).card = w := by rw [Nat.card_Ico]; omega
  have havg_le : (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (T₀ - w) T₀, g s ω ≤
      Δ / 2 + boundedNoiseFloor ρ L M := by
    have hsum_le : ∑ s ∈ Finset.Ico (T₀ - w) T₀, g s ω ≤
        (w : ℝ) * (Δ / 2 + boundedNoiseFloor ρ L M) :=
      (Finset.sum_le_sum hg_term).trans_eq (by rw [Finset.sum_const, hcard, nsmul_eq_mul])
    calc (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (T₀ - w) T₀, g s ω
        ≤ (1 / (w : ℝ)) * ((w : ℝ) * (Δ / 2 + boundedNoiseFloor ρ L M)) := by gcongr
      _ = Δ / 2 + boundedNoiseFloor ρ L M := by
          rw [one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hw.ne')]
  linarith

private lemma stopping_hp_core_time {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    (c : X) {ρ L M ε δ : ℝ} {w : ℕ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hM0 : 0 ≤ M)
    (hε : boundedNoiseFloor ρ L M < ε) (hw : 0 < w)
    (R₀ : ℝ) (hR0_nonneg : 0 ≤ R₀) (hθ0 : ∀ ω, ‖θ 0 ω - c‖ ≤ R₀)
    (hstep_c : ∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - c‖ ≤ (ρ * L) * ‖θ s ω - c‖ + ρ * M)
    (hg_upper : ∀ s, ∀ᵐ ω ∂μ, g s ω ≤ 2 * (ρ * L) * ‖θ s ω - c‖ + (1 + ρ) * M)
    (hw_cond : 8 * (hpEnvelope R₀ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps R₀ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope R₀ ρ L M
    let T₀ := w + hpStopSteps R₀ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let G := hpGoodEvent Q P θ e g w T₀ η
    ∀ᵐ ω ∂μ, ω ∈ G → ∀ t₀ : ℕ, t₀ ≤ T₀ →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε := by
  set K : ℝ := hpEnvelope R₀ ρ L M
  set N : ℕ := hpStopSteps R₀ ε ρ L M; set T₀ : ℕ := w + N
  set η : ℝ := hpConcentrationRadius K w T₀ δ; set G : Set Ω := hpGoodEvent Q P θ e g w T₀ η
  filter_upwards [ae_all_iff.mpr hstep_c, ae_all_iff.mpr hg_upper] with ω hω_step hω_g hωG t₀ ht₀_le
  dsimp only [G, T₀, η, K, N] at hωG
  have hT₀_emp : empiricalOrderGapWindow Q P θ e T₀ w ω ≤ ε :=
    stopping_hp_T₀_le Q P θ e g c hρ0 hL0 hγ1 hM0 hε hw hR0_nonneg hw_cond ω
      (hθ0 ω) hω_step hω_g hωG
  have hne : ∃ t, t₀ ≤ t ∧ empiricalOrderGapWindow Q P θ e t w ω ≤ ε := ⟨T₀, ht₀_le, hT₀_emp⟩
  exact ⟨le_stoppingTimeFrom hne, stoppingTimeFrom_le ht₀_le hT₀_emp, apply_stoppingTimeFrom_le hne⟩

private lemma stopping_hp_core {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ)
    (c : X) {ρ L M r μ_sens ε δ : ℝ} {w : ℕ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hM0 : 0 ≤ M)
    (hr : ρ * M / (1 - ρ * L) < r) (hμ : 0 < μ_sens)
    (hε : boundedNoiseFloor ρ L M < ε) (hw : 0 < w)
    (R₀ : ℝ) (hR0_nonneg : 0 ≤ R₀) (hθ0 : ∀ ω, ‖θ 0 ω - c‖ ≤ R₀)
    (hstep_c : ∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - c‖ ≤ (ρ * L) * ‖θ s ω - c‖ + ρ * M)
    (hg_upper : ∀ s, ∀ᵐ ω ∂μ, g s ω ≤ 2 * (ρ * L) * ‖θ s ω - c‖ + (1 + ρ) * M)
    (hg_lower : ∀ s, ∀ᵐ ω ∂μ, θ s ω ∈ Metric.closedBall c r → μ_sens * ‖θ s ω - c‖ ≤ g s ω)
    (hw_cond : 8 * (hpEnvelope R₀ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps R₀ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope R₀ ρ L M
    let T₀ := w + hpStopSteps R₀ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let G := hpGoodEvent Q P θ e g w T₀ η
    (∀ᵐ ω ∂μ, ω ∈ G → ∀ t₀ : ℕ, t₀ ≤ T₀ →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε) ∧
    (∀ᵐ ω ∂μ, ω ∈ G → ∀ t₀ : ℕ,
      w + containmentTime R₀ r ρ M (ρ * L) ≤ t₀ → t₀ ≤ T₀ →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ ≤ (ε + η) / μ_sens ∧
        ‖θ hatTau ω - c‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)) := by
  set γ : ℝ := ρ * L; set K : ℝ := hpEnvelope R₀ ρ L M
  set N : ℕ := hpStopSteps R₀ ε ρ L M; set T₀ : ℕ := w + N
  set η : ℝ := hpConcentrationRadius K w T₀ δ; set G : Set Ω := hpGoodEvent Q P θ e g w T₀ η
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨stopping_hp_core_time μ Q P θ e g c hρ0 hL0 hγ1 hM0 hε hw R₀ hR0_nonneg hθ0
    hstep_c hg_upper hw_cond, ?_⟩
  filter_upwards [ae_all_iff.mpr hstep_c, ae_all_iff.mpr hg_upper, ae_all_iff.mpr hg_lower]
    with ω hω_step hω_g hω_low hωG t₀ ht₀_ge ht₀_le
  dsimp only [G, T₀, η, K, N] at hωG
  set hatTau : ℕ := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
  have hT₀_emp : empiricalOrderGapWindow Q P θ e T₀ w ω ≤ ε :=
    stopping_hp_T₀_le Q P θ e g c hρ0 hL0 hγ1 hM0 hε hw hR0_nonneg hw_cond ω
      (hθ0 ω) hω_step hω_g hωG
  have hne : ∃ t, t₀ ≤ t ∧ empiricalOrderGapWindow Q P θ e t w ω ≤ ε := ⟨T₀, ht₀_le, hT₀_emp⟩
  have ht₀_tau : t₀ ≤ hatTau := le_stoppingTimeFrom hne
  have htau_T₀ : hatTau ≤ T₀ := stoppingTimeFrom_le ht₀_le hT₀_emp
  have hwin_emp : empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε := apply_stoppingTimeFrom_le hne
  have htau_mem : hatTau ∈ Finset.Icc w T₀ := Finset.mem_Icc.mpr ⟨by omega, htau_T₀⟩
  rw [hpGoodEvent_def, Set.mem_ofPred_eq] at hωG
  have hlower : (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, g s ω -
      empiricalOrderGapWindow Q P θ e hatTau w ω ≤ η :=
    (abs_sub_le_iff.mp (hωG hatTau htau_mem)).2
  have hwin_g : (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, g s ω ≤ ε + η := by linarith
  have hcont : ∀ s ≥ containmentTime R₀ r ρ M γ, θ s ω ∈ Metric.closedBall c r := by
    intro s hs; rw [mem_closedBall_iff_norm]
    have h0 := geom_path_bound_from (fun i ↦ θ i ω) c hγ0 hγ1 hω_step 0 s; rw [zero_add] at h0
    have hfrac : (1 - γ ^ s) / (1 - γ) ≤ 1 / (1 - γ) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 s)) h1γ.le
    have hdec := geom_decay_le_of_containmentTime hR0_nonneg hγ0 hγ1 hr hs
    calc ‖θ s ω - c‖ ≤ γ ^ s * ‖θ 0 ω - c‖ + ρ * M * ((1 - γ ^ s) / (1 - γ)) := h0
      _ ≤ γ ^ s * R₀ + ρ * M * (1 / (1 - γ)) := by gcongr; exact hθ0 ω
      _ = γ ^ s * R₀ + ρ * M / (1 - γ) := by rw [mul_one_div]
      _ ≤ (r - ρ * M / (1 - γ)) + ρ * M / (1 - γ) := by gcongr
      _ = r := sub_add_cancel r (ρ * M / (1 - γ))
  have havg_dist : (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ ≤
      (ε + η) / μ_sens := by
    have hsum_le : μ_sens * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ ≤
        ∑ s ∈ Finset.Ico (hatTau - w) hatTau, g s ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ hω_low s (hcont s (by rw [Finset.mem_Ico] at hs; omega))
    have hmul_le : μ_sens * ((1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖) ≤
        ε + η := by
      calc μ_sens * ((1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖)
          = (1 / (w : ℝ)) * (μ_sens * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖) := by
            ring
        _ ≤ (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, g s ω :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ ε + η := hwin_g
    exact (le_div_iff₀' hμ).mpr hmul_le
  refine ⟨ht₀_tau, htau_T₀, hwin_emp, havg_dist, ?_⟩
  have hIco_ne : (Finset.Ico (hatTau - w) hatTau).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hpigeon : ∃ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ ≤ (ε + η) / μ_sens := by
    by_contra! hgt
    have hcard : (Finset.Ico (hatTau - w) hatTau).card = w := by rw [Nat.card_Ico]; omega
    have hsum_lt : (w : ℝ) * ((ε + η) / μ_sens) <
        ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ := by
      simpa [Finset.sum_const, hcard, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hIco_ne hgt
    have havg_lt : (ε + η) / μ_sens <
        (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ := by
      calc (ε + η) / μ_sens
          = (1 / (w : ℝ)) * ((w : ℝ) * ((ε + η) / μ_sens)) := by
              rw [one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hw.ne')]
        _ < (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ :=
            mul_lt_mul_of_pos_left hsum_lt (by positivity)
    linarith
  obtain ⟨s_dag, hs_dag, hs_dist⟩ := hpigeon
  have hs_ico := Finset.mem_Ico.mp hs_dag
  have hdiff_eq : s_dag + (hatTau - s_dag) = hatTau := Nat.add_sub_of_le hs_ico.2.le
  have hfrom := geom_path_bound_from (fun i ↦ θ i ω) c hγ0 hγ1 hω_step s_dag (hatTau - s_dag)
  rw [hdiff_eq] at hfrom
  have hpow1 : γ ^ (hatTau - s_dag) ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have hfrac1 : (1 - γ ^ (hatTau - s_dag)) / (1 - γ) ≤ 1 / (1 - γ) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 _)) h1γ.le
  calc ‖θ hatTau ω - c‖
      ≤ γ ^ (hatTau - s_dag) * ‖θ s_dag ω - c‖ +
          ρ * M * ((1 - γ ^ (hatTau - s_dag)) / (1 - γ)) := hfrom
    _ ≤ 1 * ‖θ s_dag ω - c‖ + ρ * M * (1 / (1 - γ)) := by gcongr
    _ = ‖θ s_dag ω - c‖ + ρ * M / (1 - γ) := by rw [one_mul, mul_one_div]
    _ ≤ (ε + η) / μ_sens + ρ * M / (1 - γ) := by gcongr

/-- Core empirical windowed stopping lemma on `hpGoodEvent` from abstract pathwise contraction,
conditional-mean upper envelope, and local sensitivity bounds around center `c`. -/
lemma stopping_hp_of_bounds {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : X → X) (P : E → X → X) (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (g : ℕ → Ω → ℝ) (c : X)
    {ρ L M r μ_sens ε δ : ℝ} {w : ℕ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1) (hM0 : 0 ≤ M)
    (hr : ρ * M / (1 - ρ * L) < r) (hμ : 0 < μ_sens)
    (hε : boundedNoiseFloor ρ L M < ε) (hw : 0 < w)
    (R₀ : ℝ) (hR0_nonneg : 0 ≤ R₀) (hθ0 : ∀ ω, ‖θ 0 ω - c‖ ≤ R₀)
    (hstep_c : ∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - c‖ ≤ (ρ * L) * ‖θ s ω - c‖ + ρ * M)
    (hg_upper : ∀ s, ∀ᵐ ω ∂μ, g s ω ≤ 2 * (ρ * L) * ‖θ s ω - c‖ + (1 + ρ) * M)
    (hg_lower : ∀ s, ∀ᵐ ω ∂μ, θ s ω ∈ Metric.closedBall c r → μ_sens * ‖θ s ω - c‖ ≤ g s ω)
    (hw_cond : 8 * (hpEnvelope R₀ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps R₀ ε ρ L M : ℕ) : ℝ) / δ) ≤ w)
    (ht_cont_le : containmentTime R₀ r ρ M (ρ * L) ≤ hpStopSteps R₀ ε ρ L M) :
    let K := hpEnvelope R₀ ρ L M
    let T₀ := w + hpStopSteps R₀ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let t₀ := w + containmentTime R₀ r ρ M (ρ * L)
    ∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - c‖ ≤ (ε + η) / μ_sens ∧
      ‖θ hatTau ω - c‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L) := by
  have hcore := (stopping_hp_core μ Q P θ e g c hρ0 hL0 hγ1 hM0 hr hμ hε hw
    R₀ hR0_nonneg hθ0 hstep_c hg_upper hg_lower hw_cond).2
  have ht₀_le : w + containmentTime R₀ r ρ M (ρ * L) ≤ w + hpStopSteps R₀ ε ρ L M :=
    Nat.add_le_add_left ht_cont_le w
  filter_upwards [hcore] with ω hω hωG
  exact hω hωG _ le_rfl ht₀_le

private lemma stopping_hp_iid_setup {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ M) {w : ℕ} (hw : 0 < w) :
    0 ≤ M ∧
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) w
      (w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M)
      (hpConcentrationRadius (hpEnvelope ‖θ₀ - θStar‖ ρ L M) w
        ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) δ)) ∧
    (∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - θStar‖ ≤ (ρ * L) * ‖θ s ω - θStar‖ + ρ * M) ∧
    (∀ s, ∀ᵐ ω ∂μ,
      (∫ e', orderGap Q P (θ s ω) e' ∂μE) ≤ 2 * (ρ * L) * ‖θ s ω - θStar‖ + (1 + ρ) * M) := by
  have hM0 : 0 ≤ M := by obtain ⟨e', he'⟩ := hW_bound.exists; exact (norm_nonneg _).trans he'
  have he_meas : ∀ t, AEMeasurable (e t) μ :=
    fun t ↦ ((he_adapt t).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
  have hstep_c : ∀ s, ∀ᵐ ω ∂μ, ‖θ (s + 1) ω - θStar‖ ≤ (ρ * L) * ‖θ s ω - θStar‖ + ρ * M := by
    intro s; filter_upwards [ae_of_ae_map (he_meas s) (he_law s ▸ hW_bound)] with ω hω
    rw [hstep s ω]
    calc ‖Q (P (e s ω) (θ s ω)) - θStar‖
        ≤ (ρ * L) * ‖θ s ω - θStar‖ + ρ * ‖P (e s ω) θStar - θStar‖ :=
          norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e s ω)) (θ s ω)
      _ ≤ (ρ * L) * ‖θ s ω - θStar‖ + ρ * M := by gcongr
  have hg_upper : ∀ s, ∀ᵐ ω ∂μ,
      (∫ e', orderGap Q P (θ s ω) e' ∂μE) ≤ 2 * (ρ * L) * ‖θ s ω - θStar‖ + (1 + ρ) * M :=
    fun s ↦ Filter.Eventually.of_forall fun ω ↦
      integral_orderGap_le_of_ae_bound μE Q P hQ_fix hρ0 hL0 hM0 hQ hP hW_bound (θ s ω)
  have hdist_ae : ∀ᵐ ω ∂μ, ∀ s, ‖θ s ω - θStar‖ ≤ ‖θ₀ - θStar‖ + ρ * M / (1 - ρ * L) := by
    filter_upwards [ae_all_iff.mpr hstep_c] with ω hω s
    exact geom_path_uniform_bound (fun i ↦ θ i ω) θStar (mul_nonneg hρ0 hL0) hγ1
      (mul_nonneg hρ0 hM0) (by rw [hθ0 ω]) hω s
  have hogap_pw : ∀ x, ∀ᵐ e' ∂μE, orderGap Q P x e' ≤ 2 * (ρ * L) * ‖x - θStar‖ + (1 + ρ) * M :=
    fun x ↦ hW_bound.mono fun e' he' ↦
      (orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP e') x).trans (by gcongr)
  exact ⟨hM0, prob_hpGoodEvent_ge_of_iid μ ℱ μE Q P θ e θStar (norm_nonneg _) hρ0 hL0 hγ1 hM0 hw
    (Nat.le_add_right w _) hδ0 hδ1 hθ_adapt he_adapt he_indep he_law hogap_meas hdist_ae hogap_pw,
    hstep_c, hg_upper⟩

/-- High-probability empirical stopping-time bound for an `ℱ`-adapted trajectory driven by
`ℱ t`-independent i.i.d. events `e t` of law `μE`: `1 - δ ≤ μ.real (hpGoodEvent ...)` and on
`hpGoodEvent`, `t₀ ≤ hatTau ≤ T₀` with `empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε`. -/
theorem stopping_hp_time_bound {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hε : boundedNoiseFloor ρ L M < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w)
    (t₀ : ℕ) (ht₀_le : t₀ ≤ w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε) := by
  obtain ⟨hM0, hprob, hstep_c, hg_upper⟩ := stopping_hp_iid_setup (ε := ε) μ ℱ μE Q P hQ_fix
    hρ0 hL0 hγ1 hδ0 hδ1 hQ hP θ e θ₀ hstep hθ0 hθ_adapt he_adapt he_indep he_law
    hogap_meas hW_bound hw
  refine ⟨hprob, ?_⟩
  have hcore := stopping_hp_core_time μ Q P θ e
    (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) θStar hρ0 hL0 hγ1 hM0 hε hw
    ‖θ₀ - θStar‖ (norm_nonneg _) (fun ω ↦ by rw [hθ0 ω]) hstep_c hg_upper hw_cond
  filter_upwards [hcore] with ω hω hωG; exact hω hωG t₀ ht₀_le

/-- High-probability empirical windowed stopping theorem in the bounded-noise regime for an
`ℱ`-adapted trajectory driven by `ℱ t`-independent i.i.d. events `e t` of law `μE`:
`1 - δ ≤ μ.real (hpGoodEvent ...)` and on `hpGoodEvent`, almost surely `t₀ ≤ hatTau ≤ T₀`,
`empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε`, the windowed distance average is at most
`(ε + η) / μ_sens`, and `‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)`. -/
theorem stopping_hp {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M r μ_sens ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hγ1 : ρ * L < 1) (hμ : 0 < μ_sens) (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    let t₀ := w + containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ≤ (ε + η) / μ_sens ∧
      ‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)) := by
  obtain ⟨hM0, hprob, hstep_c, hg_upper⟩ := stopping_hp_iid_setup (ε := ε) μ ℱ μE Q P hQ_fix
    hρ0 hL0 hγ1 hδ0 hδ1 hQ hP θ e θ₀ hstep hθ0 hθ_adapt he_adapt he_indep he_law
    hogap_meas hW_bound hw
  have hr : ρ * M / (1 - ρ * L) < r := by
    have : 0 < (ε - boundedNoiseFloor ρ L M) / 4 := div_pos (sub_pos.mpr hε) (by norm_num); linarith
  exact ⟨hprob, stopping_hp_of_bounds μ Q P θ e (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) θStar
    hρ0 hL0 hγ1 hM0 hr hμ hε hw ‖θ₀ - θStar‖ (norm_nonneg _) (fun ω ↦ by rw [hθ0 ω])
    hstep_c hg_upper (fun s ↦ Filter.Eventually.of_forall fun ω hω ↦ hnondeg (θ s ω) hω) hw_cond
    (containmentTime_le_hpStopSteps (norm_nonneg _) hγ_pos hγ1 hε hcompat)⟩

/-- High-probability empirical windowed stopping starting directly from `w` when the initial state
lies in `‖θ₀ - θStar‖ ≤ r - ρ * M / (1 - ρ * L)` for an `ℱ`-adapted trajectory driven by
`ℱ t`-independent i.i.d. events `e t` of law `μE`. -/
theorem stopping_hp_of_init_mem {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M r μ_sens ε δ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hr : ρ * M / (1 - ρ * L) < r) (hμ : 0 < μ_sens)
    (hε : boundedNoiseFloor ρ L M < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X) (hinit : ‖θ₀ - θStar‖ ≤ r - ρ * M / (1 - ρ * L))
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom w (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      w ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ≤ (ε + η) / μ_sens ∧
      ‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens + ρ * M / (1 - ρ * L)) := by
  obtain ⟨hM0, hprob, hstep_c, hg_upper⟩ := stopping_hp_iid_setup (ε := ε) μ ℱ μE Q P hQ_fix
    hρ0 hL0 hγ1 hδ0 hδ1 hQ hP θ e θ₀ hstep hθ0 hθ_adapt he_adapt he_indep he_law
    hogap_meas hW_bound hw
  have hT0 : containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L) = 0 := containmentTime_of_le hinit
  have h := stopping_hp_of_bounds μ Q P θ e (fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE) θStar
    hρ0 hL0 hγ1 hM0 hr hμ hε hw ‖θ₀ - θStar‖ (norm_nonneg _) (fun ω ↦ by rw [hθ0 ω])
    hstep_c hg_upper (fun s ↦ Filter.Eventually.of_forall fun ω hω ↦ hnondeg (θ s ω) hω) hw_cond
    (by rw [hT0]; exact Nat.zero_le _)
  refine ⟨hprob, ?_⟩
  filter_upwards [h] with ω hω hωG; have h' := hω hωG; rw [hT0, add_zero] at h'; exact h'

end HighProbabilityStopping

/-! ### Section 4.7: Operational Stopping in the Bounded-Noise Regime -/

section OperationalStopping

/-- Operational excess-loss bound in the bounded-noise high-probability regime under local
quadratic smoothness of `ℓ ∘ π` for an `ℱ`-adapted trajectory driven by `ℱ t`-independent i.i.d.
events `e t` of law `μE`: `1 - δ ≤ μ.real (hpGoodEvent ...)` and on `hpGoodEvent`, almost surely
`ℓ (π (θ hatTau ω)) - ℓ (π θStar) ≤ (Msm / 2) * ((ε + η) / μ_sens + ρ * M / (1 - ρ * L)) ^ 2`. -/
theorem operational_stopping_noisy {X Z E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (π : X → Z) (ℓ : Z → ℝ)
    {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M r μ_sens ε δ Msm rsm : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hγ1 : ρ * L < 1) (hμ : 0 < μ_sens) (hε : boundedNoiseFloor ρ L M < ε)
    (hcompat : ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hMsm : 0 ≤ Msm)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r, μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (hsmooth : ∀ x ∈ Metric.closedBall θStar rsm,
      ℓ (π x) - ℓ (π θStar) ≤ (Msm / 2) * ‖x - θStar‖ ^ 2)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    (hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ M) {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L M) ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) / δ) ≤ w)
    (hrsm : (ε + hpConcentrationRadius (hpEnvelope ‖θ₀ - θStar‖ ρ L M) w
      ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M : ℕ) : ℝ) δ) / μ_sens +
      ρ * M / (1 - ρ * L) ≤ rsm) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    let t₀ := w + containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      ℓ (π (θ hatTau ω)) - ℓ (π θStar) ≤
        (Msm / 2) * ((ε + η) / μ_sens + ρ * M / (1 - ρ * L)) ^ 2) := by
  obtain ⟨hprob, hhp⟩ := stopping_hp μ ℱ μE Q P hQ_fix hρ0 hL0 hγ_pos hγ1 hμ hε hcompat hδ0 hδ1
    hQ hP hnondeg θ e θ₀ hstep hθ0 hθ_adapt he_adapt he_indep he_law hogap_meas hW_bound hw hw_cond
  refine ⟨hprob, ?_⟩
  filter_upwards [hhp] with ω hω hωG
  obtain ⟨_, _, _, _, hend⟩ := hω hωG; dsimp only
  have hmem : θ (stoppingTimeFrom (w + containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L))
      (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε) ω ∈ Metric.closedBall θStar rsm := by
    rw [mem_closedBall_iff_norm]; exact hend.trans hrsm
  exact (hsmooth _ hmem).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hend 2) (by positivity))

end OperationalStopping

end Papers.arxiv_2605_09968
