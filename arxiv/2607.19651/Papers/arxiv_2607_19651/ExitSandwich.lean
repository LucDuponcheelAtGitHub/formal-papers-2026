module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.KacBounds
public import PaperLib.Probability.MarkovProcess.CountableJumpExcursion
public import PaperLib.Probability.MarkovProcess.ExponentialExit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Markov Exit-Time Decay, Scale Calibration, and Basin Sandwich

This module factors the generic `MarkJumpProcess` exit-time machinery shared between the unbiased
(`Theorem 3`) and communication-biased (`Theorem 31`) metastability
proofs in Penafiel and Laxa (`arXiv:2607.19651v1`):
- `markJump_hittingTime_tail_tendsto_zero` and
  `markJump_hittingTime_tail_tendsto_zero_of_prefix_marks`: geometric hitting-time tail decay and
  almost-sure finiteness from uniform prefix + fixed-mark-path reachability.
- `markJump_calibrated_scale`: existence of a positive calibrated time scale `c > 0` satisfying
  `P_{l₀}(R(l₀, θ) > c) = exp (-1)`.
- `markJump_basin_sandwich_evamonm`: full transfer of `approx_exp_and_mean_ratio_of_basin_sandwich`
  (Proposition 12) to a non-explosive `MarkJumpProcess`.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section GenericMarkovExit

variable {S ι : Type*} [Fintype ι] [Nonempty ι] [Countable S] (M : MarkJumpProcess S ι)

private theorem markJump_tsum_processAt_eq (θ : Set S) (u : S) (t₀ : ℝ) :
    ∑' v : S, markJumpClockMeasure ι
        {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} =
      markJumpClockMeasure ι {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} := by
  let _ : MeasurableSpace S := ⊤
  rw [show {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω} =
      ⋃ v : S, {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} by
    ext ω; simp]
  exact (measure_iUnion (fun v₁ v₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
    hne ((Set.mem_ofPred_eq.mp h1).2.symm.trans (Set.mem_ofPred_eq.mp h2).2)) fun v ↦
      (measurableSet_lt measurable_const (M.measurable_hittingTime u θ)).inter
        ((measurableSet_singleton v).preimage (M.measurable_processAt u t₀))).symm

private theorem markJump_postTime_survival_eq (θ : Set S)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (u : S) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) :
    markJumpClockMeasure ι {ω | ENNReal.ofReal (t₀ + s) < M.hittingTime u θ ω} =
      ∑' v : S, {v | v ∉ θ}.indicator (fun v ↦
        markJumpClockMeasure ι
            {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} *
          markJumpClockMeasure ι {ω | ENNReal.ofReal s < M.hittingTime v θ ω}) v := by
  let E : S → Set (JumpClockSpace ι) := fun v ↦ {ω | ENNReal.ofReal s < M.hittingTime v θ ω}
  have hae : ({ω : JumpClockSpace ι | ENNReal.ofReal (t₀ + s) < M.hittingTime u θ ω} :
      Set (JumpClockSpace ι)) =ᵐ[markJumpClockMeasure ι]
      {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.postTimeClock u t₀ ω ∈ E (M.processAt u t₀ ω)} := by
    filter_upwards [M.ae_hittingTime_postTimeClock_of_lt u θ ht₀ (hexp u)] with ω hpost
    simp only [Set.mem_ofPred_eq, E]
    refine ⟨fun hlt ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have h1 := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hs)) hlt
      rw [hpost h1, ENNReal.ofReal_add ht₀ hs] at hlt
      exact ⟨h1, (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt⟩
    · rw [hpost h1, ENNReal.ofReal_add ht₀ hs]
      exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h2
  rw [measure_congr hae]
  exact M.markJumpClockMeasure_postTime_eval_eq u θ ht₀ (hexp u) E
    fun v ↦ measurableSet_lt measurable_const (M.measurable_hittingTime v θ)

private theorem markJump_postTime_survival_le_mul (θ : Set S)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (u : S) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) {B : ℝ≥0∞}
    (hstep : ∀ v : S, v ∉ θ →
      markJumpClockMeasure ι {ω | ENNReal.ofReal s < M.hittingTime v θ ω} ≤ B) :
    markJumpClockMeasure ι {ω | ENNReal.ofReal (t₀ + s) < M.hittingTime u θ ω} ≤
      markJumpClockMeasure ι {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} * B := by
  rw [markJump_postTime_survival_eq M θ hexp u ht₀ hs]
  refine (tsum_le_tsum fun v ↦ ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, markJump_tsum_processAt_eq M θ u t₀])
  by_cases hv : v ∈ θ
  · rw [Set.indicator_of_notMem (by simpa using hv)]; exact bot_le
  · rw [Set.indicator_of_mem (show v ∈ {v | v ∉ θ} from hv)]; gcongr; exact hstep v hv

/-- Uniform geometric hitting-time tail bound from a uniform finite-horizon hitting probability
lower bound `P_u(R(u, θ) ≤ L) ≥ q`. -/
theorem markJump_hittingTime_geom_of_unif (θ : Set S) {L q : ℝ} (hL : 0 ≤ L)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (hunif : ∀ u : S, ENNReal.ofReal q ≤
      markJumpClockMeasure ι {ω | M.hittingTime u θ ω ≤ ENNReal.ofReal L})
    (m : ℕ) (u : S) :
    markJumpClockMeasure ι {ω | ENNReal.ofReal ((m : ℝ) * L) < M.hittingTime u θ ω} ≤
      ENNReal.ofReal ((1 - q) ^ m) := by
  let P := markJumpClockMeasure ι
  have hsurv_L : ∀ v : S,
      P {ω | ENNReal.ofReal L < M.hittingTime v θ ω} ≤ ENNReal.ofReal (1 - q) := fun v ↦ by
    rw [show {ω : JumpClockSpace ι | ENNReal.ofReal L < M.hittingTime v θ ω} =
        {ω | M.hittingTime v θ ω ≤ ENNReal.ofReal L}ᶜ by ext ω; simp,
      measure_compl (measurableSet_le (M.measurable_hittingTime v θ) measurable_const)
        (measure_ne_top P _), measure_univ, ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hunif v) 1
  induction m generalizing u with
  | zero => simp [prob_le_one]
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) * L = (m : ℝ) * L + L by push_cast; ring, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hq1) m)]
    exact (markJump_postTime_survival_le_mul M θ hexp u (mul_nonneg (Nat.cast_nonneg m) hL)
      hL fun w _ ↦ hsurv_L w).trans (mul_le_mul' (ih u) le_rfl)

/-- Uniform hitting-time tail decay from a uniform finite-horizon hitting probability lower bound
`P_u(R(u, θ) ≤ L) ≥ q > 0`. -/
theorem markJump_hittingTime_tail_tendsto_zero (θ : Set S) {L q : ℝ} (hL : 0 < L)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (hunif : ∀ u : S, ENNReal.ofReal q ≤
      markJumpClockMeasure ι {ω | M.hittingTime u θ ω ≤ ENNReal.ofReal L}) (u : S) :
    Filter.Tendsto
        (fun t : ℝ ↦ (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime u θ ω})
        Filter.atTop (nhds 0) ∧
      markJumpClockMeasure ι {ω | M.hittingTime u θ ω = ⊤} = 0 := by
  let P := markJumpClockMeasure ι
  have hgeom : ∀ m : ℕ, ∀ v : S,
      P {ω | ENNReal.ofReal ((m : ℝ) * L) < M.hittingTime v θ ω} ≤
        ENNReal.ofReal ((1 - q) ^ m) :=
    fun m v ↦ markJump_hittingTime_geom_of_unif M θ hL.le hq0.le hq1 hexp hunif m v
  have htend : Filter.Tendsto (fun t : ℝ ↦ P.real {ω | ENNReal.ofReal t < M.hittingTime u θ ω})
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq1)
      (by linarith)).eventually (gt_mem_nhds hε)).exists
    refine ⟨(m : ℝ) * L, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgeom m u)
    rw [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hq1) _)] at hle
    exact ((measureReal_mono (fun ω hω ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hω)
      (measure_ne_top P _)).trans hle).trans_lt hm
  refine ⟨htend, ?_⟩
  have hreal0 : P.real {ω | M.hittingTime u θ ω = ⊤} = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun t ↦ measureReal_mono
      (fun ω (hω : M.hittingTime u θ ω = ⊤) ↦ (hω ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal t < _))
      (measure_ne_top P _)) measureReal_nonneg
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top P _)

omit [Countable S] in
private noncomputable def markPathSet (ms : List ι) (v : S) : Set (JumpClockSpace ι) :=
  {ω | ∀ j : Fin ms.length, M.markAtStep v ω j.1 = ms[j]}

omit [Countable S] in
private theorem measurableSet_markPathSet (ms : List ι) (v : S) :
    MeasurableSet (markPathSet M ms v) := by
  let _ : MeasurableSpace ι := ⊤
  rw [show markPathSet M ms v = ⋂ j : Fin ms.length, {ω | M.markAtStep v ω j.1 = ms[j]} by
    ext ω; simp [markPathSet]]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton _).preimage (M.measurable_markAtStep v j.1)

omit [Countable S] in
private theorem markPathSet_prob_and_hit (B : ℕ → Set S) {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    ∀ (ms : List ι) (r : ℕ) (v : S), v ∈ B r →
      (∀ k : ℕ, ∀ hk : k < ms.length, ∀ s ∈ B (r + k),
        M.step ms[k] s ∈ B (r + k + 1) ∧ q₁ ≤ M.rate s ms[k] / M.totalRate s) →
      (∀ ω ∈ markPathSet M ms v, M.stateAtStep v ω ms.length ∈ B (r + ms.length)) ∧
        ENNReal.ofReal (q₁ ^ ms.length) ≤ markJumpClockMeasure ι (markPathSet M ms v) := by
  intro ms; induction ms with
  | nil =>
    intro r v hv _
    exact ⟨fun _ _ ↦ by simpa using hv, by
      rw [show markPathSet M [] v = Set.univ by ext ω; simp [markPathSet], measure_univ]; simp⟩
  | cons i₀ ms ih =>
    intro r v hv hstep; have hstep0 := hstep 0 (by simp) v hv
    obtain ⟨hhit_tail, hprob_tail⟩ := ih (r + 1) (M.step i₀ v) hstep0.1 fun k hk s hs ↦ by
      rw [show r + 1 + k = r + (k + 1) by omega] at hs
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep (k + 1) (Nat.succ_lt_succ hk) s hs
    let F₁ : Set (JumpClockSpace ι) := {ω | M.stepMark v (ω 0) = i₀}
    have hF₁_pre : IsPrefixMeasurableSet 1 F₁ := isPrefixMeasurableSet_iff.mpr
      ⟨(fun p : Fin 1 → ι → ℝ ↦ p 0) ⁻¹' {w | M.stepMark v w = i₀},
        (M.measurableSet_stepMark_eq v i₀).preimage (measurable_pi_apply 0), rfl⟩
    have hEq : markPathSet M (i₀ :: ms) v =
        F₁ ∩ shiftJumpClock 1 ⁻¹' markPathSet M ms (M.step i₀ v) := by
      ext ω; simp only [markPathSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, F₁]
      refine ⟨fun h ↦ ?_, fun ⟨h0, htail⟩ j ↦ ?_⟩
      · have h0 : M.stepMark v (ω 0) = i₀ := by simpa using h ⟨0, by simp⟩
        have hst1 : M.stateAtStep v ω 1 = M.step i₀ v := by
          rw [MarkJumpProcess.stateAtStep_succ, MarkJumpProcess.stateAtStep_zero, h0]
        exact ⟨h0, fun j ↦ by rw [← hst1, M.markAtStep_shiftJumpClock]; exact h ⟨j.1 + 1, by simp⟩⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · simpa [MarkJumpProcess.markAtStep_apply] using h0
        · have hst1 : M.stateAtStep v ω 1 = M.step i₀ v := by
            rw [MarkJumpProcess.stateAtStep_succ, MarkJumpProcess.stateAtStep_zero, h0]
          have hk := htail k; rwa [← hst1, M.markAtStep_shiftJumpClock] at hk
    refine ⟨fun ω hω ↦ ?_, ?_⟩
    · rw [hEq] at hω
      have hst1 : M.stateAtStep v ω 1 = M.step i₀ v := by
        rw [MarkJumpProcess.stateAtStep_succ, MarkJumpProcess.stateAtStep_zero, hω.1]
      rw [List.length_cons, ← M.stateAtStep_shiftJumpClock v 1 ω, hst1]
      simpa [Nat.add_assoc, Nat.add_comm 1 ms.length] using hhit_tail _ hω.2
    · rw [hEq, markJumpClockMeasure_inter_preimage_shiftJumpClock hF₁_pre
        (measurableSet_markPathSet M ms (M.step i₀ v)), List.length_cons, pow_succ',
        ENNReal.ofReal_mul hq₁]
      have hF₁_prob : ENNReal.ofReal q₁ ≤ markJumpClockMeasure ι F₁ := by
        rw [show F₁ = (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark v w = i₀} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq v i₀),
          (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq,
          M.jumpClockStepMeasure_stepMark_eq v i₀]
        exact ENNReal.ofReal_le_ofReal hstep0.2
      exact mul_le_mul' hF₁_prob hprob_tail

omit [Countable S] in
/-- Uniform finite-horizon hitting probability lower bound from a `K`-prefix event entering a
graded box `B 0` followed by a fixed finite sequence of marks hitting `θ` under a uniform
total-rate lower bound. -/
theorem markJump_hittingTime_unif_of_prefix_marks (θ : Set S) {K : ℕ} (hK : 1 ≤ K)
    (B : ℕ → Set S) (F : S → Set (JumpClockSpace ι)) (ms : List ι) {q₀ q₁ Λ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hΛ : 0 < Λ)
    (hF_pre : ∀ u : S, IsPrefixMeasurableSet K (F u))
    (hF_prob : ∀ u : S, ENNReal.ofReal q₀ ≤ markJumpClockMeasure ι (F u))
    (hF_mem : ∀ u : S, ∀ ω ∈ F u, M.stateAtStep u ω K ∈ B 0)
    (hms_step : ∀ k : ℕ, ∀ hk : k < ms.length, ∀ s ∈ B k,
      M.step ms[k] s ∈ B (k + 1) ∧ q₁ ≤ M.rate s ms[k] / M.totalRate s)
    (hB_hit : B ms.length ⊆ θ) (htot : ∀ s : S, Λ ≤ M.totalRate s) :
    let q_G : ℝ := min 1 (q₀ * q₁ ^ ms.length)
    let K_tot : ℕ := K + ms.length
    let L_t : ℝ := (K_tot : ℝ) / Λ * Real.log (2 * (K_tot : ℝ) / q_G)
    0 < L_t ∧ 0 < q_G / 2 ∧ q_G / 2 ≤ 1 ∧
      ∀ v : S, ENNReal.ofReal (q_G / 2) ≤
        markJumpClockMeasure ι {ω | M.hittingTime v θ ω ≤ ENNReal.ofReal L_t} := by
  classical
  let P := markJumpClockMeasure ι; let q_G : ℝ := min 1 (q₀ * q₁ ^ ms.length)
  have hqG_pos : 0 < q_G := lt_min zero_lt_one (mul_pos hq₀ (pow_pos hq₁ _))
  have hqG_le1 : q_G ≤ 1 := min_le_left _ _
  let K_tot : ℕ := K + ms.length; have hKtot : 1 ≤ K_tot := Nat.le_trans hK (Nat.le_add_right K _)
  have hKtot_pos : (0 : ℝ) < K_tot := Nat.cast_pos.mpr hKtot
  let L_t : ℝ := (K_tot : ℝ) / Λ * Real.log (2 * (K_tot : ℝ) / q_G)
  have hLt_pos : 0 < L_t := mul_pos (div_pos hKtot_pos hΛ) <| Real.log_pos <|
    (one_lt_div hqG_pos).mpr
      (by linarith [hqG_le1, show (1 : ℝ) ≤ K_tot from by exact_mod_cast hKtot])
  refine ⟨hLt_pos, half_pos hqG_pos, by linarith, fun v ↦ ?_⟩
  let stateOfMarks : (Fin K → ι) → S := fun σ ↦ Fin.foldl K (fun s j ↦ M.step (σ j) s) v
  have hmarks_const : ∀ (σ : Fin K → ι) (ω : JumpClockSpace ι),
      (∀ j : Fin K, M.markAtStep v ω j.1 = σ j) → M.stateAtStep v ω K = stateOfMarks σ := by
    intro σ ω hσ
    suffices ∀ k (hk : k ≤ K), M.stateAtStep v ω k =
        Fin.foldl k (fun s (j : Fin k) ↦ M.step (σ ⟨j.1, j.2.trans_le hk⟩) s) v from this K le_rfl
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Fin.foldl_succ_last, M.stateAtStep_succ, ih (Nat.le_of_succ_le hk)]
      have hmk : M.stepMark (M.stateAtStep v ω k) (ω k) = σ ⟨k, hk⟩ := by
        simpa [MarkJumpProcess.markAtStep_apply] using hσ ⟨k, hk⟩
      rw [ih (Nat.le_of_succ_le hk)] at hmk; simp [hmk]
  let Fσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
    F v ∩ ⋂ j ∈ (Finset.univ : Finset (Fin K)), {ω | M.markAtStep v ω j.1 = σ j}
  have hF_union : F v = ⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Fσ σ := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, exists_true_left, Fσ]
    exact ⟨fun h ↦ ⟨fun j ↦ M.markAtStep v ω j.1, h, fun _ _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hFσ_pre : ∀ σ, IsPrefixMeasurableSet K (Fσ σ) := fun σ ↦
    (hF_pre v).inter <| isPrefixMeasurableSet_biInter _ fun j _ ↦
      (M.isPrefixMeasurableSet_step_mark_pred v j.1 (fun _ i ↦ i = σ j)).mono_le j.isLt
  have hdisj : ((Finset.univ : Finset (Fin K → ι)) : Set (Fin K → ι)).PairwiseDisjoint Fσ :=
    fun σ₁ _ σ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun j ↦
      (Set.mem_iInter₂.mp h1.2 j (Finset.mem_univ j)).symm.trans
        (Set.mem_iInter₂.mp h2.2 j (Finset.mem_univ j)))
  let Gσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
    Fσ σ ∩ shiftJumpClock K ⁻¹' markPathSet M ms (stateOfMarks σ)
  let G : Set (JumpClockSpace ι) := ⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ
  have hG_meas : ∀ σ, MeasurableSet (Gσ σ) := fun σ ↦ (hFσ_pre σ).measurableSet.inter
    ((measurableSet_markPathSet M ms _).preimage (measurable_shiftJumpClock K))
  have hms_zero : ∀ s ∈ B 0,
      (∀ ω ∈ markPathSet M ms s, M.stateAtStep s ω ms.length ∈ B ms.length) ∧
        ENNReal.ofReal (q₁ ^ ms.length) ≤ P (markPathSet M ms s) := fun s hs ↦ by
    simpa [zero_add] using markPathSet_prob_and_hit M B hq₁.le ms 0 s hs fun k hk s' hs' ↦ by
      rw [zero_add] at hs'; simpa [zero_add] using hms_step k hk s' hs'
  have hG_hit : ∀ ω ∈ G, M.stateAtStep v ω K_tot ∈ θ := fun ω hω ↦ by
    simp only [G, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
      exists_true_left, Gσ] at hω
    rcases hω with ⟨σ, ⟨hFv, hmk⟩, hshift⟩
    have hstK := hmarks_const σ ω fun j ↦ Set.mem_iInter₂.mp hmk j (Finset.mem_univ j)
    rw [show K_tot = ms.length + K by omega, ← M.stateAtStep_shiftJumpClock v K ω, hstK]
    exact hB_hit ((hms_zero _ (hstK ▸ hF_mem v ω hFv)).1 _ hshift)
  have hG_prob : ENNReal.ofReal q_G ≤ P G := calc
    ENNReal.ofReal q_G ≤ ENNReal.ofReal q₀ * ENNReal.ofReal (q₁ ^ ms.length) :=
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_mul hq₀.le)
    _ ≤ P (F v) * ENNReal.ofReal (q₁ ^ ms.length) := by gcongr; exact hF_prob v
    _ = ∑ σ : Fin K → ι, P (Fσ σ) * ENNReal.ofReal (q₁ ^ ms.length) := by
      conv_lhs => rw [hF_union, measure_biUnion_finset hdisj fun σ _ ↦ (hFσ_pre σ).measurableSet]
      exact Finset.sum_mul ..
    _ ≤ ∑ σ : Fin K → ι, P (Gσ σ) := Finset.sum_le_sum fun σ _ ↦ by
      by_cases hne : (Fσ σ).Nonempty
      · obtain ⟨ω₀, hω₀⟩ := hne
        have hB0 : stateOfMarks σ ∈ B 0 :=
          hmarks_const σ ω₀ (fun j ↦ Set.mem_iInter₂.mp hω₀.2 j (Finset.mem_univ j)) ▸
            hF_mem v ω₀ hω₀.1
        change P (Fσ σ) * ENNReal.ofReal (q₁ ^ ms.length) ≤
          P (Fσ σ ∩ shiftJumpClock K ⁻¹' markPathSet M ms (stateOfMarks σ))
        rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hFσ_pre σ)
          (measurableSet_markPathSet M ms _)]
        gcongr; exact (hms_zero _ hB0).2
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [Gσ]
    _ = P G := (measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦
        (hdisj (Finset.mem_univ σ₁) (Finset.mem_univ σ₂) hne).mono
          Set.inter_subset_left Set.inter_subset_left) fun σ _ ↦ hG_meas σ).symm
  have hexp_eq : (K_tot : ℝ) * Real.exp (-Λ * (L_t / (K_tot : ℝ))) = q_G / 2 := by
    have hpow : -Λ * (L_t / (K_tot : ℝ)) = -Real.log (2 * (K_tot : ℝ) / q_G) := by
      dsimp only [L_t]; field_simp [hΛ.ne', hKtot_pos.ne']
    rw [hpow, Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hKtot_pos.ne']
  have hGc_le : P Gᶜ ≤ ENNReal.ofReal (1 - q_G) := by
    rw [measure_compl (Finset.measurableSet_biUnion _ fun σ _ ↦ hG_meas σ) (measure_ne_top P _),
      measure_univ, ENNReal.ofReal_sub 1 hqG_pos.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hG_prob 1
  have hsurv_le : P {ω | ENNReal.ofReal L_t < M.hittingTime v θ ω} ≤
      ENNReal.ofReal (1 - q_G / 2) :=
    (M.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge v θ hKtot hG_hit hLt_pos.le
      (fun _ _ j _ ↦ htot _)).trans ((add_le_add hGc_le (by rw [hexp_eq])).trans <| by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hqG_le1) (half_pos hqG_pos).le]
        exact ENNReal.ofReal_le_ofReal (by linarith))
  calc ENNReal.ofReal (q_G / 2)
      = 1 - ENNReal.ofReal (1 - q_G / 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
        congr 1; ring
    _ ≤ 1 - P {ω | ENNReal.ofReal L_t < M.hittingTime v θ ω} := tsub_le_tsub_left hsurv_le 1
    _ = P {ω | M.hittingTime v θ ω ≤ ENNReal.ofReal L_t} := by
        rw [show {ω : JumpClockSpace ι | M.hittingTime v θ ω ≤ ENNReal.ofReal L_t} =
            {ω | ENNReal.ofReal L_t < M.hittingTime v θ ω}ᶜ by ext ω; simp,
          measure_compl (measurableSet_lt measurable_const (M.measurable_hittingTime v θ))
            (measure_ne_top P _), measure_univ]

/-- Hitting-time tail decay and a.s. finiteness from a `K`-prefix event entering a graded box
`B 0` followed by a fixed finite sequence of marks hitting `θ` under a uniform total-rate lower
bound. -/
theorem markJump_hittingTime_tail_tendsto_zero_of_prefix_marks (θ : Set S) {K : ℕ} (hK : 1 ≤ K)
    (B : ℕ → Set S) (F : S → Set (JumpClockSpace ι)) (ms : List ι) {q₀ q₁ Λ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hΛ : 0 < Λ)
    (hF_pre : ∀ u : S, IsPrefixMeasurableSet K (F u))
    (hF_prob : ∀ u : S, ENNReal.ofReal q₀ ≤ markJumpClockMeasure ι (F u))
    (hF_mem : ∀ u : S, ∀ ω ∈ F u, M.stateAtStep u ω K ∈ B 0)
    (hms_step : ∀ k : ℕ, ∀ hk : k < ms.length, ∀ s ∈ B k,
      M.step ms[k] s ∈ B (k + 1) ∧ q₁ ≤ M.rate s ms[k] / M.totalRate s)
    (hB_hit : B ms.length ⊆ θ) (htot : ∀ s : S, Λ ≤ M.totalRate s)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) (u : S) :
    Filter.Tendsto
        (fun t : ℝ ↦ (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime u θ ω})
        Filter.atTop (nhds 0) ∧
      markJumpClockMeasure ι {ω | M.hittingTime u θ ω = ⊤} = 0 := by
  obtain ⟨hLt, hq0, hq1, hunif⟩ := markJump_hittingTime_unif_of_prefix_marks M θ hK B F ms
    hq₀ hq₁ hΛ hF_pre hF_prob hF_mem hms_step hB_hit htot
  exact markJump_hittingTime_tail_tendsto_zero M θ hLt hq0 hq1 hexp hunif u

omit [Countable S] in
/-- Existence and positivity of a calibrated exit time scale `c > 0` satisfying
`P_{l₀}(R(l₀, θ) > c) = exp (-1)` when `l₀ ∉ θ`. -/
theorem markJump_calibrated_scale (θ : Set S) (l₀ : S) (hl₀ : l₀ ∉ θ)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime l₀ ω = ⊤)
    (hlim : Filter.Tendsto
      (fun t : ℝ ↦ (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime l₀ θ ω})
      Filter.atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧
      (markJumpClockMeasure ι).real {ω | ENNReal.ofReal c < M.hittingTime l₀ θ ω} =
        Real.exp (-1) := by
  refine ProbabilityTheory.exists_calibrated_scale_of_tendsto_zero ?_
    (M.continuousOn_measureReal_lt_hittingTime l₀ θ hexp) hlim
  have hae : ({ω : JumpClockSpace ι | ENNReal.ofReal 0 < M.hittingTime l₀ θ ω} :
      Set (JumpClockSpace ι)) =ᵐ[markJumpClockMeasure ι] Set.univ := by
    filter_upwards [M.ae_holdAtStep_pos l₀] with ω hpos
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    rw [ENNReal.ofReal_zero, M.hittingTime_eq_iInf_of_notMem hl₀ hpos]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hpos 0))
      (le_iInf₂ fun m hm ↦ ENNReal.ofReal_le_ofReal (by
        have h1 : M.holdAtStep l₀ ω 0 = M.jumpTime l₀ ω 1 := by
          rw [M.jumpTime_succ, M.jumpTime_zero, zero_add]
        exact h1 ▸ M.jumpTime_mono l₀ ω hm.1))
  rw [measureReal_def, (measure_congr hae).trans measure_univ, ENNReal.toReal_one]

private theorem markJump_postTime_upper_shift (θ : Set S)
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (u : S) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ v : S, v ∉ θ →
      (markJumpClockMeasure ι).real {ω | ENNReal.ofReal s < M.hittingTime v θ ω} ≤ B) :
    (markJumpClockMeasure ι).real {ω | ENNReal.ofReal (t₀ + s) < M.hittingTime u θ ω} ≤
      (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} * B := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top (markJumpClockMeasure ι) _) ENNReal.ofReal_ne_top)
    (markJump_postTime_survival_le_mul M θ hexp u ht₀ hs (B := ENNReal.ofReal B) fun v hv ↦
      (ENNReal.ofReal_toReal (measure_ne_top (markJumpClockMeasure ι) _)) ▸
        ENNReal.ofReal_le_ofReal (hstep v hv))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hreal

private theorem markJump_firstHit_L_decomp (L_o C_neg : Set S) (l₀ : S)
    (hl_eq : ∀ l ∈ L_o, ∀ t : ℝ, 0 ≤ t →
      (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime l C_neg ω} =
        (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime l₀ C_neg ω})
    (hexp : ∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (v : S) {s₂ t₂ : ℝ} (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂) :
    (markJumpClockMeasure ι).real {ω | ENNReal.ofReal (s₂ + t₂) < M.hittingTime v C_neg ω} ≤
      (markJumpClockMeasure ι).real
          {ω | ENNReal.ofReal s₂ < M.hittingTime v (L_o ∪ C_neg) ω} +
        (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω} ∧
      ((markJumpClockMeasure ι).real {ω | ENNReal.ofReal s₂ < M.hittingTime v C_neg ω} -
        (markJumpClockMeasure ι).real
          {ω | ENNReal.ofReal s₂ < M.hittingTime v (L_o ∪ C_neg) ω}) *
        (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω} ≤
        (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t₂ < M.hittingTime v C_neg ω} := by
  classical
  let P := markJumpClockMeasure ι; let θ_hit := L_o ∪ C_neg
  let F : ℕ → S → Set (JumpClockSpace ι) := fun k l ↦
    {ω | M.firstHitStep v θ_hit ω = (k : ℕ∞) ∧ M.stateAtStep v ω k = l}
  have hF_pre : ∀ k l, IsPrefixMeasurableSet k (F k l) := fun k l ↦
    (M.isPrefixMeasurableSet_firstHitStep_eq v θ_hit k).inter
      (M.isPrefixMeasurableSet_stateAtStep_pred v k (· = l))
  let Idx := {p : ℕ × S // p.2 ∈ L_o}
  have hF_disj : Pairwise fun p₁ p₂ : Idx ↦ Disjoint (F p₁.1.1 p₁.1.2) (F p₂.1.1 p₂.1.2) :=
    fun p₁ p₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have hk : p₁.1.1 = p₂.1.1 := Nat.cast_injective (h1.1.symm.trans h2.1)
      exact hne (Subtype.ext (Prod.ext hk (by rw [← h1.2, ← h2.2, hk])))
  let Good : Set (JumpClockSpace ι) :=
    {ω | ∀ m : ℕ, 0 < M.holdAtStep v ω m} ∩ {ω | M.explosionTime v ω = ⊤}
  have hGood_null : P Goodᶜ = 0 := by
    change P {ω | ¬ ((∀ m : ℕ, 0 < M.holdAtStep v ω m) ∧ M.explosionTime v ω = ⊤)} = 0
    rw [← ae_iff]; exact (M.ae_holdAtStep_pos v).and (hexp v)
  have hle_good : ∀ {A B : Set (JumpClockSpace ι)}, A ⊆ B ∪ Goodᶜ → P A ≤ P B := fun hsub ↦
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hGood_null, add_zero]))
  have hhit_L : ∀ ω ∈ Good, ENNReal.ofReal s₂ < M.hittingTime v C_neg ω →
      ¬ ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω →
      ∃ p : Idx, M.jumpTime v ω p.1.1 ≤ s₂ ∧ ω ∈ F p.1.1 p.1.2 := by
    intro ω ⟨hpos, hexp_ω⟩ hC_lt hθ_not
    have hex_m : ∃ m : ℕ, s₂ < M.jumpTime v ω (m + 1) := by
      by_contra hnone
      have hle_exp : M.explosionTime v ω ≤ ENNReal.ofReal s₂ := M.explosionTime_apply v ω ▸
        iSup_le fun m ↦ ENNReal.ofReal_le_ofReal <|
          (M.jumpTime_mono v ω (Nat.le_succ m)).trans (not_lt.mp fun hlt ↦ hnone ⟨m, hlt⟩)
      exact not_lt_of_ge (hexp_ω ▸ hle_exp) ENNReal.ofReal_lt_top
    let m₀ := Nat.find hex_m
    have hm₀_le : M.jumpTime v ω m₀ ≤ s₂ := by
      rcases Nat.eq_zero_or_pos m₀ with h0 | hpos_m
      · rw [h0, M.jumpTime_zero]; exact hs₂
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos_m.ne'
        rw [hj]; exact not_lt.mp (Nat.find_min hex_m (by omega))
    have hex_hit : ∃ k ≤ m₀, M.stateAtStep v ω k ∈ θ_hit := by
      by_contra hnone; push Not at hnone
      exact hθ_not ((M.ofReal_lt_hittingTime_iff_of_pos v θ_hit hs₂ hpos hexp_ω).mpr
        ⟨m₀, Nat.find_spec hex_m, hnone⟩)
    let k₀ := Nat.find hex_hit; have hk₀_spec := Nat.find_spec hex_hit
    have hk₀_first : M.firstHitStep v θ_hit ω = (k₀ : ℕ∞) := M.firstHitStep_apply v θ_hit ω ▸
      le_antisymm (sInf_le ⟨k₀, rfl, hk₀_spec.2⟩) (le_sInf fun n ⟨m, hm_eq, hm_hit⟩ ↦ by
        subst hm_eq; exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦
          Nat.find_min hex_hit hlt ⟨hlt.le.trans hk₀_spec.1, hm_hit⟩))
    have hk₀_jt : M.jumpTime v ω k₀ ≤ s₂ := (M.jumpTime_mono v ω hk₀_spec.1).trans hm₀_le
    have hk₀_not_C : M.stateAtStep v ω k₀ ∉ C_neg := fun hk_neg ↦ by
      have hproc := M.processAt_eq_of_jumpTime_le_lt v ω (m := k₀) le_rfl
        (by rw [M.jumpTime_succ]; linarith [hpos k₀])
      have hhit_le : M.hittingTime v C_neg ω ≤ ENNReal.ofReal (M.jumpTime v ω k₀) :=
        M.hittingTime_apply v C_neg ω ▸
          sInf_le ⟨M.jumpTime v ω k₀, ⟨M.jumpTime_nonneg v ω k₀, hproc.symm ▸ hk_neg⟩, rfl⟩
      exact not_lt_of_ge (hhit_le.trans (ENNReal.ofReal_le_ofReal hk₀_jt)) hC_lt
    exact ⟨⟨(k₀, M.stateAtStep v ω k₀), hk₀_spec.2.resolve_right hk₀_not_C⟩, hk₀_jt,
      hk₀_first, rfl⟩
  have hF_hit_eq : ∀ (p : Idx) {ω}, ω ∈ F p.1.1 p.1.2 → (∀ m, 0 < M.holdAtStep v ω m) →
      M.hittingTime v C_neg ω = ENNReal.ofReal (M.jumpTime v ω p.1.1) +
        M.hittingTime p.1.2 C_neg (shiftJumpClock p.1.1 ω) := fun p ω hω hpos ↦ by
    have havoid : ∀ j < p.1.1, M.stateAtStep v ω j ∉ C_neg := fun j hj hj_neg ↦ by
      have hsInf_le : M.firstHitStep v θ_hit ω ≤ (j : ℕ∞) :=
        M.firstHitStep_apply v θ_hit ω ▸ sInf_le ⟨j, rfl, Or.inr hj_neg⟩
      rw [hω.1] at hsInf_le; exact absurd (Nat.cast_le.mp hsInf_le) (not_le_of_gt hj)
    have h := M.hittingTime_eq_jumpTime_add_of_avoid havoid hpos; rwa [hω.2] at h
  let E_tail : S → Set (JumpClockSpace ι) := fun l ↦
    {ω' | ENNReal.ofReal t₂ < M.hittingTime l C_neg ω'}
  let G : Idx → Set (JumpClockSpace ι) := fun p ↦
    F p.1.1 p.1.2 ∩ shiftJumpClock p.1.1 ⁻¹' E_tail p.1.2
  have hE_meas : ∀ l : S, MeasurableSet (E_tail l) := fun l ↦
    measurableSet_lt measurable_const (M.measurable_hittingTime l C_neg)
  have hG_disj : Pairwise fun p₁ p₂ : Idx ↦ Disjoint (G p₁) (G p₂) := fun p₁ p₂ hne ↦
    (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hG_meas : ∀ p : Idx, MeasurableSet (G p) := fun p ↦ (hF_pre p.1.1 p.1.2).measurableSet.inter
    ((hE_meas p.1.2).preimage (measurable_shiftJumpClock _))
  have hsum_G_eq : ∑' p : Idx, P (G p) = (∑' p : Idx, P (F p.1.1 p.1.2)) *
      ENNReal.ofReal (P.real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω}) := by
    have hterm : ∀ p : Idx, P (G p) = P (F p.1.1 p.1.2) *
        ENNReal.ofReal (P.real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω}) := fun p ↦ by
      rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hF_pre p.1.1 p.1.2) (hE_meas p.1.2)]
      congr 1; change P {ω | ENNReal.ofReal t₂ < M.hittingTime p.1.2 C_neg ω} = _
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; congr 1; exact hl_eq p.1.2 p.2 t₂ ht₂
    simp_rw [hterm]; exact ENNReal.tsum_mul_right
  have hsum_F_le : ∑' p : Idx, P (F p.1.1 p.1.2) ≤ 1 := by
    rw [← measure_iUnion hF_disj fun p ↦ (hF_pre p.1.1 p.1.2).measurableSet]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  refine ⟨?_, ?_⟩
  · have hle1 : P {ω | ENNReal.ofReal (s₂ + t₂) < M.hittingTime v C_neg ω} ≤
        P {ω | ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω} +
          ENNReal.ofReal (P.real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω}) := by
      refine (hle_good (B := {ω | ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω} ∪
          ⋃ p : Idx, G p) fun ω hlt ↦ ?_).trans ((measure_union_le _ _).trans ?_)
      · by_cases hgood : ω ∈ Good
        · by_cases hθ : ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω
          · exact Or.inl (Or.inl hθ)
          · obtain ⟨p, hp_jt, hp_F⟩ := hhit_L ω hgood (lt_of_le_of_lt
              (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ht₂)) hlt) hθ
            refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, hp_F, ?_⟩))
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_tail]
            have hlt' : ENNReal.ofReal (s₂ + t₂) < M.hittingTime v C_neg ω := hlt
            rw [hF_hit_eq p hp_F hgood.1, ENNReal.ofReal_add hs₂ ht₂] at hlt'
            exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp
              (lt_of_lt_of_le hlt' (add_le_add (ENNReal.ofReal_le_ofReal hp_jt) le_rfl))
        · exact Or.inr hgood
      · rw [measure_iUnion hG_disj hG_meas, hsum_G_eq]
        exact add_le_add le_rfl ((mul_le_mul' hsum_F_le le_rfl).trans_eq (one_mul _))
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, ENNReal.ofReal_ne_top⟩) hle1
    rwa [ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal measureReal_nonneg] at hreal
  · have hreal_split : P.real {ω | ENNReal.ofReal s₂ < M.hittingTime v C_neg ω} -
        P.real {ω | ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω} ≤
        P.real (⋃ p : Idx, F p.1.1 p.1.2) := by
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
        ((hle_good (A := {ω | ENNReal.ofReal s₂ < M.hittingTime v C_neg ω})
            (B := {ω | ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω} ∪
              ⋃ p : Idx, F p.1.1 p.1.2) fun ω hlt ↦ by
          by_cases hgood : ω ∈ Good
          · by_cases hθ : ENNReal.ofReal s₂ < M.hittingTime v θ_hit ω
            · exact Or.inl (Or.inl hθ)
            · obtain ⟨p, _, hp_F⟩ := hhit_L ω hgood hlt hθ
              exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, hp_F⟩))
          · exact Or.inr hgood).trans (measure_union_le _ _))
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hr
      exact sub_le_iff_le_add'.mpr hr
    have hle_G : P (⋃ p : Idx, F p.1.1 p.1.2) *
          ENNReal.ofReal (P.real {ω | ENNReal.ofReal t₂ < M.hittingTime l₀ C_neg ω}) ≤
        P {ω | ENNReal.ofReal t₂ < M.hittingTime v C_neg ω} := by
      rw [measure_iUnion hF_disj fun p ↦ (hF_pre p.1.1 p.1.2).measurableSet, ← hsum_G_eq,
        ← measure_iUnion hG_disj hG_meas]
      exact hle_good fun ω hω ↦ by
        by_cases hgood : ω ∈ Good
        · rcases Set.mem_iUnion.mp hω with ⟨p, hFω, hshift⟩
          refine Or.inl ?_; rw [Set.mem_ofPred_eq, hF_hit_eq p hFω hgood.1]
          exact lt_of_lt_of_le hshift le_add_self
        · exact Or.inr hgood
    have hreal_G := ENNReal.toReal_mono (measure_ne_top P _) hle_G
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg] at hreal_G
    exact (mul_le_mul_of_nonneg_right hreal_split measureReal_nonneg).trans hreal_G

end GenericMarkovExit

/-- Generic Markov-jump-process specialization of `approx_exp_and_mean_ratio_of_basin_sandwich`,
producing threshold `β₀` and constant `K'` depending only on `(C, δ, K, θ_rate)` prior to
instantiating the `β`-dependent Markov process. -/
theorem markJump_basin_sandwich_evamonm {S ι : Type*} [Fintype ι] [Nonempty ι] [Countable S]
    {C δ K θ_rate : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hK : 0 < K) (hθ : 0 < θ_rate) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∃ K' : ℝ, 0 < K' ∧
      ∀ {β : ℝ}, β₀ ≤ β →
      ∀ (M : MarkJumpProcess S ι) (L_o C_o C_neg : Set S) (l₀ : S),
        (∀ l ∈ L_o, ∀ t : ℝ, 0 ≤ t →
          (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime l C_neg ω} =
            (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime l₀ C_neg ω}) →
        (∀ u : S, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) →
        (∀ u : S, markJumpClockMeasure ι {ω | M.hittingTime u C_neg ω = ⊤} = 0) →
        ∀ {ε₁ ε₂ s₁ s₂ c : ℝ},
          0 < s₁ → 0 < s₂ → 0 ≤ c → 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ ≤ 1 / 2 →
          (markJumpClockMeasure ι).real {ω | M.hittingTime l₀ C_neg ω ≤ ENNReal.ofReal s₁} ≤ ε₁ →
          (∀ u : S, (markJumpClockMeasure ι).real
            {ω | ENNReal.ofReal s₂ < M.hittingTime u (L_o ∪ C_neg) ω} ≤ ε₂) →
          (markJumpClockMeasure ι).real {ω | ENNReal.ofReal c < M.hittingTime l₀ C_neg ω} =
            Real.exp (-1) →
          max (s₂ / c) ε₂ ≤ C * Real.exp (-δ * β) →
          (∀ u ∈ C_o, (markJumpClockMeasure ι).real
            {ω | M.hittingTime u C_neg ω ≤ ENNReal.ofReal s₂} ≤ K * Real.exp (-θ_rate * β)) →
          ∀ u ∈ C_o,
            Integrable (fun ω ↦ (M.hittingTime u C_neg ω).toReal) (markJumpClockMeasure ι) ∧
            0 < (∫ ω, (M.hittingTime u C_neg ω).toReal ∂markJumpClockMeasure ι) ∧
            (∀ t ≥ 0, |(markJumpClockMeasure ι).real
              {ω | t < (M.hittingTime u C_neg ω).toReal /
                (∫ ω', (M.hittingTime u C_neg ω').toReal ∂markJumpClockMeasure ι)} -
              Real.exp (-t)| ≤
                K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β)) ∧
            (⨆ t : {t : ℝ // 0 ≤ t}, |(markJumpClockMeasure ι).real
              {ω | t.1 < (M.hittingTime u C_neg ω).toReal /
                (∫ ω', (M.hittingTime u C_neg ω').toReal ∂markJumpClockMeasure ι)} -
              Real.exp (-t.1)| ≤
                K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β)) ∧
            (∀ v ∈ C_o,
              |(∫ ω, (M.hittingTime u C_neg ω).toReal ∂markJumpClockMeasure ι) /
                (∫ ω, (M.hittingTime v C_neg ω).toReal ∂markJumpClockMeasure ι) - 1| ≤
                  K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β)) := by
  obtain ⟨β₀, hβ₀, K', hK', happrox⟩ :=
    ProbabilityTheory.approx_exp_and_mean_ratio_of_basin_sandwich hC hδ hK hθ
  refine ⟨β₀, hβ₀, K', hK', fun {β} hβ M L_o C_o C_neg l₀ hl_eq hexp htop
      {ε₁ ε₂ s₁ s₂ c} hs₁ hs₂ hc0 hε₁ hε₂ hε_sum hassump1 hassump2 hcal hdecay hassump4 ↦ ?_⟩
  let P := markJumpClockMeasure ι
  let G_all : S → ℝ → ℝ := fun u t ↦ P.real {ω | ENNReal.ofReal t < M.hittingTime u C_neg ω}
  let g : ℝ → ℝ := G_all l₀
  have hg_bounds : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1 := fun _ _ ↦
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    ProbabilityTheory.antitoneOn_meas_real_ofReal_lt P (M.hittingTime l₀ C_neg)
  have hcompl_le : ∀ (v : S) (s : ℝ),
      1 - P.real {ω | M.hittingTime v C_neg ω ≤ ENNReal.ofReal s} = G_all v s := fun v s ↦ by
    rw [show G_all v s = (P {ω | ENNReal.ofReal s < M.hittingTime v C_neg ω}).toReal from rfl,
      show {ω : JumpClockSpace ι | ENNReal.ofReal s < M.hittingTime v C_neg ω} =
        {ω | M.hittingTime v C_neg ω ≤ ENNReal.ofReal s}ᶜ by ext ω; simp,
      measure_compl (measurableSet_le (M.measurable_hittingTime v C_neg) measurable_const)
        (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
  have hc_pos : 0 < c := hs₁.trans_le (ProbabilityTheory.le_calibrated_scale_of_short_survival
    hg_anti hc0 hcal (by linarith only [hε₂, hε_sum]) (by
      change P.real {ω | M.hittingTime l₀ C_neg ω ≤ ENNReal.ofReal s₁} ≤ ε₁ at hassump1
      dsimp [g]; linarith only [hcompl_le l₀ s₁, hassump1, hε₂, hε_sum]))
  have hstep_s₂ : ∀ v : S, ∀ t₂ ≥ 0, G_all v (s₂ + t₂) ≤ ε₂ + g t₂ := fun v t₂ ht₂ ↦ by
    linarith only [(markJump_firstHit_L_decomp M L_o C_neg l₀ hl_eq hexp v hs₂.le ht₂).1,
      hassump2 v]
  have hG_upper_gen : ∀ (u : S) {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ →
      G_all u (t₁ + t₂ + s₂) ≤ G_all u t₁ * (g t₂ + ε₂) := fun u t₁ t₂ ht₁ ht₂ ↦ by
    rw [show t₁ + t₂ + s₂ = t₁ + (s₂ + t₂) by ring]
    exact markJump_postTime_upper_shift M C_neg hexp u ht₁ (add_nonneg hs₂.le ht₂)
      (add_nonneg (hg_bounds t₂ ht₂).1 hε₂) fun v _ ↦ by linarith only [hstep_s₂ v t₂ ht₂]
  have hg_lower : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, (g (t₁ + s₂) - ε₂ * g t₁) * g t₂ ≤ g (t₁ + t₂) := by
    intro t₁ ht₁ t₂ ht₂
    have hlow_pt : ∀ v : S,
        P {ω | ENNReal.ofReal s₂ < M.hittingTime v C_neg ω} * ENNReal.ofReal (g t₂) ≤
          P {ω | ENNReal.ofReal t₂ < M.hittingTime v C_neg ω} +
            ENNReal.ofReal ε₂ * ENNReal.ofReal (g t₂) := fun v ↦ by
      have h2 := (markJump_firstHit_L_decomp M L_o C_neg l₀ hl_eq hexp v hs₂.le ht₂).2
      have henn := ENNReal.ofReal_le_ofReal (show G_all v s₂ * g t₂ ≤ G_all v t₂ + ε₂ * g t₂ by
        linarith only [h2, mul_le_mul_of_nonneg_right (hassump2 v) (hg_bounds t₂ ht₂).1])
      dsimp only [G_all, Measure.real] at henn
      rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hε₂ (hg_bounds t₂ ht₂).1),
        ENNReal.ofReal_mul hε₂, ENNReal.ofReal_toReal (measure_ne_top P _),
        ENNReal.ofReal_toReal (measure_ne_top P _)] at henn
    have htsum_enn :
        P {ω | ENNReal.ofReal (t₁ + s₂) < M.hittingTime l₀ C_neg ω} * ENNReal.ofReal (g t₂) ≤
          P {ω | ENNReal.ofReal (t₁ + t₂) < M.hittingTime l₀ C_neg ω} +
            P {ω | ENNReal.ofReal t₁ < M.hittingTime l₀ C_neg ω} *
              (ENNReal.ofReal ε₂ * ENNReal.ofReal (g t₂)) := by
      rw [markJump_postTime_survival_eq M C_neg hexp l₀ ht₁ hs₂.le,
        markJump_postTime_survival_eq M C_neg hexp l₀ ht₁ ht₂, ← ENNReal.tsum_mul_right,
        ← markJump_tsum_processAt_eq M C_neg l₀ t₁, ← ENNReal.tsum_mul_right, ← tsum_add]
      refine tsum_le_tsum fun v ↦ ?_
      by_cases hv : v ∈ C_neg
      · have hv' : v ∉ {w | w ∉ C_neg} := fun h ↦ h hv
        simp [Set.indicator_of_notMem hv']
      · have hv' : v ∈ {w | w ∉ C_neg} := hv
        simp only [Set.indicator_of_mem hv', mul_assoc]
        exact (mul_le_mul' le_rfl (hlow_pt v)).trans_eq (mul_add ..)
    have htsum_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
      ENNReal.mul_ne_top (measure_ne_top P _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)⟩) htsum_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top P _) (ENNReal.mul_ne_top
        (measure_ne_top P _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg,
      ENNReal.toReal_ofReal hε₂] at htsum_real
    change g (t₁ + s₂) * g t₂ ≤ g (t₁ + t₂) + g t₁ * (ε₂ * g t₂) at htsum_real
    linarith only [htsum_real]
  let G_basin : {u : S // u ∈ C_o} → ℝ → ℝ := fun u t ↦ G_all u.1 t
  obtain ⟨_, hGu_all, _, hGu_exp, hGu_ratio⟩ := happrox hβ (B := {u : S // u ∈ C_o})
    hc_pos hs₂.le hε₂ hg_bounds hg_anti hcal (fun _ ht₁ _ ht₂ ↦ hG_upper_gen l₀ ht₁ ht₂)
    hg_lower hdecay (fun _ _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun u ↦ ProbabilityTheory.antitoneOn_meas_real_ofReal_lt P (M.hittingTime u.1 C_neg))
    (fun u _ ht ↦ hstep_s₂ u.1 _ ht)
    (fun u _ ht ↦ (hG_upper_gen u.1 ht hc0).trans_eq (by rw [show g c = Real.exp (-1) from hcal]))
    fun u _ ht ↦ by
      have h2 := (markJump_firstHit_L_decomp M L_o C_neg l₀ hl_eq hexp u.1 hs₂.le ht).2
      have hsurv_u : 1 - K * Real.exp (-θ_rate * β) ≤ G_all u.1 s₂ := by
        linarith only [hcompl_le u.1 s₂, hassump4 u.1 u.2]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hsurv_u, hassump2 u.1])
        (hg_bounds _ ht).1).trans h2
  have hE_eq : ∀ (u : S) (hu : u ∈ C_o),
      Integrable (fun ω ↦ (M.hittingTime u C_neg ω).toReal) P ∧
      ∫ ω, (M.hittingTime u C_neg ω).toReal ∂P =
        ProbabilityTheory.meanSurvival (G_basin ⟨u, hu⟩) := fun u hu ↦
    have hInt := ProbabilityTheory.integrable_toReal_of_integrableOn_tail
      (M.measurable_hittingTime u C_neg).aemeasurable (htop u) (hGu_all ⟨u, hu⟩).1
    ⟨hInt, ProbabilityTheory.integral_toReal_eq_meanSurvival_tail (htop u) hInt⟩
  intro u hu; obtain ⟨hInt_u, hEu_eq⟩ := hE_eq u hu
  have hEu_pos : 0 < ∫ ω, (M.hittingTime u C_neg ω).toReal ∂P :=
    hEu_eq ▸ (hGu_all ⟨u, hu⟩).2
  have hpt : ∀ t ≥ 0, |P.real {ω | t < (M.hittingTime u C_neg ω).toReal /
        (∫ ω', (M.hittingTime u C_neg ω').toReal ∂P)} - Real.exp (-t)| ≤
      K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β) := fun t ht ↦ by
    have hae_ev : ({ω : JumpClockSpace ι | t < (M.hittingTime u C_neg ω).toReal /
          (∫ ω', (M.hittingTime u C_neg ω').toReal ∂P)} : Set (JumpClockSpace ι)) =ᵐ[P]
        {ω | ENNReal.ofReal (ProbabilityTheory.meanSurvival (G_basin ⟨u, hu⟩) * t) <
          M.hittingTime u C_neg ω} := by
      have hne_top : ∀ᵐ ω ∂P, M.hittingTime u C_neg ω ≠ ⊤ := by
        rw [ae_iff]; simp only [not_not]; exact htop u
      refine Filter.Eventually.mono hne_top fun ω hω ↦ ?_
      change (t < (M.hittingTime u C_neg ω).toReal /
          ∫ ω', (M.hittingTime u C_neg ω').toReal ∂P) ↔
        ENNReal.ofReal (ProbabilityTheory.meanSurvival (G_basin ⟨u, hu⟩) * t) <
          M.hittingTime u C_neg ω
      rw [lt_div_iff₀ hEu_pos, mul_comm, ← hEu_eq]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hEu_pos.le ht) hω).symm
    rw [measureReal_def, measure_congr hae_ev, ← measureReal_def]; exact hGu_exp ⟨u, hu⟩ t ht
  refine ⟨hInt_u, hEu_pos, hpt, ciSup_le fun ⟨t, ht⟩ ↦ hpt t ht, fun v hv ↦ ?_⟩
  obtain ⟨_, hEv_eq⟩ := hE_eq v hv; rw [hEu_eq, hEv_eq]; exact hGu_ratio ⟨u, hu⟩ ⟨v, hv⟩

end Papers.arxiv_2607_19651
