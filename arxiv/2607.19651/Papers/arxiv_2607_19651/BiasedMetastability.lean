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

public import Papers.arxiv_2607_19651.BiasedGreedyDynamics
public import Papers.arxiv_2607_19651.ExitSandwich

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metastability With Communication Bias (`theo3lemm1_2`, `theo3lemm2_2`, `theo3coro2_2`,
`Theorem 3_2`)

This module formalizes the communication-biased (`0 < α < 1 / (M - 1)`) metastability results in
Appendix C of Penafiel and Laxa (`arXiv:2607.19651`) using only standard
Lean axioms:
- `biased_ae_explosionTime_eq_top` and `biased_hittingTime_tail_tendsto_zero`: almost-sure
  non-explosivity and finite hitting time of `\mathcal{C}_\alpha^{-o}`.
- `theo3lemm1_2` (Lemma 28): uniform `2 * \beta` ladder hitting-time tail bound
  for `\mathcal{L}_\alpha`.
- `biasedExtendedConsensusSet` and `theo3lemm2_2` (Lemma 29): excursion-based
  exponential survival lower bound on `\mathcal{L}_\alpha^o` and short-time exit-probability upper
  bound on `\mathcal{C}_\alpha^o`.
- `cAlphaBeta` and `theo3coro2_2` (Corollary 30): calibrated exit-time scale
  `c_{\alpha,\beta}` and its exponential lower bound.
- `theorem_3_2` (Theorem 31): metastability and uniform exponential exit-time
  convergence on `\mathcal{C}_\alpha^o` as `\beta \to +\infty`.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private theorem m_sub_one_pos_bm {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem gamma_le_one_bm {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α) :
    gammaParam M α ≤ 1 := by
  have hMsub := m_sub_one_pos_bm hM
  have h1 : 1 / ((M : ℝ) - 1) ≤ 1 := div_le_one_of_le₀
    (by linarith [show (2 : ℝ) ≤ M from by exact_mod_cast hM]) hMsub.le
  exact (gammaParam_le_of_nonneg hα0).trans h1

private theorem biased_stateAtStep_succ_bm {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ((biasedProcess N M hM α β).stateAtStep u ω (k + 1)).val =
      biasOp α ((biasedProcess N M hM α β).markAtStep u ω k).1
        ((biasedProcess N M hM α β).markAtStep u ω k).2
        ((biasedProcess N M hM α β).stateAtStep u ω k).val := by
  rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
    biasedProcess_step, val_biasedStep]

private theorem biased_entry_le_of_nonpos_bm {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hγ : 0 ≤ gammaParam M α) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω k).val b p ≤ 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω (k + t)).val b p ≤ (t : ℝ) := by
  intro t; induction t with
  | zero => intro p; simpa using hz p
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, biased_stateAtStep_succ_bm]
    by_cases hba : b = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; positivity
    · by_cases hpo : p = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hpo h]
        have := ih p; push_cast; linarith
      · rw [biasOp_eq_gamma α _ _ _ b p hba hpo]
        have := ih p; push_cast; linarith

private theorem biased_abs_entry_le_of_zero_gen {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hγ0 : 0 ≤ gammaParam M α) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω k).val b p = 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      |((biasedProcess N M hM α β).stateAtStep u ω (k + t)).val b p| ≤
        (t : ℝ) * max 1 (gammaParam M α) := by
  intro t; induction t with
  | zero => intro p; simp [hz p]
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, biased_stateAtStep_succ_bm]
    have h1 : (1 : ℝ) ≤ max 1 (gammaParam M α) := le_max_left _ _
    have h2 : gammaParam M α ≤ max 1 (gammaParam M α) := le_max_right _ _
    by_cases hba : b = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h, abs_zero]
      have : (0 : ℝ) ≤ max 1 (gammaParam M α) := by linarith
      positivity
    · by_cases hpo : p = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hpo h]
        have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [biasOp_eq_gamma α _ _ _ b p hba hpo]
        have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Non-explosivity and finite hitting time of `\mathcal{C}_\alpha^{-o}` -/

/-- Almost-sure non-explosivity of the communication-biased social-pressure jump process. -/
theorem biased_ae_explosionTime_eq_top {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (biasedProcess N M hM α β).explosionTime u ω = ⊤ := by
  let P := biasedProcess N M hM α β
  have hγ : 0 ≤ gammaParam M α := (gammaParam_pos_of_lt hα).le
  have hmax1 : 0 ≤ max 1 (gammaParam M α) := le_trans zero_le_one (le_max_left _ _)
  refine P.ae_explosionTime_eq_top_of_block_rate_le (K := N) (Nat.pos_of_ne_zero (NeZero.ne N))
    (Λ := Real.exp (|β| * ((N : ℝ) * max 1 (gammaParam M α)))) (Real.exp_pos _) u fun ω _ k ↦ ?_
  let v := P.stateAtStep u ω (k * N)
  let ω' := shiftJumpClock (k * N) ω
  obtain ⟨a₀, ha₀⟩ :=
    (minRowNorm_eq_zero_iff v.val).mp (biasedStateSpace_minRowNorm_eq_zero v.mem)
  let A : ℕ → Fin N := fun j ↦ (P.markAtStep v ω' j).1
  let f : Fin (N + 1) → Fin N := fun j ↦ if j.1 = 0 then a₀ else A (j.1 - 1)
  obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hlt_or : x < y ∨ y < x := lt_or_gt_of_ne hxy
  have hblock : ∀ {x y : Fin (N + 1)}, x < y → f x = f y →
      ∃ n < N, P.rate (P.stateAtStep v ω' n) (P.markAtStep v ω' n) ≤
        Real.exp (|β| * ((N : ℝ) * max 1 (gammaParam M α))) := fun {x y} hlt heqf ↦ by
    let n : ℕ := y.1 - 1
    have hnN : n < N := by omega
    have hfy : f y = A n :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have : x.1 < y.1 := hlt; omega)
    have hk₀ : ∃ k₀ ≤ n, ∀ q : Fin M, (P.stateAtStep v ω' k₀).val (A n) q = 0 := by
      by_cases hx0 : x.1 = 0
      · refine ⟨0, Nat.zero_le _, ?_⟩
        have ha : A n = a₀ := by
          rw [← hfy, ← heqf]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
        simpa [ha] using ha₀
      · let m : ℕ := x.1 - 1
        have hxm : x.1 = m + 1 := by have : x.1 < y.1 := hlt; omega
        refine ⟨x.1, by have : x.1 < y.1 := hlt; omega, fun q ↦ ?_⟩
        have ha : A n = A m := by
          rw [← hfy, ← heqf]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
        rw [ha, hxm, biased_stateAtStep_succ_bm, biasOp_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    obtain ⟨k₀, hk₀n, hz⟩ := hk₀
    have hle := biased_abs_entry_le_of_zero_gen hM hγ β v ω' k₀ (A n) hz (n - k₀)
      (P.markAtStep v ω' n).2
    rw [Nat.add_sub_cancel' hk₀n] at hle
    have hleN : |(P.stateAtStep v ω' n).val (A n) (P.markAtStep v ω' n).2| ≤
        (N : ℝ) * max 1 (gammaParam M α) := hle.trans <|
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - k₀ ≤ N)) hmax1
    refine ⟨n, hnN, ?_⟩
    simp only [P, biasedProcess_rate]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hleN (abs_nonneg β)
  obtain ⟨n, hnN, hrate⟩ := hlt_or.elim (fun h ↦ hblock h hfeq) (fun h ↦ hblock h hfeq.symm)
  refine ⟨k * N + n, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
    rw [show (k + 1) * N = k * N + N by ring]; omega⟩, ?_⟩
  have hst := (P.stateAtStep_shiftJumpClock u (k * N) ω n).symm
  have hmk := (P.markAtStep_shiftJumpClock u (k * N) ω n).symm
  rw [Nat.add_comm] at hst hmk
  rwa [hst, hmk]

/-- Uniform tail decay to `0` and almost-sure finiteness of hitting times of
`\mathcal{C}_\alpha^{-o}` for the communication-biased process at `0 < α < 1 / (M - 1)` and
`0 ≤ β`. -/
theorem biased_hittingTime_tail_tendsto_zero {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β)
    (o : Fin M) (u : BiasedState N M α) :
    Filter.Tendsto (fun t : ℝ ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M α o)) ω})
      Filter.atTop (nhds 0) ∧
    markJumpClockMeasure (Fin N × Fin M)
        {ω | (biasedProcess N M hM α β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M α o)) ω = ⊤} = 0 := by
  let P := biasedProcess N M hM α β
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0.le
  obtain ⟨p, hp⟩ := exists_ne_fin hM o
  let ms : List (Fin N × Fin M) := List.ofFn (fun k : Fin N ↦ (k, p))
  have hms_len : ms.length = N := List.length_ofFn
  let B : ℕ → Set (BiasedState N M α) := fun r ↦
    {v | (∀ a q, |v.val a q| ≤ ((M * N : ℕ) : ℝ) + (r : ℝ)) ∧
      ∀ a : Fin N, a.1 < r → v.val a p = (r : ℝ) - 1 - (a.1 : ℝ) ∧
        ∀ q : Fin M, q ≠ p → v.val a q = -gammaParam M α * ((r : ℝ) - 1 - (a.1 : ℝ))}
  let F : BiasedState N M α → Set (JumpClockSpace (Fin N × Fin M)) := fun v ↦
    ⋂ j ∈ Finset.range N, nearGreedyEvent hM α β v j
  let q₁ : ℝ := Real.exp (-2 * β * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hF_pre : ∀ v, IsPrefixMeasurableSet N (F v) := fun v ↦
    isPrefixMeasurableSet_biInter _ fun j hj ↦ by
      rw [nearGreedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred v j
        (fun s i ↦ IsNearGreedyPair α s.val i)).mono_le (Finset.mem_range.mp hj)
  have hF_mem : ∀ v ω, ω ∈ F v → P.stateAtStep v ω N ∈ B 0 := fun v ω hω ↦ by
    refine ⟨fun a q ↦ ?_, fun a ha ↦ by omega⟩
    have h2 := prop2_2 hM hα0.le hα β v
      (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj)) a q
    have hN_le : (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ M))
    rw [Nat.cast_zero, add_zero]; exact abs_le.mpr ⟨h2.1.le, h2.2.le.trans hN_le⟩
  have hms_step : ∀ k hk, ∀ s ∈ B k,
      P.step ms[k] s ∈ B (k + 1) ∧ q₁ ≤ P.rate s ms[k] / P.totalRate s := by
    intro k hk s ⟨hbd, hrow⟩; have hkN : k < N := hk.trans_eq hms_len
    rw [show ms[k] = (⟨k, hkN⟩, p) by simp [ms]]
    refine ⟨⟨fun a q ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
    · simp only [P, biasedProcess_step, val_biasedStep]
      have hb := abs_le.mp (hbd a q); rw [Nat.cast_mul] at hb
      by_cases hka : a = ⟨k, hkN⟩
      · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hka h, abs_zero]; positivity
      · by_cases hqp : q = p
        · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hka,
            ite_eq_left_iff.mpr fun h ↦ absurd hqp h]
          push_cast; exact abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
        · rw [biasOp_eq_gamma α _ _ _ a q hka hqp]
          push_cast; exact abs_le.mpr ⟨by linarith only [hb.1, hγ1], by linarith only [hb.2, hγ0]⟩
    · simp only [P, biasedProcess_step, val_biasedStep]
      by_cases hka : a = ⟨k, hkN⟩
      · subst hka; refine ⟨by simp only [biasOp_apply, ite_true]; push_cast; ring, fun q _ ↦ by
          simp [biasOp_apply]⟩
      · obtain ⟨hp_eq, hq_eq⟩ := hrow a (by have : a.1 ≠ k := fun h ↦ hka (Fin.ext h); omega)
        refine ⟨?_, fun q hqp ↦ ?_⟩
        · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hka, ite_true]
          rw [hp_eq]; push_cast; ring
        · rw [biasOp_eq_gamma α _ _ _ a q hka hqp, hq_eq q hqp]; push_cast; ring
    · have hMN_k : ((M * N : ℕ) : ℝ) + (k : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) := by
        rw [Nat.cast_mul]; linarith [show (k : ℝ) ≤ N from by exact_mod_cast hkN.le]
      have htot_le : P.totalRate s ≤
          (M : ℝ) * (N : ℝ) * Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) *
            P.rate s (⟨k, hkN⟩, p) := by
        rw [biasedProcess_totalRate]
        refine (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun b _ ↦
          show Real.exp (β * s.val b q) ≤
              Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) * P.rate s (⟨k, hkN⟩, p) by
            simp only [P, biasedProcess_rate, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 := (abs_le.mp ((hbd b q).trans hMN_k)).2
            have h2 := (abs_le.mp ((hbd ⟨k, hkN⟩ p).trans hMN_k)).1
            nlinarith [show s.val b q - s.val ⟨k, hkN⟩ p ≤
              2 * (((M : ℝ) + 1) * (N : ℝ)) by linarith]).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [le_div_iff₀ (P.totalRate_pos s)]
      calc q₁ * P.totalRate s
          ≤ q₁ * ((M : ℝ) * (N : ℝ) * Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) *
              P.rate s (⟨k, hkN⟩, p)) := mul_le_mul_of_nonneg_left htot_le (by positivity)
        _ = P.rate s (⟨k, hkN⟩, p) := by
            dsimp only [q₁]; rw [show -2 * β * (((M : ℝ) + 1) * (N : ℝ)) =
                -(2 * β * (((M : ℝ) + 1) * (N : ℝ))) by ring, Real.exp_neg]
            field_simp [hMN_pos.ne', (Real.exp_pos _).ne']
  have hB_hit : B ms.length ⊆ biasedSet (otherBiasedConsensusSet N M α o) := fun s ⟨_, hrow⟩ ↦ by
    rw [mem_biasedSet_iff, mem_otherBiasedConsensusSet_iff]
    refine ⟨p, hp, biasedLadderSet_subset_biasedConsensusSet hN hγ0.le p
      (mem_biasedLadderSet_iff.mpr ⟨s.mem, ⟨Fin.revPerm, fun a ↦ ?_⟩, fun a q hqp ↦ ?_⟩)⟩
    · have ha := (hrow a (a.isLt.trans_eq hms_len.symm)).1; rw [hms_len] at ha
      rw [ha, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega : a.1 + 1 ≤ N),
        Nat.cast_add, Nat.cast_one]; ring
    · obtain ⟨hp_eq, hq_eq⟩ := hrow a (a.isLt.trans_eq hms_len.symm)
      rw [hms_len] at hp_eq hq_eq; rw [hq_eq q hqp, hp_eq]
  have htot : ∀ s : BiasedState N M α, (M : ℝ) ≤ P.totalRate s := fun s ↦
    le_trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      (rem_jumpratelowerboundalpha hN hM hα0.le hα hβ s).2
  exact markJump_hittingTime_tail_tendsto_zero_of_prefix_marks P
    (biasedSet (otherBiasedConsensusSet N M α o)) (by omega) B F ms
    (pow_pos (zetaAlphaBeta_pos N M α β) N) (div_pos (Real.exp_pos _) hMN_pos) hM_pos hF_pre
    (fun v ↦ prop4_2 hM hα hβ v N) hF_mem hms_step hB_hit htot
    (biased_ae_explosionTime_eq_top hM hα β) u

/-! ### Lemma 28 -/

/-- Lemma 28: uniform `2 * β` hitting-time tail bound for the total biased
ladder set `\mathcal{L}_\alpha` for `0 < α < 1 / (M - 1)`. -/
theorem theo3lemm1_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 0 ≤ β → ∀ u : BiasedState N M α,
      (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal (2 * β) <
            (biasedProcess N M hM α β).hittingTime u
              (biasedSet (totalBiasedLadderSet N M α)) ω} ≤
        C * Real.exp (-(β / 2) * gammaParam M α) := by
  let K₀ : ℕ := biasedHorizon M N α
  have hK₀ : 1 ≤ K₀ := one_le_biasedHorizon M N α
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  let γ : ℝ := gammaParam M α
  have hγ : 0 < γ := gammaParam_pos_of_lt hα
  let r_rate : ℝ := ((M : ℝ) - 1) * α
  have hr : 0 < r_rate := mul_pos (m_sub_one_pos_bm hM) hα0
  let β_cut : ℝ := Real.log (max 1 ((K₀ : ℝ) * γ / 4)) / r_rate
  let C : ℝ := max (Real.exp ((β_cut / 2) * γ)) ((K₀ : ℝ) * (M : ℝ) * (N : ℝ) + (K₀ : ℝ))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), fun {β} hβ u ↦ ?_⟩
  by_cases hcut : β ≤ β_cut
  · have h1 : (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (2 * β) < (biasedProcess N M hM α β).hittingTime u
          (biasedSet (totalBiasedLadderSet N M α)) ω} ≤ 1 := measureReal_le_one
    have hexp_le : (1 : ℝ) ≤ Real.exp ((β_cut / 2) * γ) * Real.exp (-(β / 2) * γ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : (β_cut / 2) * γ + -(β / 2) * γ = ((β_cut - β) / 2) * γ := by ring
      rw [this]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hcut) two_pos.le) hγ.le
    exact h1.trans (hexp_le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · push Not at hcut
    let P := biasedProcess N M hM α β
    let θ := biasedSet (α := α) (totalBiasedLadderSet N M α)
    let F := ⋂ j ∈ Finset.range K₀, nearGreedyEvent hM α β u j
    have hhit : ∀ ω ∈ F, P.stateAtStep u ω K₀ ∈ θ := fun ω hω ↦
      mem_biasedSet_iff.mpr (prop3_2 (by omega) hM hα0 hα β u fun j hj ↦
        Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
    have hrate : ∀ ω ∈ F, ∀ j < K₀,
        Real.exp (β * r_rate) ≤ P.totalRate (P.stateAtStep u ω j) := fun ω _ j _ ↦
      le_trans (le_add_of_nonneg_left (Nat.cast_nonneg M))
        (rem_jumpratelowerboundalpha (by omega) hM hα0.le hα hβ _).2
    have hgt := P.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge u θ hK₀ hhit
      (by positivity : 0 ≤ 2 * β) hrate
    have hF_meas : MeasurableSet F := Finset.measurableSet_biInter _ fun j _ ↦ by
      rw [nearGreedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred u j
        (fun s i ↦ IsNearGreedyPair α s.val i)).measurableSet
    have hFc : markJumpClockMeasure (Fin N × Fin M) Fᶜ ≤
        ENNReal.ofReal ((K₀ : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * γ)) := by
      rw [measure_compl hF_meas (measure_ne_top _ _), measure_univ]
      have hsub := tsub_le_tsub_left
        ((ENNReal.ofReal_le_ofReal (bernoulli_zetaAlphaBeta N M α β K₀)).trans
          (prop4_2 hM hα hβ u K₀)) 1
      by_cases h1 : 1 ≤ (K₀ : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * γ)
      · refine hsub.trans ?_
        rw [ENNReal.ofReal_of_nonpos (by linarith), tsub_zero]
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
      · refine hsub.trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hexp_ge : (K₀ : ℝ) * γ / 4 ≤ Real.exp (β * r_rate) := by
      have hlog_lt : Real.log (max 1 ((K₀ : ℝ) * γ / 4)) < β * r_rate := (div_lt_iff₀ hr).mp hcut
      have hmax_pos : 0 < max 1 ((K₀ : ℝ) * γ / 4) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact (le_max_right 1 _).trans <|
        (Real.exp_log hmax_pos).symm.trans_le (Real.exp_le_exp.mpr hlog_lt.le)
    have hrate_exp : Real.exp (-Real.exp (β * r_rate) * (2 * β / (K₀ : ℝ))) ≤
        Real.exp (-(β / 2) * γ) := Real.exp_le_exp.mpr <| by
      have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_nonneg (by positivity : 0 ≤ 2 * β)
        hK₀_pos.le)
      have hid : (K₀ : ℝ) * γ / 4 * (2 * β / (K₀ : ℝ)) = (β / 2) * γ := by
        field_simp [hK₀_pos.ne']; ring
      linarith
    have hle_enn : markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal (2 * β) < P.hittingTime u θ ω} ≤
        ENNReal.ofReal (C * Real.exp (-(β / 2) * γ)) := by
      refine hgt.trans ((add_le_add hFc (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hrate_exp hK₀_pos.le))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum : (K₀ : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * γ) +
          (K₀ : ℝ) * Real.exp (-(β / 2) * γ) =
          ((K₀ : ℝ) * (M : ℝ) * (N : ℝ) + (K₀ : ℝ)) * Real.exp (-(β / 2) * γ) := by ring
      rw [hsum]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-! ### Biased extended consensus set and Lemma 29 -/

/-- Communication-biased extended consensus set `\hat{\mathcal{C}}_\alpha^o` used in the
excursion analysis for Lemma 29. -/
def biasedExtendedConsensusSet (N M : ℕ) (α : ℝ) (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ biasedStateSpace N M α ∧ (∃ b : Fin N, 1 ≤ u b o) ∧
    (∀ b : Fin N, 0 ≤ u b o) ∧ (∃ b : Fin N, u b o = 0) ∧
    (∀ b : Fin N, ∀ p : Fin M, p ≠ o → u b p ≤ 1 - gammaParam M α)}

theorem biasedExtendedConsensusSet_def (N M : ℕ) (α : ℝ) (o : Fin M) :
    biasedExtendedConsensusSet N M α o =
      {u | u ∈ biasedStateSpace N M α ∧ (∃ b : Fin N, 1 ≤ u b o) ∧
        (∀ b : Fin N, 0 ≤ u b o) ∧ (∃ b : Fin N, u b o = 0) ∧
        (∀ b : Fin N, ∀ p : Fin M, p ≠ o → u b p ≤ 1 - gammaParam M α)} := by
  unfold biasedExtendedConsensusSet; rfl

@[simp, grind =]
theorem mem_biasedExtendedConsensusSet_iff {N M : ℕ} {α : ℝ} {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ biasedExtendedConsensusSet N M α o ↔
      u ∈ biasedStateSpace N M α ∧ (∃ b : Fin N, 1 ≤ u b o) ∧
        (∀ b : Fin N, 0 ≤ u b o) ∧ (∃ b : Fin N, u b o = 0) ∧
        (∀ b : Fin N, ∀ p : Fin M, p ≠ o → u b p ≤ 1 - gammaParam M α) := by
  unfold biasedExtendedConsensusSet; rfl

private theorem biasedHatLadderSet_subset_biasedExtendedConsensusSet {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 1 / ((M : ℝ) - 1)) (o : Fin M) :
    biasedHatLadderSet N M α o ⊆ biasedExtendedConsensusSet N M α o := by
  intro u hu; rcases mem_biasedHatLadderSet_iff.mp hu with ⟨huS, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0
  obtain ⟨a₁, ha₁⟩ := exists_ne_fin hN a₀
  have ha₁_pos : 1 ≤ u a₁ o := by
    obtain ⟨k, hk1⟩ := hk a₁
    have hk_ne : k ≠ 0 := fun hk0 ↦ ha₁ (hinj (by dsimp; rw [hk1, hk0, Nat.cast_zero, ha₀]))
    rw [hk1]; exact_mod_cast Nat.pos_of_ne_zero hk_ne
  refine mem_biasedExtendedConsensusSet_iff.mpr ⟨huS, ⟨a₁, ha₁_pos⟩,
    fun b ↦ by obtain ⟨k, hkb⟩ := hk b; rw [hkb]; positivity, ⟨a₀, ha₀⟩, fun b p hpo ↦ ?_⟩
  obtain ⟨k, hkb⟩ := hk b; rw [hother b p hpo, hkb]
  have hnp : -gammaParam M α * (k : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0.le) (Nat.cast_nonneg k)
  linarith

private theorem biasedExtendedConsensusSet_disjoint_otherBiasedConsensusSet (N M : ℕ) (α : ℝ)
    (o : Fin M) :
    Disjoint (biasedExtendedConsensusSet N M α o) (otherBiasedConsensusSet N M α o) := by
  rw [Set.disjoint_left]; intro u huext huother
  rcases mem_biasedExtendedConsensusSet_iff.mp huext with ⟨_, ⟨b, _⟩, _, _, _⟩
  rcases mem_otherBiasedConsensusSet_iff.mp huother with ⟨p, hpo, hup⟩
  linarith [(mem_biasedConsensusSet_iff.mp hup).2.2.2 b o hpo.symm]

private theorem biasedHatLadder_stay_step {N M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hu : u ∈ biasedHatLadderSet N M α o)
    (a : Fin N) : biasOp α a o u ∈ biasedHatLadderSet N M α o := by
  rcases mem_biasedHatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  refine mem_biasedHatLadderSet_iff.mpr ⟨biasOp_mem_biasedStateSpace hM α a o huS, fun b ↦ ?_,
    fun b₁ b₂ heq ↦ ?_, ⟨a, by simp [biasOp_apply]⟩, fun b p hpo ↦ ?_⟩
  · by_cases hba : b = a
    · exact ⟨0, by simp [biasOp_apply, hba]⟩
    · obtain ⟨k, hkb⟩ := hk b; exact ⟨k + 1, by simp [biasOp_apply, hba, hkb]⟩
  · simp only [biasOp_apply] at heq; by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · exact h1.trans h2.symm
    · simp only [h1, ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h h2] at heq
      obtain ⟨k, hk2⟩ := hk b₂; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · simp only [h2, ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h h1] at heq
      obtain ⟨k, hk1⟩ := hk b₁; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_true] at heq
      exact hinj (by dsimp only; linarith)
  · by_cases hba : b = a
    · simp [biasOp_apply, hba]
    · rw [biasOp_eq_gamma α a o u b p hba hpo, hother b p hpo]
      simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_true]; ring

private theorem biasedExtendedConsensus_step_of_hatLadder {N M : ℕ}
    (hN : 3 ≤ N) (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1))
    {u : Matrix (Fin N) (Fin M) ℝ} {o p : Fin M} (hu : u ∈ biasedHatLadderSet N M α o)
    {a₀ : Fin N} (ha₀ : u a₀ o = 0) (hp : p ≠ o) :
    biasOp α a₀ p u ∈ biasedExtendedConsensusSet N M α o := by
  rcases mem_biasedHatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0
  have hex2 : ∃ b₁ : Fin N, 2 ≤ u b₁ o := by
    by_contra hnone; push Not at hnone
    let f : Fin N → Fin 2 := fun b ↦ ⟨Nat.floor (u b o), by
      obtain ⟨k, hkb⟩ := hk b
      have hk2 : k < 2 := by have := hnone b; rw [hkb] at this; exact_mod_cast this
      rw [hkb, Nat.floor_natCast]; exact hk2⟩
    have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ by
      obtain ⟨k₁, hk₁⟩ := hk b₁; obtain ⟨k₂, hk₂⟩ := hk b₂
      have hv := congrArg Fin.val h; dsimp [f] at hv
      rw [hk₁, hk₂, Nat.floor_natCast, Nat.floor_natCast] at hv
      exact hinj (by dsimp only; rw [hk₁, hk₂, hv])
    have hcard := Fintype.card_le_of_injective f hf_inj; simp at hcard; omega
  obtain ⟨b₁, hb₁⟩ := hex2
  have hb₁_ne : b₁ ≠ a₀ := fun h ↦ by rw [h, ha₀] at hb₁; linarith
  have hge1 : ∀ b ≠ a₀, 1 ≤ u b o := fun b hba ↦ by
    obtain ⟨k, hkb⟩ := hk b
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦
      hba (hinj (by dsimp only; rw [hkb, hk0, Nat.cast_zero, ha₀]))
    rw [hkb]; exact_mod_cast hk1
  refine mem_biasedExtendedConsensusSet_iff.mpr ⟨biasOp_mem_biasedStateSpace hM α a₀ p huS,
    ⟨b₁, ?_⟩, fun b ↦ ?_, ⟨a₀, by simp [biasOp_apply]⟩, fun b q hqo ↦ ?_⟩
  · rw [biasOp_eq_gamma α a₀ p u b₁ o hb₁_ne hp.symm]; linarith
  · by_cases hba : b = a₀
    · simp [biasOp_apply, hba]
    · have := hge1 b hba; rw [biasOp_eq_gamma α a₀ p u b o hba hp.symm]; linarith
  · by_cases hba : b = a₀
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; linarith
    · have := hge1 b hba
      have hneg_q : u b q ≤ -gammaParam M α := by rw [hother b q hqo]; nlinarith
      by_cases hqp : q = p
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hqp h]; linarith
      · rw [biasOp_eq_gamma α a₀ p u b q hba hqp]; linarith

private theorem biasedExtendedConsensus_nearGreedy_step {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1))
    {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ biasedExtendedConsensusSet N M α o)
    {a : Fin N} {p : Fin M} (hg : IsNearGreedyPair α v (a, p)) :
    p = o ∧ biasOp α a p v ∈ biasedExtendedConsensusSet N M α o := by
  rcases mem_biasedExtendedConsensusSet_iff.mp hv with ⟨hvS, ⟨b₁, hb₁⟩, hnonneg, _, hle⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0
  have hmax1 : 1 ≤ maxEntry v := hb₁.trans (le_maxEntry v b₁ o)
  have hng := isNearGreedyPair_iff.mp hg
  have hpo : p = o := by by_contra hne; linarith [hle a p hne]
  refine ⟨hpo, ?_⟩; subst hpo; obtain ⟨b', hb'⟩ := exists_ne_fin hN a
  refine mem_biasedExtendedConsensusSet_iff.mpr ⟨biasOp_mem_biasedStateSpace hM α a p hvS,
    ⟨b', (by simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb', ite_true]
             linarith [hnonneg b'])⟩,
    fun b ↦ by simp only [biasOp_apply]; split_ifs <;> linarith [hnonneg b],
    ⟨a, by simp [biasOp_apply]⟩, fun b q hqp ↦ ?_⟩
  by_cases hba : b = a
  · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; linarith
  · rw [biasOp_eq_gamma α a p v b q hba hqp]; linarith [hle b q hqp]

private theorem biasedConsensus_nearGreedy_step_bm {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1))
    {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ biasedConsensusSet N M α o)
    {a : Fin N} {p : Fin M} (hg : IsNearGreedyPair α v (a, p)) :
    p = o ∧ biasOp α a p v ∈ biasedConsensusSet N M α o := by
  rcases mem_biasedConsensusSet_iff.mp hv with ⟨hvS, _, hpos, hneg⟩
  rcases mem_biasedStateSpace_iff.mp hvS with ⟨c, hinj, ⟨a₀, ha₀⟩, hrow⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0.le
  obtain ⟨a₁, ha₁⟩ := exists_ne_fin hN a₀
  have hc₁ : 1 ≤ ∑ q : Fin M, c a₁ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦
    ha₁ (hinj (hz.trans ha₀.symm)))
  have hv₁ : 1 ≤ v a₁ o := by
    rw [hrow a₁ o]
    exact biasedRow_ge_one_of_nonpos_ne hM hα0.le hα hc₁
      (fun q hq ↦ (hrow a₁ q) ▸ hneg a₁ q hq) (Or.inl hα0)
  have hmax1 : 1 ≤ maxEntry v := hv₁.trans (le_maxEntry v a₁ o)
  have hng := isNearGreedyPair_iff.mp hg
  have hpo : p = o := by by_contra hne; linarith [hneg a p hne]
  refine ⟨hpo, ?_⟩; subst hpo
  have hv'S := biasOp_mem_biasedStateSpace hM α a p hvS
  refine mem_biasedConsensusSet_iff.mpr ⟨hv'S,
    fun h0 ↦ biasedStateSpace_zero_notin hN hM hα0.ne' (h0 ▸ hv'S),
    fun b ↦ by simp only [biasOp_apply]; split_ifs <;> linarith [hpos b], fun b q hqp ↦ ?_⟩
  by_cases hba : b = a
  · subst hba; simp [biasOp_apply]
  · rw [biasOp_eq_gamma α a p v b q hba hqp]; linarith [hneg b q hqp]

private theorem biased_basin_to_ladder_nearGreedy {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ)
    (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (o : Fin M)
    (U : Set (Matrix (Fin N) (Fin M) ℝ))
    (hU_S : ∀ v ∈ U, v ∈ biasedStateSpace N M α) (hU_nn : ∀ v ∈ U, ∀ b : Fin N, 0 ≤ v b o)
    (hU_step : ∀ v ∈ U, ∀ a : Fin N, ∀ p : Fin M,
      IsNearGreedyPair α v (a, p) → p = o ∧ biasOp α a p v ∈ U)
    (hu : u.val ∈ U) (hω : ∀ j < N, ω ∈ nearGreedyEvent hM α β u j) :
    (∀ j < N, ((biasedProcess N M hM α β).stateAtStep u ω j).val ∈ U) ∧
      ((biasedProcess N M hM α β).stateAtStep u ω N).val ∈ biasedLadderSet N M α o := by
  let P := biasedProcess N M hM α β
  let S : ℕ → Matrix (Fin N) (Fin M) ℝ := fun k ↦ (P.stateAtStep u ω k).val
  let A : ℕ → Fin N := fun k ↦ (P.markAtStep u ω k).1
  let O : ℕ → Fin M := fun k ↦ (P.markAtStep u ω k).2
  have hS_succ (k) : S (k + 1) = biasOp α (A k) (O k) (S k) :=
    biased_stateAtStep_succ_bm hM α β u ω k
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := gamma_le_one_bm hM hα0
  have hstep : ∀ t ≤ N, S t ∈ U ∧ (∀ j < t, O j = o) ∧ (∀ i j, i < j → j < t → A i ≠ A j) := by
    intro t; induction t with
    | zero => exact fun _ ↦ ⟨by dsimp [S]; rw [P.stateAtStep_zero]; exact hu,
        fun _ hj ↦ by omega, fun _ _ _ hj ↦ by omega⟩
    | succ t ih =>
      intro ht; obtain ⟨hU, hop, hinj⟩ := ih (by omega)
      have hng := mem_nearGreedyEvent_iff.mp (hω t (by omega))
      obtain ⟨ht_o, hU'⟩ := hU_step (S t) hU (A t) (O t) hng
      refine ⟨by rw [hS_succ]; exact hU', fun j hj ↦ ?_, fun i j hij hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        exacts [hop j hlt, heq_j ▸ ht_o]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        · exact hinj i j hij hlt
        · rw [heq_j] at hij ⊢; intro heq
          have hcard : ((Finset.range t).image A).card < Fintype.card (Fin N) := by
            rw [Fintype.card_fin]
            exact (Finset.card_image_le.trans (Finset.card_range t).le).trans_lt (by omega)
          obtain ⟨b, hb⟩ : ∃ b : Fin N, b ∉ (Finset.range t).image A := by
            by_contra hall; push Not at hall
            rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hcard
            exact lt_irrefl _ hcard
          have hb_ne : ∀ m < t, A m ≠ b := fun m hm heqm ↦
            hb (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, heqm⟩)
          have hval_b : ∀ d ≤ t, S d b o = S 0 b o + (d : ℝ) := fun d ↦ by
            induction d with
            | zero => intro _; simp
            | succ d ihd =>
              intro hd; rw [hS_succ, biasOp_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h (hb_ne d (by omega)).symm,
                ite_eq_left_iff.mpr fun h ↦ absurd (hop d (by omega)).symm h, ihd (by omega)]
              push_cast; ring
          have hb_ge : (t : ℝ) ≤ S t b o := by
            rw [hval_b t le_rfl]
            linarith [hU_nn (S 0) (by dsimp [S]; rw [P.stateAtStep_zero]; exact hu) b]
          have hreset : ∀ p : Fin M, S (i + 1) (A t) p ≤ 0 := fun p ↦ by
            rw [hS_succ, biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]
          have hle_a :=
            biased_entry_le_of_nonpos_bm hM hγ0.le β u ω (i + 1) (A t) hreset (t - (i + 1)) (O t)
          rw [show i + 1 + (t - (i + 1)) = t by omega] at hle_a
          have ha_le : S t (A t) (O t) ≤ (t : ℝ) - 1 := by
            have h1 : t - (i + 1) ≤ t - 1 := by omega
            have h2 : ((t - (i + 1) : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h1
            rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h2; exact hle_a.trans h2
          have hng' := isNearGreedyPair_iff.mp hng
          linarith [le_maxEntry (S t) b o]
  obtain ⟨hU_N, hop_N, hinj_N⟩ := hstep N le_rfl
  refine ⟨fun j hj ↦ (hstep j hj.le).1, ?_⟩
  let A_fin : Fin N → Fin N := fun j ↦ A j.1
  have hinj_fin : Function.Injective A_fin := fun x y hxy ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    exacts [hinj_N x.1 y.1 hlt y.2 hxy, hinj_N y.1 x.1 hlt x.2 hxy.symm]
  let e : Fin N ≃ Fin N := Equiv.ofBijective A_fin
    ((Fintype.bijective_iff_injective_and_card A_fin).mpr ⟨hinj_fin, rfl⟩)
  have hcol : ∀ b : Fin N, ∀ d : ℕ, (e.symm b).1 + 1 + d ≤ N →
      S ((e.symm b).1 + 1 + d) b o = (d : ℝ) ∧ ∀ p : Fin M, p ≠ o →
        S ((e.symm b).1 + 1 + d) b p = -gammaParam M α * (d : ℝ) := fun b d ↦ by
    induction d with
    | zero =>
      intro _; have hb_eq : A (e.symm b).1 = b := e.apply_symm_apply b
      have hz : ∀ q : Fin M, S ((e.symm b).1 + 1) b q = 0 := fun q ↦ by
        rw [hS_succ, biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hb_eq.symm h]
      exact ⟨by simpa using hz o, fun p _ ↦ by simpa using hz p⟩
    | succ d ih =>
      intro hd; obtain ⟨ih_o, ih_p⟩ := ih (by omega)
      have hne_b : A ((e.symm b).1 + 1 + d) ≠ b := fun heqm ↦ by
        have hval := congrArg Fin.val
          (hinj_fin (show A_fin ⟨(e.symm b).1 + 1 + d, by omega⟩ = A_fin (e.symm b) from
            heqm.trans (e.apply_symm_apply b).symm))
        dsimp at hval; omega
      have hop_d : O ((e.symm b).1 + 1 + d) = o := hop_N ((e.symm b).1 + 1 + d) (by omega)
      refine ⟨?_, fun p hpo ↦ ?_⟩
      · rw [show (e.symm b).1 + 1 + (d + 1) = ((e.symm b).1 + 1 + d) + 1 by omega,
          hS_succ, biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd hop_d.symm h, ih_o]; push_cast; ring
      · have hp' : p ≠ O ((e.symm b).1 + 1 + d) := fun hc ↦ hpo (hc.trans hop_d)
        rw [show (e.symm b).1 + 1 + (d + 1) = ((e.symm b).1 + 1 + d) + 1 by omega,
          hS_succ, biasOp_eq_gamma α _ _ _ b p hne_b.symm hp', ih_p p hpo]
        push_cast; ring
  refine mem_biasedLadderSet_iff.mpr ⟨hU_S (S N) hU_N,
    ⟨e.symm.trans Fin.revPerm, fun b ↦ ?_⟩, fun b p hpo ↦ ?_⟩
  · have hb := (hcol b (N - 1 - (e.symm b).1) (by omega)).1
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb
    change S N b o = _; rw [hb]; simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have hltN : (e.symm b).1 < N := (e.symm b).2; congr 1; omega
  · obtain ⟨hb_o, hb_p⟩ := hcol b (N - 1 - (e.symm b).1) (by omega)
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb_o hb_p
    change S N b p = -gammaParam M α * S N b o; rw [hb_p p hpo, hb_o]

/-- Lemma 29: exponential lower bound on survival out of `\mathcal{L}_\alpha^o`
and short-time exit probability upper bound from `\mathcal{C}_\alpha^o` for `0 < α < 1 / (M - 1)`.
-/
theorem theo3lemm2_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β t : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (o : Fin M) :
    (∀ l : BiasedState N M α, l.val ∈ biasedLadderSet N M α o →
      Real.exp (-2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-(β / 2) * gammaParam M α)) ≤
        (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime l
            (biasedSet (otherBiasedConsensusSet N M α o)) ω}) ∧
    (∀ u : BiasedState N M α, u.val ∈ biasedConsensusSet N M α o →
      (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | (biasedProcess N M hM α β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M α o)) ω ≤ ENNReal.ofReal t} ≤
        ((N : ℝ) ^ 2 * (M : ℝ) + 2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3) *
          Real.exp (-(β / 2) * gammaParam M α)) := by
  let P := biasedProcess N M hM α β
  let L := biasedSet (α := α) (biasedHatLadderSet N M α o)
  let A := biasedSet (α := α) (biasedExtendedConsensusSet N M α o)
  let θ := biasedSet (α := α) (otherBiasedConsensusSet N M α o)
  have hN2 : 2 ≤ N := by omega
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  let isStay : BiasedState N M α → Fin N × Fin M → Prop := fun _ i ↦ i.2 = o
  let isBad : BiasedState N M α → Fin N × Fin M → Prop := fun s i ↦ s.val i.1 i.2 < 0
  let Λ_bad : ℝ := (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α)
  let Λ_exc : ℝ := (M : ℝ)
  let ε : ℝ := min 1 ((M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-(β / 2) * gammaParam M α))
  let R_exc : BiasedState N M α → Set (JumpClockSpace (Fin N × Fin M)) := fun s' ↦
    ⋂ j ∈ Finset.range N, nearGreedyEvent hM α β s' j
  have hbas_ext : ∀ {s₁ : BiasedState N M α} (_ : s₁ ∈ L) {i : Fin N × Fin M}
      (_ : ¬ isStay s₁ i) (_ : ¬ isBad s₁ i) {ω}, ω ∈ R_exc (P.step i s₁) →
      (∀ j < N, (P.stateAtStep (P.step i s₁) ω j).val ∈ biasedExtendedConsensusSet N M α o) ∧
        (P.stateAtStep (P.step i s₁) ω N).val ∈ biasedLadderSet N M α o := by
    intro s₁ hs₁ i hi1 hi2 ω hω
    rcases mem_biasedHatLadderSet_iff.mp (mem_biasedSet_iff.mp hs₁) with ⟨_, hk, _, _, hother⟩
    have ha0 : s₁.val i.1 o = 0 := by
      by_contra hne; obtain ⟨k, hk_i⟩ := hk i.1
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne (by rw [hk_i, hk0]; simp)
      apply hi2; dsimp only [isBad]; rw [hother i.1 i.2 hi1, hk_i]
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    exact biased_basin_to_ladder_nearGreedy hM hα0.le hα β (P.step i s₁) _ o
      (biasedExtendedConsensusSet N M α o) (fun _ h ↦ (mem_biasedExtendedConsensusSet_iff.mp h).1)
      (fun _ h ↦ (mem_biasedExtendedConsensusSet_iff.mp h).2.2.1)
      (fun _ hv a q hg ↦ biasedExtendedConsensus_nearGreedy_step hN2 hM hα0.le hα hv hg)
      (by rw [biasedProcess_step, val_biasedStep]
          exact biasedExtendedConsensus_step_of_hatLadder
            hN hM hα0.le hα (mem_biasedSet_iff.mp hs₁) ha0 hi1)
      (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
  have hpart1_hat : ∀ s ∈ L,
      ENNReal.ofReal (Real.exp (-(Λ_bad + ε * Λ_exc) * t)) ≤
        markJumpClockMeasure (Fin N × Fin M) {ω | ENNReal.ofReal t < P.hittingTime s θ ω} := by
    intro s hs
    refine P.markJumpClockMeasure_hittingTime_gt_of_excursion_avoid L A θ
      (fun _ hs' ↦ mem_biasedSet_iff.mpr
        (biasedHatLadderSet_subset_biasedExtendedConsensusSet hN2 hM hα0.le hα o
          (mem_biasedSet_iff.mp hs')))
      (Set.disjoint_left.mpr fun _ hsA hsθ ↦
        (biasedExtendedConsensusSet_disjoint_otherBiasedConsensusSet N M α o).notMem_of_mem_left
          (mem_biasedSet_iff.mp hsA) (mem_biasedSet_iff.mp hsθ))
      isStay isBad
      (fun s₁ hs₁ i hi ↦ by
        simp only [isStay] at hi
        rw [mem_biasedSet_iff, biasedProcess_step, val_biasedStep, hi]
        exact biasedHatLadder_stay_step hM (mem_biasedSet_iff.mp hs₁) i.1)
      (by positivity) (by positivity)
      (fun s₁ hs₁ ↦ by
        rcases mem_biasedHatLadderSet_iff.mp (mem_biasedSet_iff.mp hs₁) with ⟨_, hk, _, _, hother⟩
        refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-(β / 2) * gammaParam M α))
          fun ⟨a, q⟩ _ ↦ ?_).trans_eq
          (by simp only [Λ_bad, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring)
        split_ifs with hb
        · dsimp only [isBad] at hb
          have hqo : q ≠ o := fun hq ↦ by
            subst hq; obtain ⟨k, hka⟩ := hk a
            exact not_lt_of_ge (by rw [hka]; positivity : (0 : ℝ) ≤ s₁.val a q) hb
          obtain ⟨k, hka⟩ := hk a
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
            have h0 : s₁.val a q = 0 := by rw [hother a q hqo, hka, hk0]; simp
            exact lt_irrefl (0 : ℝ) (h0 ▸ hb)
          have hle : s₁.val a q ≤ -gammaParam M α := by
            rw [hother a q hqo, hka]
            have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
          simp only [P, biasedProcess_rate]
          exact Real.exp_le_exp.mpr (by nlinarith only [hβ, hle, hγ0])
        · exact Real.exp_nonneg _)
      (fun s₁ hs₁ ↦ by
        rcases mem_biasedHatLadderSet_iff.mp (mem_biasedSet_iff.mp hs₁) with
          ⟨_, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
        rw [Fintype.sum_prod_type]
        have hzero : ∀ a ≠ a₀, ∑ q : Fin M,
            (if ¬ isStay s₁ (a, q) ∧ ¬ isBad s₁ (a, q) then P.rate s₁ (a, q) else 0) = 0 :=
          fun a ha ↦ Finset.sum_eq_zero fun q _ ↦ by
            rw [ite_eq_right_iff]; rintro ⟨hst, hbd⟩; exfalso; apply hbd
            obtain ⟨k, hka⟩ := hk a
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦
              ha (hinj (by dsimp only; rw [hka, hk0, Nat.cast_zero, ha₀]))
            dsimp only [isBad]; rw [hother a q hst, hka]
            have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ a₀),
          Finset.sum_eq_zero fun a ha ↦ hzero a (Finset.ne_of_mem_erase ha), add_zero]
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun q _ ↦ ?_).trans_eq
          (by simp only [Λ_exc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one])
        split_ifs with hcond
        · have hval0 : s₁.val a₀ q = 0 := by rw [hother a₀ q hcond.1, ha₀]; simp
          simp [P, biasedProcess_rate, hval0]
        · exact zero_le_one)
      (le_min zero_le_one (by positivity)) (min_le_left _ _) R_exc
      (fun _ _ _ _ _ ↦ isPrefixMeasurableSet_biInter _ fun j hj ↦ by
        rw [nearGreedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred _ j
          (fun s' idx ↦ IsNearGreedyPair α s'.val idx)).mono_le (Finset.mem_range.mp hj))
      (fun s₁ _ i _ _ ↦ by
        refine (ENNReal.ofReal_le_ofReal ?_).trans (prop4_2 hM hα hβ (P.step i s₁) N)
        by_cases h1 : 1 ≤ (M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-(β / 2) * gammaParam M α)
        · rw [min_eq_left h1, sub_self]; exact pow_nonneg (zetaAlphaBeta_pos N M α β).le N
        · rw [min_eq_right (le_of_not_ge h1)]
          exact (le_of_eq (by ring)).trans (bernoulli_zetaAlphaBeta N M α β N))
      (fun s₁ hs₁ i hi1 hi2 ω hω j hj ↦
        mem_biasedSet_iff.mpr ((hbas_ext hs₁ hi1 hi2 hω).1 j hj))
      (fun s₁ hs₁ i hi1 hi2 ω hω ↦
        mem_biasedSet_iff.mpr
          (biasedLadderSet_subset_biasedHatLadderSet N M α o (hbas_ext hs₁ hi1 hi2 hω).2))
      (fun s₁ _ ↦ biased_ae_explosionTime_eq_top hM hα β s₁) hs ht
  have hC_le : Λ_bad + ε * Λ_exc ≤
      2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α) := by
    have hε_le : ε ≤ (M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-(β / 2) * gammaParam M α) :=
      min_le_right _ _
    calc Λ_bad + ε * Λ_exc
        ≤ ((M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ) ^ 2) *
            Real.exp (-(β / 2) * gammaParam M α) := by
          nlinarith only [hε_le, show (0 : ℝ) ≤ Λ_exc by positivity]
      _ ≤ 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α) := by
          gcongr; exact mn_add_mn_sq_le (by omega)
  have hpart1_enn : ∀ l : BiasedState N M α, l.val ∈ biasedLadderSet N M α o →
      ENNReal.ofReal (Real.exp (-2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-(β / 2) * gammaParam M α))) ≤
        markJumpClockMeasure (Fin N × Fin M) {ω | ENNReal.ofReal t < P.hittingTime l θ ω} := by
    intro l hl
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hpart1_hat l (mem_biasedSet_iff.mpr
        (biasedLadderSet_subset_biasedHatLadderSet N M α o hl)))
    rw [show -2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α) =
      -(2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α)) * t by ring]
    nlinarith only [hC_le, ht]
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hreal := ENNReal.toReal_mono (measure_ne_top _ _) (hpart1_enn l hl)
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  · let F_u := ⋂ j ∈ Finset.range N, nearGreedyEvent hM α β u j
    have hFu_pre : IsPrefixMeasurableSet N F_u := isPrefixMeasurableSet_biInter _ fun j hj ↦ by
      rw [nearGreedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred u j
        (fun s' idx ↦ IsNearGreedyPair α s'.val idx)).mono_le (Finset.mem_range.mp hj)
    let δ : ℝ := (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-(β / 2) * gammaParam M α)
    let C : ℝ := 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α)
    have hFu_prob : ENNReal.ofReal (1 - δ) ≤ markJumpClockMeasure (Fin N × Fin M) F_u := by
      rw [show 1 - δ = 1 - (N : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α) by
        dsimp [δ]; ring]
      exact (ENNReal.ofReal_le_ofReal (bernoulli_zetaAlphaBeta N M α β N)).trans
        (prop4_2 hM hα hβ u N)
    have hbas := fun ω (hω : ω ∈ F_u) ↦
      biased_basin_to_ladder_nearGreedy hM hα0.le hα β u ω o (biasedConsensusSet N M α o)
        (fun _ h ↦ (mem_biasedConsensusSet_iff.mp h).1)
        (fun _ h ↦ (mem_biasedConsensusSet_iff.mp h).2.2.1)
        (fun _ hv a q hg ↦ biasedConsensus_nearGreedy_step_bm hN2 hM hα0 hα hv hg)
        hu (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
    have hle_enn := P.markJumpClockMeasure_hittingTime_le_of_prefix_excursion u θ
      (biasedSet (biasedLadderSet N M α o)) hFu_pre
      (fun ω hω j hj hmem ↦
        (biasedConsensusSet_disjoint_otherBiasedConsensusSet N M hM hα0.le o).notMem_of_mem_left
          ((hbas ω hω).1 j hj) (mem_biasedSet_iff.mp hmem))
      (fun ω hω ↦ mem_biasedSet_iff.mpr (hbas ω hω).2)
      (δ := δ) (C := C) (t := t) (by positivity) (by positivity) ht hFu_prob fun l hl ↦ by
        rw [show -C * t = -2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-(β / 2) * gammaParam M α) by dsimp [C]; ring]
        exact hpart1_enn l (mem_biasedSet_iff.mp hl)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal.trans_eq (by dsimp [δ, C]; ring)

/-! ### Calibrated scale `c_{\alpha,\beta}`, Corollary 30, and
Theorem 31 -/

private theorem canonBiasedLadder_calibrated_exists {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | ENNReal.ofReal c < (biasedProcess N M hM α β).hittingTime
        (canonBiasedLadder α 0) (biasedSet (otherBiasedConsensusSet N M α 0)) ω} =
      Real.exp (-1) :=
  markJump_calibrated_scale (biasedProcess N M hM α β)
    (biasedSet (otherBiasedConsensusSet N M α 0)) (canonBiasedLadder α 0)
    (by
      rw [mem_biasedSet_iff]
      exact (biasedConsensusSet_disjoint_otherBiasedConsensusSet N M hM hα0.le
        0).notMem_of_mem_left
        (biasedLadderSet_subset_biasedConsensusSet hN (gammaParam_pos_of_lt hα).le 0
          (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet α 0))))
    (biased_ae_explosionTime_eq_top hM hα β (canonBiasedLadder α 0))
    (biased_hittingTime_tail_tendsto_zero hN hM hα0 hα hβ 0 (canonBiasedLadder α 0)).1

/-- Calibrated exit-time scale `c_{\alpha,\beta} > 0` satisfying
`P_l(R^{\alpha,\beta,l}(\mathcal{C}_\alpha^{-o}) > c_{\alpha,\beta}) = exp (-1)` for every
`o ∈ O` and `l ∈ \mathcal{L}_\alpha^o` when `0 < α < 1 / (M - 1)` and `β ≥ 0`. -/
noncomputable def cAlphaBeta (N M : ℕ) [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) : ℝ :=
  if hβ : 0 ≤ β then Classical.choose (canonBiasedLadder_calibrated_exists hN hM hα0 hα hβ) else 1

theorem cAlphaBeta_pos {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) :
    0 < cAlphaBeta N M hN hM hα0 hα β := by
  unfold cAlphaBeta; split_ifs with hβ
  exacts [(Classical.choose_spec (canonBiasedLadder_calibrated_exists hN hM hα0 hα hβ)).1,
    zero_lt_one]

theorem cAlphaBeta_spec_all {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) (o : Fin M)
    {l : BiasedState N M α} (hl : l.val ∈ biasedLadderSet N M α o) :
    (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (cAlphaBeta N M hN hM hα0 hα β) <
          (biasedProcess N M hM α β).hittingTime l
            (biasedSet (otherBiasedConsensusSet N M α o)) ω} =
      Real.exp (-1) := by
  have hcanon : (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | ENNReal.ofReal (cAlphaBeta N M hN hM hα0 hα β) <
        (biasedProcess N M hM α β).hittingTime (canonBiasedLadder α 0)
          (biasedSet (otherBiasedConsensusSet N M α 0)) ω} = Real.exp (-1) := by
    dsimp only [cAlphaBeta]; split_ifs
    exact (Classical.choose_spec (canonBiasedLadder_calibrated_exists hN hM hα0 hα hβ)).2
  rwa [Measure.real, biasedProcess_ladder_hittingTime_gt_eq hM α β hl
    (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet α 0))]

/-- Corollary 30: exponential lower bound on the calibrated scale
`c_{\alpha,\beta}` for `0 < α < 1 / (M - 1)` and `β ≥ 0`. -/
theorem theo3coro2_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 2 : ℝ) * (N : ℝ) ^ (-3 : ℤ) * ((M : ℝ) + 1) ^ (-3 : ℤ) *
        Real.exp ((β / 2) * gammaParam M α) ≤
      cAlphaBeta N M (by omega) hM hα0 hα β := by
  have hc_pos := cAlphaBeta_pos (by omega : 2 ≤ N) hM hα0 hα β
  have hl0 : (canonBiasedLadder (N := N) α (0 : Fin M)).val ∈ biasedLadderSet N M α 0 :=
    mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet α 0)
  have hlow := (theo3lemm2_2 hN hM hα0 hα hβ hc_pos.le 0).1 (canonBiasedLadder α 0) hl0
  rw [cAlphaBeta_spec_all (by omega) hM hα0 hα hβ 0 hl0, Real.exp_le_exp] at hlow
  have hdiv := (div_le_iff₀ (by positivity :
      0 < 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α))).mpr
    (by linarith only [hlow] : 1 ≤ cAlphaBeta N M (by omega) hM hα0 hα β *
      (2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * gammaParam M α)))
  refine le_trans (le_of_eq ?_) hdiv
  rw [zpow_neg, zpow_neg, show -(β / 2) * gammaParam M α = -((β / 2) * gammaParam M α) by ring,
    Real.exp_neg]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
    show (M : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos _).ne']

/-- Theorem 31: metastability and uniform exponential exit-time convergence on
`\mathcal{C}_\alpha^o` for the communication-biased model (`0 < α < 1 / (M - 1)`) as `β → +∞`. -/
theorem theorem_3_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) :
    ∃ β₀ C₁ C₂ : ℝ, 0 < β₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ C₂ < 1 / 2 ∧
      ∀ {β : ℝ}, β₀ ≤ β → ∀ o : Fin M, ∀ u : BiasedState N M α,
        u.val ∈ biasedConsensusSet N M α o →
        Integrable (fun ω ↦ ((biasedProcess N M hM α β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal)
          (markJumpClockMeasure (Fin N × Fin M)) ∧
        0 < (∫ ω, ((biasedProcess N M hM α β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
          ∂markJumpClockMeasure (Fin N × Fin M)) ∧
        (⨆ t : {t : ℝ // 0 ≤ t},
          |(markJumpClockMeasure (Fin N × Fin M)).real
            {ω | t.1 < ((biasedProcess N M hM α β).hittingTime u
              (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal /
              (∫ ω', ((biasedProcess N M hM α β).hittingTime u
                (biasedSet (otherBiasedConsensusSet N M α o)) ω').toReal
                ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t.1)| ≤
          C₁ * β ^ 3 * Real.exp (-C₂ * β)) ∧
        (∀ v : BiasedState N M α, v.val ∈ biasedConsensusSet N M α o →
          |(∫ ω, ((biasedProcess N M hM α β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
            (∫ ω, ((biasedProcess N M hM α β).hittingTime v
              (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
              ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤
            C₁ * β ^ 3 * Real.exp (-C₂ * β)) := by
  have hN2 : 2 ≤ N := by omega
  let γ : ℝ := gammaParam M α
  have hγ : 0 < γ := gammaParam_pos_of_lt hα
  have hγ1 : γ ≤ 1 := gamma_le_one_bm hM hα0.le
  obtain ⟨C_lem, hC_lem, hlem1⟩ := theo3lemm1_2 hN hM hα0 hα
  let B_exp : ℝ := 16 * Real.exp (-1) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 / γ
  let C : ℝ := max C_lem B_exp
  let δ : ℝ := γ / 4
  let K : ℝ := (N : ℝ) ^ 2 * (M : ℝ) + B_exp
  let θ_rate : ℝ := γ / 4
  have hB_pos : 0 < B_exp := by positivity
  obtain ⟨β₁, hβ₁, K', hK', hsand⟩ :=
    markJump_basin_sandwich_evamonm (S := BiasedState N M α) (ι := Fin N × Fin M)
      (C := C) (δ := δ) (K := K) (θ_rate := θ_rate)
      (lt_of_lt_of_le hC_lem (le_max_left _ _)) (by positivity) (by positivity) (by positivity)
  let A₁ : ℝ := 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3
  let β₀ : ℝ := max β₁ (max (Real.log (4 * A₁) * (2 / γ)) (Real.log (4 * C_lem) * (2 / γ)))
  let C₂ : ℝ := min (min (δ / 3) (1 / 2)) θ_rate
  have hβ₀_ge1 : 1 ≤ β₀ := hβ₁.trans (le_max_left _ _)
  have hC₂_lt : C₂ < 1 / 2 := (min_le_left _ _).trans_lt <| (min_le_left _ _).trans_lt <| by
    dsimp [δ]; linarith only [hγ1]
  refine ⟨β₀, K', C₂, by linarith only [hβ₀_ge1], hK',
    lt_min (lt_min (by positivity) (by norm_num)) (by positivity), hC₂_lt, fun {β} hβ o u hu ↦ ?_⟩
  have hβ0 : 0 ≤ β := by linarith only [hβ₀_ge1, hβ]
  let ε₁ : ℝ := A₁ * Real.exp (-(β / 2) * γ)
  let ε₂ : ℝ := C_lem * Real.exp (-(β / 2) * γ)
  have hexp_inv : ∀ {a : ℝ}, 0 < a → Real.log (4 * a) * (2 / γ) ≤ β →
      a * Real.exp (-(β / 2) * γ) ≤ 1 / 4 := fun {a} ha hlog ↦ by
    have hexp : Real.exp (-(β / 2) * γ) ≤ (4 * a)⁻¹ := by
      rw [show -(β / 2) * γ = -((β / 2) * γ) by ring, Real.exp_neg,
        ← Real.exp_log (by positivity : 0 < 4 * a)]
      refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 / γ)).mpr hlog
      rw [div_div_eq_mul_div] at hmul
      linarith only [hmul, show β * γ / 2 = (β / 2) * γ by ring]
    exact (mul_le_mul_of_nonneg_left hexp ha.le).trans_eq (by field_simp [ha.ne'])
  have hε₁_le : ε₁ ≤ 1 / 4 :=
    hexp_inv (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans hβ)
  have hε₂_le : ε₂ ≤ 1 / 4 :=
    hexp_inv hC_lem (((le_max_right _ _).trans (le_max_right _ _)).trans hβ)
  have hl₀_mem : (canonBiasedLadder (N := N) α o).val ∈ biasedLadderSet N M α o :=
    mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet α o)
  have h1 : (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | (biasedProcess N M hM α β).hittingTime (canonBiasedLadder α o)
        (biasedSet (otherBiasedConsensusSet N M α o)) ω ≤ ENNReal.ofReal 1} ≤ ε₁ := by
    have hsurv := (theo3lemm2_2 hN hM hα0 hα hβ0 zero_le_one o).1 (canonBiasedLadder α o) hl₀_mem
    rw [mul_one, show -2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
      Real.exp (-(β / 2) * gammaParam M α) = -ε₁ by dsimp [ε₁, A₁, γ]; ring] at hsurv
    rw [show {ω : JumpClockSpace (Fin N × Fin M) |
        (biasedProcess N M hM α β).hittingTime (canonBiasedLadder α o)
          (biasedSet (otherBiasedConsensusSet N M α o)) ω ≤ ENNReal.ofReal 1} =
        {ω | ENNReal.ofReal 1 < (biasedProcess N M hM α β).hittingTime (canonBiasedLadder α o)
          (biasedSet (otherBiasedConsensusSet N M α o)) ω}ᶜ by ext ω; simp,
      Measure.real, measure_compl (measurableSet_lt measurable_const
        ((biasedProcess N M hM α β).measurable_hittingTime (canonBiasedLadder α o) _))
        (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    dsimp only [Measure.real] at hsurv; linarith only [hsurv, Real.add_one_le_exp (-ε₁)]
  have h2 : ∀ v : BiasedState N M α,
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (2 * β) < (biasedProcess N M hM α β).hittingTime v
          (biasedSet (biasedLadderSet N M α o) ∪
            biasedSet (otherBiasedConsensusSet N M α o)) ω} ≤ ε₂ := by
    intro v
    have hsub : biasedSet (α := α) (totalBiasedLadderSet N M α) ⊆
        biasedSet (α := α) (biasedLadderSet N M α o) ∪
          biasedSet (α := α) (otherBiasedConsensusSet N M α o) := by
      intro x hx
      rcases mem_totalBiasedLadderSet_iff.mp (mem_biasedSet_iff.mp hx) with ⟨p, hp⟩
      by_cases hpo : p = o
      · exact Or.inl (mem_biasedSet_iff.mpr (hpo ▸ hp))
      · exact Or.inr (mem_biasedSet_iff.mpr
          (mem_otherBiasedConsensusSet_iff.mpr
            ⟨p, hpo, biasedLadderSet_subset_biasedConsensusSet hN2 hγ.le p hp⟩))
    exact (measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω (hittingTime_mono_set _ v hsub ω))
      (measure_ne_top _ _)).trans (hlem1 hβ0 v)
  have hsplit : Real.exp (-(β / 2) * γ) =
      Real.exp (-β / (4 / γ)) * Real.exp (-(γ / 4) * β) := by
    rw [← Real.exp_add]; congr 1; field_simp [hγ.ne']; ring
  have hβ_exp : β * Real.exp (-(β / 2) * γ) ≤
      (4 / γ) * Real.exp (-1) * Real.exp (-(γ / 4) * β) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_mul_neg_div_le (by positivity) β) (Real.exp_nonneg _)
  have h3 : max (2 * β / cAlphaBeta N M hN2 hM hα0 hα β) ε₂ ≤ C * Real.exp (-δ * β) := by
    refine max_le ?_ ?_
    · have hratio : 2 * β / cAlphaBeta N M hN2 hM hα0 hα β ≤
          4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * (β * Real.exp (-(β / 2) * γ)) := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (theo3coro2_2 hN hM hα0 hα hβ0)).trans_eq ?_
        rw [zpow_neg, zpow_neg, show -(β / 2) * γ = -((β / 2) * γ) by ring, Real.exp_neg]
        field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
          show (M : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos _).ne']; ring
      calc 2 * β / cAlphaBeta N M hN2 hM hα0 hα β
          ≤ 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
              ((4 / γ) * Real.exp (-1) * Real.exp (-(γ / 4) * β)) :=
            hratio.trans (mul_le_mul_of_nonneg_left hβ_exp (by positivity))
        _ = B_exp * Real.exp (-δ * β) := by dsimp [B_exp, δ]; ring
        _ ≤ C * Real.exp (-δ * β) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        (le_trans hC_lem.le (le_max_left _ _))
      dsimp [δ]; nlinarith only [hγ, hβ0]
  have h4 : ∀ v ∈ biasedSet (biasedConsensusSet N M α o),
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | (biasedProcess N M hM α β).hittingTime v
          (biasedSet (otherBiasedConsensusSet N M α o)) ω ≤ ENNReal.ofReal (2 * β)} ≤
        K * Real.exp (-θ_rate * β) := fun v hv ↦ by
    have hlow := (theo3lemm2_2 hN hM hα0 hα hβ0 (t := 2 * β) (by positivity) o).2 v
      (mem_biasedSet_iff.mp hv)
    have hterm1 : (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-(β / 2) * γ) ≤
        (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-θ_rate * β) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by dsimp [θ_rate]; nlinarith only [hγ, hβ0])) (by positivity)
    have hterm2 : 2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * γ) ≤
        B_exp * Real.exp (-θ_rate * β) := by
      have hmul := mul_le_mul_of_nonneg_left hβ_exp
        (by positivity : 0 ≤ 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3)
      have hl : 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * (β * Real.exp (-(β / 2) * γ)) =
          2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * γ) := by ring
      have hr : 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          ((4 / γ) * Real.exp (-1) * Real.exp (-(γ / 4) * β)) =
          B_exp * Real.exp (-θ_rate * β) := by dsimp [B_exp, θ_rate]; ring
      rw [hl, hr] at hmul; exact hmul
    have hexpand : ((N : ℝ) ^ 2 * (M : ℝ) + 2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3) *
        Real.exp (-(β / 2) * γ) =
        (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-(β / 2) * γ) +
          2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-(β / 2) * γ) := by ring
    exact hlow.trans (by dsimp [K, γ] at *; linarith only [hexpand, hterm1, hterm2])
  obtain ⟨hInt, hEpos, _, hsup, hratio⟩ := hsand (le_trans (le_max_left _ _) hβ)
    (biasedProcess N M hM α β) (biasedSet (biasedLadderSet N M α o))
    (biasedSet (biasedConsensusSet N M α o)) (biasedSet (otherBiasedConsensusSet N M α o))
    (canonBiasedLadder α o)
    (fun l hl t _ ↦ by
      simp only [Measure.real]; congr 1
      exact biasedProcess_ladder_hittingTime_gt_eq hM α β (mem_biasedSet_iff.mp hl) hl₀_mem t)
    (biased_ae_explosionTime_eq_top hM hα β)
    (fun v ↦ (biased_hittingTime_tail_tendsto_zero hN2 hM hα0 hα hβ0 o v).2)
    zero_lt_one (by linarith only [hβ₀_ge1, hβ]) (cAlphaBeta_pos hN2 hM hα0 hα β).le
    (by positivity) (by positivity) (by linarith only [hε₁_le, hε₂_le])
    h1 h2 (cAlphaBeta_spec_all hN2 hM hα0 hα hβ0 o hl₀_mem) h3 h4 u (mem_biasedSet_iff.mpr hu)
  exact ⟨hInt, hEpos, hsup, fun v hv ↦ hratio v (mem_biasedSet_iff.mpr hv)⟩

end Papers.arxiv_2607_19651
