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

public import Papers.arxiv_2607_19651.GreedyDynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication-Biased Greedy Dynamics and Jump-Rate Lower Bounds

This module formalizes the Appendix C near-greedy dynamics and jump-rate
estimates for the communication-biased process (`0 < α < 1 / (M - 1)`): Propositions
21–24, `prop1_alpha` (used in Theorem 16),
Bernoulli bounds for `\zeta_{\alpha,\beta}`, closure and convergence to `\mathcal{L}_\alpha`,
and Remark 8.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory

/-! ### Auxiliary biased step bounds -/

private theorem m_sub_one_pos' {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_le_one' {M : ℕ} (hM : 2 ≤ M) : 1 / ((M : ℝ) - 1) ≤ 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private theorem biased_stateAtStep_succ {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ((biasedProcess N M hM α β).stateAtStep u ω (k + 1)).val =
      biasOp α ((biasedProcess N M hM α β).markAtStep u ω k).1
        ((biasedProcess N M hM α β).markAtStep u ω k).2
        ((biasedProcess N M hM α β).stateAtStep u ω k).val := by
  rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
    biasedProcess_step, val_biasedStep]

private theorem biased_entry_le_of_nonpos {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hγ : 0 ≤ gammaParam M α) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω k).val b p ≤ 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω (k + t)).val b p ≤ (t : ℝ) := by
  intro t; induction t with
  | zero => intro p; simpa using hz p
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, biased_stateAtStep_succ]
    by_cases hba : b = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; positivity
    · by_cases hpo : p = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hpo h]
        have := ih p; push_cast; linarith
      · rw [biasOp_eq_gamma α _ _ _ b p hba hpo]
        have := ih p; push_cast; linarith

private theorem biased_abs_entry_le_of_zero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hγ0 : 0 ≤ gammaParam M α) (hγ1 : gammaParam M α ≤ 1) (β : ℝ)
    (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω k).val b p = 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      |((biasedProcess N M hM α β).stateAtStep u ω (k + t)).val b p| ≤ (t : ℝ) := by
  intro t; induction t with
  | zero => intro p; simp [hz p]
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, biased_stateAtStep_succ]
    by_cases hba : b = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]
      simpa using (Nat.cast_nonneg (t + 1) : (0 : ℝ) ≤ (t + 1 : ℕ))
    · by_cases hpo : p = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hpo h]
        have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [biasOp_eq_gamma α _ _ _ b p hba hpo]
        have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem biased_entry_le_maxEntry_add {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hγ : 0 ≤ gammaParam M α) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (k t : ℕ) :
    ∀ a o, ((biasedProcess N M hM α β).stateAtStep u ω (k + t)).val a o ≤
      maxEntry ((biasedProcess N M hM α β).stateAtStep u ω k).val + (t : ℝ) := by
  induction t with
  | zero => intro a o; simpa using le_maxEntry _ a o
  | succ t ih =>
    intro a o; rw [← Nat.add_assoc, biased_stateAtStep_succ]
    have h0 : 0 ≤ maxEntry ((biasedProcess N M hM α β).stateAtStep u ω k).val :=
      maxEntry_nonneg (biasedStateSpace_minRowNorm_eq_zero
        ((biasedProcess N M hM α β).stateAtStep u ω k).mem)
    by_cases haa' : a = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd haa' h]; positivity
    · by_cases hoo' : o = ((biasedProcess N M hM α β).markAtStep u ω (k + t)).2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h haa',
          ite_eq_left_iff.mpr fun h ↦ absurd hoo' h]
        have := ih a o; push_cast; linarith
      · rw [biasOp_eq_gamma α _ _ _ a o haa' hoo']
        have := ih a o; push_cast; linarith

/-! ### Biased `prop1_alpha`, `prop1_2`, and `prop2_2` -/

/-- Entrywise analogue of Proposition 5 valid for all `α < 1 / (M - 1)`. -/
theorem prop1_alpha {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) :
    ∃ n < N, ∀ o : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω n).val
      ((biasedProcess N M hM α β).markAtStep u ω n).1 o < (N : ℝ) := by
  by_contra hcon; push Not at hcon
  have hγ : 0 ≤ gammaParam M α := (gammaParam_pos_of_lt hα).le
  obtain ⟨a₀, ha₀⟩ :=
    (minRowNorm_eq_zero_iff u.val).mp (biasedStateSpace_minRowNorm_eq_zero u.mem)
  let A : ℕ → Fin N := fun k ↦ ((biasedProcess N M hM α β).markAtStep u ω k).1
  let f : Fin (N + 1) → Fin N := fun k ↦ if k.1 = 0 then a₀ else A (k.1 - 1)
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  let n : ℕ := y.1 - 1
  have hnN : n < N := by omega
  have hfy : f y = A n :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by have : x.1 < y.1 := hlt; omega)
  obtain ⟨o, ho⟩ := hcon n hnN
  have hk₀ : ∃ k₀ ≤ n, ∀ q : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω k₀).val (A n) q = 0 := by
    by_cases hx0 : x.1 = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have ha : A n = a₀ := by rw [← hfy, ← hfeq]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
      simpa [ha] using ha₀
    · let m : ℕ := x.1 - 1
      have hxm : x.1 = m + 1 := by have : x.1 < y.1 := hlt; omega
      refine ⟨x.1, by have : x.1 < y.1 := hlt; omega, fun q ↦ ?_⟩
      have ha : A n = A m := by
        rw [← hfy, ← hfeq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
      rw [ha, hxm, biased_stateAtStep_succ, biasOp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨k₀, hk₀n, hz⟩ := hk₀
  have hle := biased_entry_le_of_nonpos hM hγ β u ω k₀ (A n) (fun q ↦ (hz q).le) (n - k₀) o
  rw [Nat.add_sub_cancel' hk₀n] at hle
  have hltN : ((n - k₀ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n - k₀ < N)
  linarith

/-- Proposition 21: for `0 ≤ α < 1 / (M - 1)`, among the first `N` jumps of the
biased process, at least one comes from an actor whose row norm is strictly less than `N`. -/
theorem prop1_2 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) :
    ∃ n < N, rowNorm ((biasedProcess N M hM α β).stateAtStep u ω n).val
      ((biasedProcess N M hM α β).markAtStep u ω n).1 < (N : ℝ) := by
  by_contra hcon; push Not at hcon
  have hγ0 : 0 ≤ gammaParam M α := (gammaParam_pos_of_lt hα).le
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0).trans (one_div_sub_le_one' hM)
  obtain ⟨a₀, ha₀⟩ :=
    (minRowNorm_eq_zero_iff u.val).mp (biasedStateSpace_minRowNorm_eq_zero u.mem)
  let A : ℕ → Fin N := fun k ↦ ((biasedProcess N M hM α β).markAtStep u ω k).1
  let f : Fin (N + 1) → Fin N := fun k ↦ if k.1 = 0 then a₀ else A (k.1 - 1)
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  let n : ℕ := y.1 - 1
  have hnN : n < N := by omega
  have hfy : f y = A n :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by have : x.1 < y.1 := hlt; omega)
  refine not_lt_of_ge (hcon n hnN) (rowNorm_lt_iff.mpr fun p ↦ ?_)
  have hk₀ : ∃ k₀ ≤ n, ∀ q : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω k₀).val (A n) q = 0 := by
    by_cases hx0 : x.1 = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have ha : A n = a₀ := by rw [← hfy, ← hfeq]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
      simpa [ha] using ha₀
    · let m : ℕ := x.1 - 1
      have hxm : x.1 = m + 1 := by have : x.1 < y.1 := hlt; omega
      refine ⟨x.1, by have : x.1 < y.1 := hlt; omega, fun q ↦ ?_⟩
      have ha : A n = A m := by
        rw [← hfy, ← hfeq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
      rw [ha, hxm, biased_stateAtStep_succ, biasOp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨k₀, hk₀n, hz⟩ := hk₀
  have hle := biased_abs_entry_le_of_zero hM hγ0 hγ1 β u ω k₀ (A n) hz (n - k₀) p
  rw [Nat.add_sub_cancel' hk₀n] at hle
  exact hle.trans_lt (by exact_mod_cast (by omega : n - k₀ < N))

/-- Sharp `N - 1 / 2` entrywise upper bound after `N` consecutive near-greedy steps. -/
theorem prop2_2_maxEntry_lt {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α)
    {ω : JumpClockSpace (Fin N × Fin M)} (hω : ∀ j < N, ω ∈ nearGreedyEvent hM α β u j) :
    maxEntry ((biasedProcess N M hM α β).stateAtStep u ω N).val < (N : ℝ) - 1 / 2 := by
  have hγ0 : 0 ≤ gammaParam M α := (gammaParam_pos_of_lt hα).le
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0).trans (one_div_sub_le_one' hM)
  refine maxEntry_lt_iff.mpr ?_
  let A : Fin N → Fin N := fun j ↦ ((biasedProcess N M hM α β).markAtStep u ω j.1).1
  by_cases hinj : Function.Injective A
  · intro a o; obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj a
    have hreset : ∀ p : Fin M,
        ((biasedProcess N M hM α β).stateAtStep u ω (j.1 + 1)).val a p ≤ 0 := fun p ↦ by
      rw [biased_stateAtStep_succ, biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj.symm h]
    have hle := biased_entry_le_of_nonpos hM hγ0 β u ω (j.1 + 1) a hreset (N - (j.1 + 1)) o
    rw [Nat.add_sub_cancel' j.2] at hle
    have hsub : ((N - (j.1 + 1) : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (N - (j.1 + 1) : ℕ) ≤ N - 1 := by omega
      have h2 : ((N - (j.1 + 1) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.cast_one] at h2
    linarith
  · have hnot := hinj; simp only [Function.Injective, not_forall] at hnot
    rcases hnot with ⟨i, m, him, hne⟩
    wlog hlt : i < m generalizing i m
    · exact this m i him.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hreset : ∀ p : Fin M,
        ((biasedProcess N M hM α β).stateAtStep u ω (i.1 + 1)).val (A m) p ≤ 0 := fun p ↦ by
      rw [biased_stateAtStep_succ, biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd him.symm h]
    have hle := biased_entry_le_of_nonpos hM hγ0 β u ω (i.1 + 1) (A m) hreset (m.1 - (i.1 + 1))
      ((biasedProcess N M hM α β).markAtStep u ω m.1).2
    rw [Nat.add_sub_cancel' hlt] at hle
    have hng := isNearGreedyPair_iff.mp (mem_nearGreedyEvent_iff.mp (hω m.1 m.2))
    have hsub : ((m.1 - (i.1 + 1) : ℕ) : ℝ) ≤ (m.1 : ℝ) - 1 := by
      have h1 : (m.1 - (i.1 + 1) : ℕ) ≤ m.1 - 1 := by omega
      have h2 : ((m.1 - (i.1 + 1) : ℕ) : ℝ) ≤ ((m.1 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), Nat.cast_one] at h2
    have hmax_m : maxEntry ((biasedProcess N M hM α β).stateAtStep u ω m.1).val <
        (m.1 : ℝ) - 1 + gammaParam M α / 2 := by
      change maxEntry _ - gammaParam M α / 2 < _ at hng; linarith
    intro a o; have hN := biased_entry_le_maxEntry_add hM hγ0 β u ω m.1 (N - m.1) a o
    rw [Nat.add_sub_cancel' m.2.le, Nat.cast_sub m.2.le] at hN
    linarith

/-- Proposition 22: after `N` consecutive near-greedy steps from `u ∈ S^α`, every
entry of `U_{T_N}^α` lies strictly in `(-M * N, N)`. -/
theorem prop2_2 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α)
    {ω : JumpClockSpace (Fin N × Fin M)} (hω : ∀ j < N, ω ∈ nearGreedyEvent hM α β u j) :
    ∀ (a : Fin N) (o : Fin M),
      -((M * N : ℕ) : ℝ) < ((biasedProcess N M hM α β).stateAtStep u ω N).val a o ∧
        ((biasedProcess N M hM α β).stateAtStep u ω N).val a o < (N : ℝ) := by
  have hmax := prop2_2_maxEntry_lt hM hα0 hα β u hω
  have hupper : ∀ (a : Fin N) (o : Fin M),
      ((biasedProcess N M hM α β).stateAtStep u ω N).val a o < (N : ℝ) := fun a o ↦
    (le_maxEntry _ a o).trans_lt (by linarith)
  intro a o; refine ⟨?_, hupper a o⟩
  rcases mem_biasedStateSpace_iff.mp
    ((biasedProcess N M hM α β).stateAtStep u ω N).mem with ⟨c, _, _, hrow⟩
  have hMsub := m_sub_one_pos' hM
  have hsum_nn : 0 ≤ ∑ p : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω N).val a p := by
    rw [Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow hM α (c a)]
    positivity
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun p ↦ ((biasedProcess N M hM α β).stateAtStep u ω N).val a p) (mem_univ o)
  have hne : (Finset.univ.erase o : Finset (Fin M)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
      Fintype.card_fin]; omega
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hupper a p
  have hconst : ∑ _ ∈ Finset.univ.erase o, (N : ℝ) = ((M - 1 : ℕ) : ℝ) * (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hMN : ((M - 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  linarith

/-! ### Positive-column lower bound, biased ladder closure, and Proposition 23 -/

/-- If a nonzero count row has all entries off opinion `o` nonpositive (for `α > 0`, or with at
least one nonzero pressure entry when `α = 0`), then its `o`-th entry is at least `1`. -/
theorem biasedRow_ge_one_of_nonpos_ne {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 1 / ((M : ℝ) - 1)) {c : Fin M → ℕ} (hc : 1 ≤ ∑ q : Fin M, c q)
    {o : Fin M} (hnonpos : ∀ p ≠ o, biasedRow α c p ≤ 0)
    (hne : 0 < α ∨ ∃ p : Fin M, biasedRow α c p ≠ 0) :
    1 ≤ biasedRow α c o := by
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hMsub := m_sub_one_pos' hM
  have hpos_o : 0 < biasedRow α c o := by
    rcases hne with hα_pos | ⟨p₀, hp₀⟩
    · have hsum_pos : 0 < ∑ p : Fin M, biasedRow α c p := by
        rw [sum_biasedRow hM α c]
        have hc_pos : (0 : ℝ) < ((∑ q : Fin M, c q : ℕ) : ℝ) := by exact_mod_cast hc
        positivity
      have hsplit := Finset.add_sum_erase Finset.univ (biasedRow α c) (mem_univ o)
      have hsum_np : ∑ p ∈ Finset.univ.erase o, biasedRow α c p ≤ 0 :=
        Finset.sum_nonpos fun p hp ↦ hnonpos p (Finset.ne_of_mem_erase hp)
      linarith
    · by_contra hle; push Not at hle
      have hall_np : ∀ p : Fin M, biasedRow α c p ≤ 0 := fun p ↦ by
        by_cases hpo : p = o
        · subst hpo; exact hle
        · exact hnonpos p hpo
      have hsum_nn : 0 ≤ ∑ p : Fin M, biasedRow α c p := by
        rw [sum_biasedRow hM α c]; positivity
      have hsum0 : ∑ p : Fin M, biasedRow α c p = 0 :=
        le_antisymm (Finset.sum_nonpos fun p _ ↦ hall_np p) hsum_nn
      exact hp₀ ((Finset.sum_eq_zero_iff_of_nonpos fun p _ ↦ hall_np p).mp hsum0 p₀ (mem_univ p₀))
  have hcp_lt : ∀ p ≠ o, c p < c o := fun p hpo ↦ by
    have hp := hnonpos p hpo
    simp only [biasedRow_apply] at hp hpos_o
    have hmul : (c p : ℝ) * (1 + gammaParam M α) < (c o : ℝ) * (1 + gammaParam M α) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right hmul (by linarith)
  have hco1 : (1 : ℝ) ≤ (c o : ℝ) := by
    let p₁ : Fin M := ⟨if o.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hp₁ : p₁ ≠ o := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [p₁] at hv; split_ifs at hv <;> omega
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hcp_lt p₁ hp₁))
  have hsum_le : ((∑ q : Fin M, c q : ℕ) : ℝ) ≤
      (M : ℝ) * (c o : ℝ) - ((M : ℝ) - 1) := by
    have hsplit : ((∑ q : Fin M, c q : ℕ) : ℝ) =
        (c o : ℝ) + ∑ p ∈ Finset.univ.erase o, (c p : ℝ) := by
      push_cast; exact (Finset.add_sum_erase Finset.univ (fun q ↦ (c q : ℝ)) (mem_univ o)).symm
    have hrest : ∑ p ∈ Finset.univ.erase o, (c p : ℝ) ≤
        ((M : ℝ) - 1) * ((c o : ℝ) - 1) := by
      calc ∑ p ∈ Finset.univ.erase o, (c p : ℝ)
          ≤ ∑ _ ∈ Finset.univ.erase o, ((c o : ℝ) - 1) :=
            Finset.sum_le_sum fun p hp ↦ by
              have hlt : ((c p + 1 : ℕ) : ℝ) ≤ (c o : ℝ) := by
                exact_mod_cast hcp_lt p (Finset.ne_of_mem_erase hp)
              push_cast at hlt; linarith
        _ = ((M : ℝ) - 1) * ((c o : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    linarith
  have hlow : (c o : ℝ) * (1 + gammaParam M α) -
      gammaParam M α * ((M : ℝ) * (c o : ℝ) - ((M : ℝ) - 1)) ≤ biasedRow α c o := by
    rw [biasedRow_apply]; nlinarith
  have hid : (c o : ℝ) * (1 + gammaParam M α) -
      gammaParam M α * ((M : ℝ) * (c o : ℝ) - ((M : ℝ) - 1)) =
      1 + ((c o : ℝ) - 1) * ((M : ℝ) - 1) * α := by
    rw [gammaParam_def]; field_simp [hMsub.ne']; ring
  rw [hid] at hlow
  have hnonneg : 0 ≤ ((c o : ℝ) - 1) * ((M : ℝ) - 1) * α := by
    have : 0 ≤ (c o : ℝ) - 1 := by linarith
    positivity
  linarith

/-- A near-greedy transition from any biased ladder state in `\mathcal{L}_\alpha^o` remains in
`\mathcal{L}_\alpha^o`. -/
theorem biasedLadder_nearGreedy_closed {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1))
    {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hu : u ∈ biasedLadderSet N M α o)
    {a : Fin N} {p : Fin M} (hg : IsNearGreedyPair α u (a, p)) :
    biasOp α a p u ∈ biasedLadderSet N M α o := by
  rcases mem_biasedLadderSet_iff.mp hu with ⟨huS, ⟨f, hf⟩, hother⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0).trans (one_div_sub_le_one' hM)
  let aMax : Fin N := f.symm ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩
  have hmax : maxEntry u = (N : ℝ) - 1 := by
    refine le_antisymm (maxEntry_le_iff.mpr fun b q ↦ ?_) ?_
    · by_cases hq : q = o
      · subst hq; rw [hf b, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
        exact_mod_cast Nat.le_pred_of_lt (f b).2
      · rw [hother b q hq, hf b]
        have hnp : -gammaParam M α * (f b : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0.le) (Nat.cast_nonneg _)
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
    · have haMax : u aMax o = (N : ℝ) - 1 := by
        rw [hf aMax, Equiv.apply_symm_apply, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      exact haMax ▸ le_maxEntry u aMax o
  have hng := isNearGreedyPair_iff.mp hg
  rw [hmax] at hng
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpeq : p = o := by
    by_contra hne
    have hnp : u a p ≤ 0 := by
      rw [hother a p hne, hf a]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0.le) (Nat.cast_nonneg _)
    linarith
  subst hpeq
  have hfa : (f a).1 = N - 1 := by
    have hfa_lt : (f a).1 < N := (f a).2
    by_contra hne
    have hle : ((f a).1 : ℝ) ≤ (N : ℝ) - 2 := by
      have h1 : (f a).1 ≤ N - 2 := by omega
      have h2 : ((f a).1 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hN, Nat.cast_two] at h2
    rw [hf a] at hng; linarith
  refine mem_biasedLadderSet_iff.mpr ⟨biasOp_mem_biasedStateSpace hM α a p huS,
    ⟨f.trans (Equiv.addRight ⟨1, by omega⟩), fun b ↦ ?_⟩, fun b q hqp ↦ ?_⟩
  · simp only [Equiv.trans_apply, Equiv.coe_addRight, biasOp_apply, ite_true]
    by_cases hba : b = a
    · subst hba; have hadd : (f b + ⟨1, by omega⟩ : Fin N).1 = 0 := by
        rw [Fin.val_add, hfa, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
      simp [hadd]
    · have hne_fa : (f b).1 ≠ N - 1 := fun h ↦ hba (f.injective (Fin.ext (h.trans hfa.symm)))
      have hlt : (f b).1 + 1 < N := by have := (f b).2; omega
      have hadd : (f b + ⟨1, by omega⟩ : Fin N).1 = (f b).1 + 1 := by
        rw [Fin.val_add]; exact Nat.mod_eq_of_lt hlt
      simp [hba, hf b, hadd]
  · by_cases hba : b = a
    · subst hba; simp [biasOp_apply]
    · rw [biasOp_eq_gamma α a p u b q hba hqp, hother b q hqp, biasOp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring

private theorem biasedConsensus_nearGreedy_step {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1))
    {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ biasedConsensusSet N M α o)
    {a : Fin N} {p : Fin M} (hg : IsNearGreedyPair α v (a, p)) :
    p = o ∧ biasOp α a p v ∈ biasedConsensusSet N M α o := by
  rcases mem_biasedConsensusSet_iff.mp hv with ⟨hvS, _, hpos, hneg⟩
  rcases mem_biasedStateSpace_iff.mp hvS with ⟨c, hinj, ⟨a₀, ha₀⟩, hrow⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0.le).trans (one_div_sub_le_one' hM)
  let a₁ : Fin N := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have ha₁ : a₁ ≠ a₀ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [a₁] at hv; split_ifs at hv <;> omega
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

/-- `N` consecutive near-greedy steps starting from `biasedConsensusSet N M α o` land in
`biasedLadderSet N M α o`. -/
theorem biasedConsensus_to_biasedLadder_nearGreedy {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ)
    (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (k₀ : ℕ) (o : Fin M)
    (hk₀ : ((biasedProcess N M hM α β).stateAtStep u ω k₀).val ∈ biasedConsensusSet N M α o)
    (hω : ∀ j < N, ω ∈ nearGreedyEvent hM α β u (k₀ + j)) :
    ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + N)).val ∈ biasedLadderSet N M α o := by
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0.le).trans (one_div_sub_le_one' hM)
  have hstep : ∀ t ≤ N,
      ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + t)).val ∈ biasedConsensusSet N M α o ∧
      (∀ j < t, ((biasedProcess N M hM α β).markAtStep u ω (k₀ + j)).2 = o) ∧
      (∀ i j, i < j → j < t →
        ((biasedProcess N M hM α β).markAtStep u ω (k₀ + i)).1 ≠
          ((biasedProcess N M hM α β).markAtStep u ω (k₀ + j)).1) := by
    intro t; induction t with
    | zero => intro _; exact ⟨hk₀, fun j hj ↦ by omega, fun i j _ hj ↦ by omega⟩
    | succ t ih =>
      intro ht; obtain ⟨hcons, hop, hinj⟩ := ih (by omega)
      have hng := mem_nearGreedyEvent_iff.mp (hω t (by omega))
      obtain ⟨ht_o, hcons'⟩ := biasedConsensus_nearGreedy_step hN hM hα0 hα hcons hng
      have hsucc : ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + (t + 1))).val ∈
          biasedConsensusSet N M α o := by
        rw [← Nat.add_assoc, biased_stateAtStep_succ]; exact hcons'
      refine ⟨hsucc, fun j hj ↦ ?_, fun i j hij hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        · exact hop j hlt
        · rw [heq_j]; exact ht_o
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        · exact hinj i j hij hlt
        · rw [heq_j] at hij; rw [heq_j]; intro heq
          let S_seen : Finset (Fin N) := (Finset.range t).image
            fun m ↦ ((biasedProcess N M hM α β).markAtStep u ω (k₀ + m)).1
          have hcard : S_seen.card < Fintype.card (Fin N) := by
            rw [Fintype.card_fin]
            exact (Finset.card_image_le.trans (Finset.card_range t).le).trans_lt (by omega)
          obtain ⟨b, hb⟩ : ∃ b : Fin N, b ∉ S_seen := by
            by_contra hall; push Not at hall
            rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hcard
            exact lt_irrefl _ hcard
          have hb_ne : ∀ m < t, ((biasedProcess N M hM α β).markAtStep u ω (k₀ + m)).1 ≠ b :=
            fun m hm heqm ↦ hb (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, heqm⟩)
          have hval_b : ∀ d ≤ t, ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + d)).val b o =
              ((biasedProcess N M hM α β).stateAtStep u ω k₀).val b o + (d : ℝ) := fun d ↦ by
            induction d with
            | zero => intro _; simp
            | succ d ihd =>
              intro hd; rw [← Nat.add_assoc, biased_stateAtStep_succ, biasOp_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h (hb_ne d (by omega)).symm,
                ite_eq_left_iff.mpr fun h ↦ absurd (hop d (by omega)).symm h, ihd (by omega)]
              push_cast; ring
          have hb_ge : (t : ℝ) ≤
              ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + t)).val b o := by
            rw [hval_b t le_rfl]; linarith [(mem_biasedConsensusSet_iff.mp hk₀).2.2.1 b]
          have hreset : ∀ p : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω
                (k₀ + i + 1)).val ((biasedProcess N M hM α β).markAtStep u ω (k₀ + t)).1 p ≤ 0 :=
            fun p ↦ by rw [biased_stateAtStep_succ, biasOp_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]
          have hle_a := biased_entry_le_of_nonpos hM hγ0.le β u ω (k₀ + i + 1)
            ((biasedProcess N M hM α β).markAtStep u ω (k₀ + t)).1 hreset (t - (i + 1))
            ((biasedProcess N M hM α β).markAtStep u ω (k₀ + t)).2
          rw [show k₀ + i + 1 + (t - (i + 1)) = k₀ + t by omega] at hle_a
          have ha_le : ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + t)).val
              ((biasedProcess N M hM α β).markAtStep u ω (k₀ + t)).1
              ((biasedProcess N M hM α β).markAtStep u ω (k₀ + t)).2 ≤ (t : ℝ) - 1 := by
            have h1 : t - (i + 1) ≤ t - 1 := by omega
            have h2 : ((t - (i + 1) : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h1
            rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h2; exact hle_a.trans h2
          have hng' := isNearGreedyPair_iff.mp hng
          linarith [le_maxEntry ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + t)).val b o]
  obtain ⟨hcons_N, hop_N, hinj_N⟩ := hstep N le_rfl
  let A_fin : Fin N → Fin N := fun j ↦ ((biasedProcess N M hM α β).markAtStep u ω (k₀ + j.1)).1
  have hinj_fin : Function.Injective A_fin := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hinj_N x.1 y.1 hlt y.2 hxy
    · exact hinj_N y.1 x.1 hlt x.2 hxy.symm
  let e : Fin N ≃ Fin N := Equiv.ofBijective A_fin
    ((Fintype.bijective_iff_injective_and_card A_fin).mpr ⟨hinj_fin, rfl⟩)
  have hcol : ∀ b : Fin N, ∀ d : ℕ, (e.symm b).1 + 1 + d ≤ N →
      ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + (e.symm b).1 + 1 + d)).val b o = (d : ℝ) ∧
      (∀ p : Fin M, p ≠ o →
        ((biasedProcess N M hM α β).stateAtStep u ω (k₀ + (e.symm b).1 + 1 + d)).val b p =
          -gammaParam M α * (d : ℝ)) := by
    intro b d; induction d with
    | zero =>
      intro _
      have hb_eq : ((biasedProcess N M hM α β).markAtStep u ω (k₀ + (e.symm b).1)).1 = b :=
        e.apply_symm_apply b
      have hz : ∀ q : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω
          (k₀ + (e.symm b).1 + 1)).val b q = 0 := fun q ↦ by
        rw [biased_stateAtStep_succ, biasOp_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hb_eq.symm h]
      exact ⟨by simpa using hz o, fun p _ ↦ by simpa using hz p⟩
    | succ d ih =>
      intro hd; obtain ⟨ih_o, ih_p⟩ := ih (by omega)
      have hne_b : ((biasedProcess N M hM α β).markAtStep u ω
          (k₀ + ((e.symm b).1 + 1 + d))).1 ≠ b := fun heqm ↦ by
        have h1 : A_fin ⟨(e.symm b).1 + 1 + d, by omega⟩ = A_fin (e.symm b) := by
          dsimp [A_fin]; exact heqm.trans (e.apply_symm_apply b).symm
        have hval := congrArg Fin.val (hinj_fin h1); dsimp at hval; omega
      have hop_d : ((biasedProcess N M hM α β).markAtStep u ω
          (k₀ + ((e.symm b).1 + 1 + d))).2 = o := hop_N ((e.symm b).1 + 1 + d) (by omega)
      refine ⟨?_, fun p hpo ↦ ?_⟩
      · rw [show k₀ + (e.symm b).1 + 1 + (d + 1) = (k₀ + ((e.symm b).1 + 1 + d)) + 1 by omega,
          biased_stateAtStep_succ, biasOp_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd hop_d.symm h,
          show k₀ + ((e.symm b).1 + 1 + d) = k₀ + (e.symm b).1 + 1 + d by omega, ih_o]
        push_cast; ring
      · have hp' : p ≠ ((biasedProcess N M hM α β).markAtStep u ω
            (k₀ + ((e.symm b).1 + 1 + d))).2 := fun hc ↦ hpo (hc.trans hop_d)
        rw [show k₀ + (e.symm b).1 + 1 + (d + 1) = (k₀ + ((e.symm b).1 + 1 + d)) + 1 by omega,
          biased_stateAtStep_succ, biasOp_eq_gamma α _ _ _ b p hne_b.symm hp',
          show k₀ + ((e.symm b).1 + 1 + d) = k₀ + (e.symm b).1 + 1 + d by omega, ih_p p hpo]
        push_cast; ring
  refine mem_biasedLadderSet_iff.mpr ⟨(mem_biasedConsensusSet_iff.mp hcons_N).1,
    ⟨e.symm.trans Fin.revPerm, fun b ↦ ?_⟩, fun b p hpo ↦ ?_⟩
  · have hb := (hcol b (N - 1 - (e.symm b).1) (by omega)).1
    rw [show k₀ + (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = k₀ + N by omega] at hb
    rw [hb]; simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have hltN : (e.symm b).1 < N := (e.symm b).2; congr 1; omega
  · obtain ⟨hb_o, hb_p⟩ := hcol b (N - 1 - (e.symm b).1) (by omega)
    rw [show k₀ + (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = k₀ + N by omega] at hb_o hb_p
    rw [hb_p p hpo, hb_o]

/-- Computable step horizon `C(α, M, N)` for Proposition 23. -/
noncomputable def biasedHorizon (M N : ℕ) (α : ℝ) : ℕ :=
  N + 1 + Nat.ceil (2 * (N : ℝ) / gammaParam M α) + N

theorem one_le_biasedHorizon (M N : ℕ) (α : ℝ) : 1 ≤ biasedHorizon M N α := by
  unfold biasedHorizon; omega

private theorem biased_offColMax_nearGreedy_step {N M : ℕ} [NeZero N] [NeZero M]
    {α : ℝ} (hγ : 0 < gammaParam M α) {v : Matrix (Fin N) (Fin M) ℝ} {o o' : Fin M} {a : Fin N}
    (hng : IsNearGreedyPair α v (a, o')) :
    offColMax (biasOp α a o' v) o' ≤ max 0 (offColMax v o - gammaParam M α / 2) := by
  refine (offColMax_le_iff (le_max_left _ _)).mpr fun b p hpo' ↦ ?_
  by_cases hba : b = a
  · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; exact le_max_left _ _
  · rw [biasOp_eq_gamma α a o' v b p hba hpo']
    have hle : v b p ≤ offColMax v o + gammaParam M α / 2 := by
      by_cases hoo' : o' = o
      · linarith [le_offColMax (b := b) v o (hoo' ▸ hpo')]
      · have hng' := isNearGreedyPair_iff.mp hng
        linarith [le_maxEntry v b p, le_offColMax (b := a) v o hoo']
    exact le_trans (by linarith) (le_max_right _ _)

/-- Proposition 23: `biasedHorizon M N α` consecutive near-greedy steps from any
`u ∈ S^α` land in `totalBiasedLadderSet N M α`. -/
theorem prop3_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α)
    {ω : JumpClockSpace (Fin N × Fin M)}
    (hω : ∀ j < biasedHorizon M N α, ω ∈ nearGreedyEvent hM α β u j) :
    ((biasedProcess N M hM α β).stateAtStep u ω (biasedHorizon M N α)).val ∈
      totalBiasedLadderSet N M α := by
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  let K : ℕ := Nat.ceil (2 * (N : ℝ) / gammaParam M α)
  have hhor : biasedHorizon M N α = (N + K) + 1 + N := by unfold biasedHorizon; dsimp [K]; omega
  have hmaxN : maxEntry ((biasedProcess N M hM α β).stateAtStep u ω N).val ≤ (N : ℝ) :=
    (prop2_2_maxEntry_lt hM hα0.le hα β u fun j hj ↦ hω j (by omega)).le.trans (by linarith)
  have hdrop : ∀ d : ℕ, d ≤ K →
      offColMax ((biasedProcess N M hM α β).stateAtStep u ω (N + d)).val
        ((biasedProcess N M hM α β).markAtStep u ω (N + d - 1)).2 ≤
        max 0 ((N : ℝ) - (d : ℝ) * (gammaParam M α / 2)) := by
    intro d; induction d with
    | zero =>
      intro _
      have h0 : 0 ≤ maxEntry ((biasedProcess N M hM α β).stateAtStep u ω N).val :=
        maxEntry_nonneg (biasedStateSpace_minRowNorm_eq_zero
          ((biasedProcess N M hM α β).stateAtStep u ω N).mem)
      refine (offColMax_le_maxEntry h0 _).trans (hmaxN.trans ?_)
      simp only [Nat.cast_zero, zero_mul, sub_zero, le_max_iff, le_refl, or_true]
    | succ d ih =>
      intro hd
      have hstep := biased_offColMax_nearGreedy_step hγ
        (o := ((biasedProcess N M hM α β).markAtStep u ω (N + d - 1)).2)
        (mem_nearGreedyEvent_iff.mp (hω (N + d) (by omega)))
      rw [← Nat.add_assoc, biased_stateAtStep_succ]; simp only [Nat.add_sub_cancel]
      have hih := ih (by omega)
      refine hstep.trans (max_le (le_max_left _ _) ?_)
      rcases max_cases (0 : ℝ) ((N : ℝ) - (d : ℝ) * (gammaParam M α / 2)) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hih; exact le_trans (by linarith) (le_max_left _ _)
      · rw [hm] at hih; refine le_trans ?_ (le_max_right _ _)
        push_cast; ring_nf at hih ⊢; linarith
  have hNK := hdrop K le_rfl
  have hK_ge : (N : ℝ) ≤ (K : ℝ) * (gammaParam M α / 2) := by
    have hceil : 2 * (N : ℝ) / gammaParam M α ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : 2 * (N : ℝ) ≤ (K : ℝ) * gammaParam M α := (div_le_iff₀ hγ).mp hceil
    linarith
  rw [max_eq_left (by linarith : (N : ℝ) - (K : ℝ) * (gammaParam M α / 2) ≤ 0)] at hNK
  let o₀ : Fin M := ((biasedProcess N M hM α β).markAtStep u ω (N + K - 1)).2
  have h_off0 : offColMax ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).val o₀ = 0 :=
    le_antisymm hNK (offColMax_nonneg _ _)
  have hcons_NK : ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).val ∈
      biasedConsensusSet N M α o₀ := by
    have hS := ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).mem
    refine mem_biasedConsensusSet_iff.mpr ⟨hS,
      fun h0 ↦ biasedStateSpace_zero_notin hN hM hα0.ne' (h0 ▸ hS), fun b ↦ ?_, fun b q hq ↦ ?_⟩
    · rcases mem_biasedStateSpace_iff.mp hS with ⟨c, _, _, hrow⟩
      have hMsub := m_sub_one_pos' hM
      have hsum_nn : 0 ≤ ∑ q : Fin M,
          ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).val b q := by
        rw [Finset.sum_congr rfl fun q _ ↦ hrow b q, sum_biasedRow hM α (c b)]; positivity
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun q ↦ ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).val b q) (mem_univ o₀)
      have hsum_neg : ∑ q ∈ Finset.univ.erase o₀,
          ((biasedProcess N M hM α β).stateAtStep u ω (N + K)).val b q ≤ 0 :=
        Finset.sum_nonpos fun q hq ↦
          (le_offColMax _ o₀ (Finset.ne_of_mem_erase hq)).trans_eq h_off0
      linarith
    · exact (le_offColMax _ o₀ hq).trans_eq h_off0
  have hcons_NK1 : ((biasedProcess N M hM α β).stateAtStep u ω (N + K + 1)).val ∈
      biasedConsensusSet N M α o₀ := by
    rw [biased_stateAtStep_succ]
    exact (biasedConsensus_nearGreedy_step hN hM hα0 hα hcons_NK
      (mem_nearGreedyEvent_iff.mp (hω (N + K) (by omega)))).2
  refine mem_totalBiasedLadderSet_iff.mpr ⟨o₀, ?_⟩
  rw [hhor]
  exact biasedConsensus_to_biasedLadder_nearGreedy hN hM hα0 hα β u ω (N + K + 1) o₀ hcons_NK1
    fun j hj ↦ hω (N + K + 1 + j) (by rw [hhor]; omega)

/-! ### Near-greedy step lower bound (`prop4_2`) and Bernoulli bound -/

/-- Proposition 24: for `0 ≤ β` and `α < 1 / (M - 1)`, the probability that the first
`m` steps of the biased process are near-greedy is at least `(zetaAlphaBeta N M α β) ^ m`. -/
theorem prop4_2 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) {β : ℝ} (hβ : 0 ≤ β)
    (u : BiasedState N M α) (m : ℕ) :
    ENNReal.ofReal (zetaAlphaBeta N M α β ^ m) ≤
      markJumpClockMeasure (Fin N × Fin M)
        (⋂ j ∈ Finset.range m, nearGreedyEvent hM α β u j) := by
  let P := biasedProcess N M hM α β
  rw [show (⋂ j ∈ Finset.range m, nearGreedyEvent hM α β u j) =
      {ω | ∀ j < m, IsNearGreedyPair α (P.stateAtStep u ω j).val (P.markAtStep u ω j)} by
    ext ω; simp [P]]
  refine MarkJumpProcess.markJumpClockMeasure_stepPred_geom P Set.univ
    (fun s i ↦ IsNearGreedyPair α s.val i) (zetaAlphaBeta_pos N M α β).le
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun s _ ↦ ?_) (Set.mem_univ u) m
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  obtain ⟨a₀, o₀, hao₀⟩ := exists_eq_maxEntry s.val
  have hstep_le : ∀ i : Fin N × Fin M, ¬ IsNearGreedyPair α s.val i →
      P.rate s i ≤ Real.exp (-(β / 2) * gammaParam M α) * P.rate s (a₀, o₀) := by
    intro ⟨b, q⟩ hnot
    have hval_le : s.val b q ≤ s.val a₀ o₀ - gammaParam M α / 2 := by
      have h1 : s.val b q ≤ maxEntry s.val - gammaParam M α / 2 :=
        not_lt.mp (fun h ↦ hnot (isNearGreedyPair_iff.mpr h))
      linarith
    simp only [P, biasedProcess_rate, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hval_le hβ
    linarith [show -(β / 2) * gammaParam M α + β * s.val a₀ o₀ =
      β * (s.val a₀ o₀ - gammaParam M α / 2) by ring]
  have hprob := stepProb_ge_of_witness P s (fun i ↦ IsNearGreedyPair α s.val i) (a₀, o₀)
    (isNearGreedyPair_of_isGreedyPair hγ (isGreedyPair_iff.mpr hao₀)) (Real.exp_pos _).le hstep_le
  have hzeta : zetaAlphaBeta N M α β = 1 / (1 + (Fintype.card (Fin N × Fin M) : ℝ) *
      Real.exp (-(β / 2) * gammaParam M α)) := by
    rw [zetaAlphaBeta_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hexp_ne : Real.exp ((β / 2) * gammaParam M α) ≠ 0 := (Real.exp_pos _).ne'
    have hneg : Real.exp (-(β / 2) * gammaParam M α) =
        (Real.exp ((β / 2) * gammaParam M α))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [hneg]; push_cast; field_simp [hexp_ne]
  rwa [← hzeta] at hprob

/-- As `β → +∞`, `zetaAlphaBeta N M α β → 1` whenever `α < 1 / (M - 1)`. -/
theorem zetaAlphaBeta_tendsto_one (N M : ℕ) {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) :
    Filter.Tendsto (zetaAlphaBeta N M α) Filter.atTop (nhds 1) := by
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hhalf : 0 < gammaParam M α / 2 := div_pos hγ two_pos
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp ((β / 2) * gammaParam M α))
      Filter.atTop Filter.atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    have heq : (fun β : ℝ ↦ (β / 2) * gammaParam M α) =
        fun β : ℝ ↦ β * (gammaParam M α / 2) := funext fun β ↦ by ring
    rw [heq]; exact Filter.Tendsto.atTop_mul_const hhalf Filter.tendsto_id
  have hden : Filter.Tendsto (fun β : ℝ ↦
      1 + ((M : ℝ) * (N : ℝ)) / Real.exp ((β / 2) * gammaParam M α))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hexp)
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr fun β ↦ ?_; dsimp; rw [zetaAlphaBeta_def]
  have hexp_ne : Real.exp ((β / 2) * gammaParam M α) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]

/-- Bernoulli lower bound for `(zetaAlphaBeta N M α β) ^ m`. -/
theorem bernoulli_zetaAlphaBeta (N M : ℕ) (α β : ℝ) (m : ℕ) :
    1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α) ≤
      zetaAlphaBeta N M α β ^ m := by
  let x : ℝ := (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α)
  have hx0 : 0 ≤ x := by positivity
  have hzeta : zetaAlphaBeta N M α β = 1 / (1 + x) := by
    rw [zetaAlphaBeta_def]
    have hexp_ne : Real.exp ((β / 2) * gammaParam M α) ≠ 0 := (Real.exp_pos _).ne'
    have hneg : Real.exp (-(β / 2) * gammaParam M α) =
        (Real.exp ((β / 2) * gammaParam M α))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    dsimp [x]; rw [hneg]; field_simp [hexp_ne]
  rw [hzeta]; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h1x : 1 - x ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
        simpa [sub_eq_add_neg, mul_comm] using one_add_mul_le_pow (a := -x) (by linarith) m
      calc 1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α) =
            1 - (m : ℝ) * x := by dsimp [x]; ring
        _ ≤ (1 - x) ^ m := hbern
        _ ≤ (1 / (1 + x)) ^ m := pow_le_pow_left₀ (by linarith) h1x m
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmx : 1 ≤ (m : ℝ) * x := by nlinarith
      have hpow0 : 0 ≤ (1 / (1 + x)) ^ m := by positivity
      have hle0 : 1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α) ≤ 0 := by
        have : (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(β / 2) * gammaParam M α) =
            (m : ℝ) * x := by dsimp [x]; ring
        linarith
      linarith

/-! ### Jump-rate lower bound (`rem:jumpratelowerboundalpha`) -/

/-- Row maximum bound in Remark 8: any nonzero expression-count
row `c` satisfies `max_p biasedRow α c p ≥ (M - 1) * α`. -/
theorem rem_jumpratelowerboundalpha_row {M : ℕ} [NeZero M] (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 1 / ((M : ℝ) - 1)) {c : Fin M → ℕ} (hc : 1 ≤ ∑ p : Fin M, c p) :
    ((M : ℝ) - 1) * α ≤ Finset.univ.sup' Finset.univ_nonempty (biasedRow α c) := by
  let n : ℕ := ∑ p : Fin M, c p
  let q : ℕ := (n - 1) / M
  let r0 : ℕ := (n - 1) % M
  let k : ℕ := q + 1
  let r : ℕ := r0 + 1
  have hM0 : 0 < M := by omega
  have hr0 : r0 < M := Nat.mod_lt (n - 1) hM0
  have hd : M * q + r0 = n - 1 := Nat.div_add_mod (n - 1) M
  have hn_eq : n = M * q + r0 + 1 := by omega
  have hex : ∃ p₀ : Fin M, k ≤ c p₀ := by
    by_contra hnone; push Not at hnone
    have hsum_le : n ≤ M * q := calc
      n = ∑ p : Fin M, c p := rfl
      _ ≤ ∑ _ : Fin M, q := Finset.sum_le_sum fun p _ ↦ Nat.le_of_lt_succ (hnone p)
      _ = M * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨p₀, hp₀⟩ := hex
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hMsub := m_sub_one_pos' hM
  have hn_real : (n : ℝ) = ((k : ℝ) - 1) * (M : ℝ) + (r : ℝ) := by
    rw [hn_eq]; dsimp [k, r]; push_cast; ring
  have hrow_ge : (k : ℝ) * (1 + gammaParam M α) - gammaParam M α * (n : ℝ) ≤
      biasedRow α c p₀ := by
    rw [biasedRow_apply]
    have hp₀_real : (k : ℝ) ≤ (c p₀ : ℝ) := by exact_mod_cast hp₀
    nlinarith
  have hid : (k : ℝ) * (1 + gammaParam M α) -
      gammaParam M α * (((k : ℝ) - 1) * (M : ℝ) + (r : ℝ)) =
      (k : ℝ) * ((M : ℝ) - 1) * α + gammaParam M α * ((M : ℝ) - (r : ℝ)) := by
    rw [gammaParam_def]; field_simp [hMsub.ne']; ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left 1 q
  have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr0
  have h1 : ((M : ℝ) - 1) * α ≤ (k : ℝ) * ((M : ℝ) - 1) * α := calc
    ((M : ℝ) - 1) * α = 1 * ((M : ℝ) - 1) * α := by ring
    _ ≤ (k : ℝ) * ((M : ℝ) - 1) * α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hMsub.le) hα0
  have h2 : 0 ≤ gammaParam M α * ((M : ℝ) - (r : ℝ)) := mul_nonneg hγ.le (sub_nonneg.mpr hrM)
  rw [hn_real, hid] at hrow_ge
  exact le_trans (by linarith) (hrow_ge.trans (Finset.le_sup' (biasedRow α c) (mem_univ p₀)))

/-- Sharpness witness for Remark 8: hearing each opinion once
gives constant row entries `(M - 1) * α`. -/
theorem rem_jumpratelowerboundalpha_row_sharp {M : ℕ} [NeZero M] (hM : 2 ≤ M) (α : ℝ) :
    (∀ p : Fin M, biasedRow α (fun _ : Fin M ↦ (1 : ℕ)) p = ((M : ℝ) - 1) * α) ∧
      Finset.univ.sup' Finset.univ_nonempty (biasedRow α (fun _ : Fin M ↦ (1 : ℕ))) =
        ((M : ℝ) - 1) * α := by
  have hMsub := m_sub_one_pos' hM
  have hrow : ∀ p : Fin M, biasedRow α (fun _ : Fin M ↦ (1 : ℕ)) p = ((M : ℝ) - 1) * α := by
    intro p; simp only [biasedRow_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.cast_one, one_mul, gammaParam_def]
    field_simp [hMsub.ne']; ring
  refine ⟨hrow, le_antisymm (Finset.sup'_le _ _ fun p _ ↦ (hrow p).le) ?_⟩
  have h := Finset.le_sup' (biasedRow α (fun _ : Fin M ↦ (1 : ℕ))) (mem_univ (0 : Fin M))
  rwa [hrow 0] at h

/-- Remark 8: every state `u ∈ S^α` has an entry at least
`(M - 1) * α` and total jump rate at least `M + exp(β * (M - 1) * α)`. -/
theorem rem_jumpratelowerboundalpha {N M : ℕ} [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β)
    (u : BiasedState N M α) :
    (∃ a o, ((M : ℝ) - 1) * α ≤ u.val a o) ∧
      (M : ℝ) + Real.exp (β * (((M : ℝ) - 1) * α)) ≤ (biasedProcess N M hM α β).totalRate u := by
  rcases mem_biasedStateSpace_iff.mp u.mem with ⟨c, hinj, ⟨a₀, ha₀⟩, hrow⟩
  have hz₀ : ∀ p : Fin M, u.val a₀ p = 0 := fun p ↦ by
    have hcp : ∀ q : Fin M, c a₀ q = 0 := fun q ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ q)).trans_eq ha₀)
    simp [hrow a₀ p, biasedRow_apply, hcp]
  let a₁ : Fin N := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have ha₁ : a₁ ≠ a₀ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [a₁] at hv; split_ifs at hv <;> omega
  have hc₁ : 1 ≤ ∑ p : Fin M, c a₁ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦
    ha₁ (hinj (hz.trans ha₀.symm)))
  have hsup := rem_jumpratelowerboundalpha_row hM hα0 hα hc₁
  obtain ⟨o₁, _, ho₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (biasedRow α (c a₁))
  have hu₁ : ((M : ℝ) - 1) * α ≤ u.val a₁ o₁ := by rw [hrow a₁ o₁, ← ho₁]; exact hsup
  refine ⟨⟨a₁, o₁, hu₁⟩, ?_⟩
  rw [biasedProcess_totalRate, Finset.sum_comm,
    ← Finset.add_sum_erase Finset.univ _ (mem_univ a₀)]
  have hrow0 : ∑ p : Fin M, Real.exp (β * u.val a₀ p) = (M : ℝ) := by simp [hz₀]
  have ha₁_mem : a₁ ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨ha₁, mem_univ a₁⟩
  have hrow1 : Real.exp (β * (((M : ℝ) - 1) * α)) ≤
      ∑ p : Fin M, Real.exp (β * u.val a₁ p) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu₁ hβ)).trans
      (Finset.single_le_sum (f := fun p ↦ Real.exp (β * u.val a₁ p))
        (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ o₁))
  have hrest : ∑ p : Fin M, Real.exp (β * u.val a₁ p) ≤
      ∑ a ∈ Finset.univ.erase a₀, ∑ p : Fin M, Real.exp (β * u.val a p) :=
    Finset.single_le_sum (f := fun a ↦ ∑ p : Fin M, Real.exp (β * u.val a p))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) ha₁_mem
  linarith

end Papers.arxiv_2607_19651
