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

public import Papers.arxiv_2607_19651.Process

import TauCeti.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Bias, State-Space Repair, and Phase Transition (`α < 0`)

This module formalizes the negative-bias phase-transition branch (`Theorem 4` Part 1) and its
supporting results from Section 3 and Section 5.4 of Penafiel and Laxa (`arXiv:2607.19651`):
non-invariance of the literal set `\mathcal{S}^\alpha` together with the repaired
Remark 1, almost-sure non-explosivity
(Theorem 16), finite-step entry into `B_N^\alpha`
(Proposition 17), positive probability of permanent single-actor fixation
(Proposition 18), and almost-sure eventual single-actor fixation
(Theorem 4, Part 1).

All proofs are established under the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### State-space repair and Remark 1 -/

/-- The literal communication-biased set `\mathcal{S}^\alpha` (Eq. (6)) is not
invariant under `biasOp` whenever `α ≠ 0`. -/
theorem literalBiasedStateSpace_not_invariant {α : ℝ} (hα : α ≠ 0) :
    ∃ u ∈ literalBiasedStateSpace 3 2 α,
      biasOp α 2 0 u ∉ literalBiasedStateSpace 3 2 α := by
  let c : Fin 3 → Fin 2 → ℕ := ![![0, 0], ![0, 0], ![3, 0]]
  let u : Matrix (Fin 3) (Fin 2) ℝ := fun a p ↦ biasedRow α (c a) p
  have hu_min : minRowNorm u = 0 := (minRowNorm_eq_zero_iff u).mpr
    ⟨0, fun p ↦ by fin_cases p <;> simp [u, c, biasedRow_apply]⟩
  rw [literalBiasedStateSpace_def]
  refine ⟨u, ⟨hu_min, ![0, 0, 3], c, by simp [Fin.sum_univ_three],
      fun a ↦ by fin_cases a <;> simp [c, Fin.sum_univ_two], fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨_, n', c', hsum_ge, hcsum, hrow⟩
  have hsum_eq : ∀ a : Fin 3, ∑ p : Fin 2, biasOp α 2 0 u a p = (n' a : ℝ) * α := fun a ↦ by
    rw [Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow (by omega : 2 ≤ 2), hcsum a]
    ring
  have hu0 : u 0 0 = 0 ∧ u 0 1 = 0 ∧ u 1 0 = 0 ∧ u 1 1 = 0 := by
    simp [u, c, biasedRow_apply]
  have hn0 : n' 0 = 1 := Nat.cast_injective (mul_right_cancel₀ hα <| by
    have hs := hsum_eq 0; rw [Fin.sum_univ_two, biasOp_apply, biasOp_apply] at hs
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hu0.1, hu0.2.1] at hs
    norm_num at hs; rw [Nat.cast_one, one_mul]; exact hs.symm)
  have hn1 : n' 1 = 1 := Nat.cast_injective (mul_right_cancel₀ hα <| by
    have hs := hsum_eq 1; rw [Fin.sum_univ_two, biasOp_apply, biasOp_apply] at hs
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hu0.2.2.1, hu0.2.2.2] at hs
    norm_num at hs; rw [Nat.cast_one, one_mul]; exact hs.symm)
  have hn2 : n' 2 = 0 := Nat.cast_injective (mul_right_cancel₀ hα <| by
    have hs := hsum_eq 2; rw [Fin.sum_univ_two, biasOp_apply, biasOp_apply] at hs
    simpa using hs.symm)
  rw [Fin.sum_univ_three, hn0, hn1, hn2] at hsum_ge; omega

/-- For `α = 0`, the zero matrix belongs to the repaired space `biasedStateSpace 3 2 0`. -/
theorem zero_mem_biasedStateSpace_zero :
    (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ biasedStateSpace 3 2 0 := by
  let c : Fin 3 → Fin 2 → ℕ := fun a _ ↦ a.1
  have hsum : ∀ a : Fin 3, ∑ p : Fin 2, c a p = 2 * a.1 := fun a ↦ by simp [c]
  refine mem_biasedStateSpace_iff.mpr ⟨c, fun a b hab ↦ ?_, ⟨0, by simp [hsum 0]⟩, fun a p ↦ ?_⟩
  · dsimp only at hab; rw [hsum a, hsum b] at hab; exact Fin.ext (by omega)
  · simp [biasedRow_apply, hsum a, c]; ring

/-- For `α = 0`, the zero matrix belongs to `literalBiasedStateSpace 3 2 0`. -/
theorem zero_mem_literalBiasedStateSpace_zero :
    (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ literalBiasedStateSpace 3 2 0 :=
  biasedStateSpace_subset_literal 0 zero_mem_biasedStateSpace_zero

/-- Properties of the repaired communication-biased state space `\mathcal{S}^\alpha`
(Remark 1). -/
theorem rem_Salphaproperties {N M : ℕ} [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M) (α : ℝ) :
    (∀ u ∈ biasedStateSpace N M α, ∀ a o, biasOp α a o u ∈ biasedStateSpace N M α) ∧
    (∀ u ∈ biasedStateSpace N M α, ∃ n : Fin N → ℕ,
      (∀ a, actorTrust a u = (n a : ℝ) * ((M : ℝ) - 1) * α) ∧
      (α ≠ 0 → ∀ a, rowNorm u a = 0 ↔ n a = 0)) ∧
    (∀ u ∈ biasedStateSpace N M α, ∀ a p,
      ∃ z₁ z₂ : ℤ, u a p = (z₁ : ℝ) + gammaParam M α * (z₂ : ℝ)) ∧
    (α ≠ 0 → (0 : Matrix (Fin N) (Fin M) ℝ) ∉ biasedStateSpace N M α) := by
  refine ⟨fun u hu a o ↦ biasOp_mem_biasedStateSpace hM α a o hu, ?_, ?_,
    fun hα ↦ biasedStateSpace_zero_notin hN hM hα⟩
  · intro u hu
    rcases mem_biasedStateSpace_iff.mp hu with ⟨c, _, _, hrow⟩
    have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hMne : (M : ℝ) - 1 ≠ 0 := by linarith
    refine ⟨fun a ↦ ∑ p : Fin M, c a p, fun a ↦ ?_, fun hα a ↦ ?_⟩
    · rw [actorTrust_apply, Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow hM α (c a)]
    · have htrust : ((∑ p : Fin M, c a p : ℕ) : ℝ) * (((M : ℝ) - 1) * α) =
          ∑ p : Fin M, u a p := by
        rw [Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow hM α (c a)]; ring
      refine ⟨fun hnorm ↦ ?_, fun hn0 ↦ (rowNorm_eq_zero_iff u a).mpr fun p ↦ ?_⟩
      · have hsum0 : ∑ p : Fin M, u a p = 0 :=
          Finset.sum_eq_zero fun p _ ↦ (rowNorm_eq_zero_iff u a).mp hnorm p
        exact Nat.cast_eq_zero.mp
          ((mul_eq_zero.mp (htrust.trans hsum0)).resolve_right (mul_ne_zero hMne hα))
      · have hcp : ∀ q : Fin M, c a q = 0 := fun q ↦
          Finset.sum_eq_zero_iff.mp hn0 q (mem_univ q)
        simp [hrow a p, biasedRow_apply, hcp]
  · intro u hu a p
    rcases mem_biasedStateSpace_iff.mp hu with ⟨c, _, _, hrow⟩
    exact ⟨(c a p : ℤ), (c a p : ℤ) - (∑ q : Fin M, c a q : ℕ),
      by rw [hrow a p, biasedRow_apply]; push_cast; ring⟩

/-! ### Trajectory bounds and Theorem 1_alpha -/

private lemma gammaParam_pos_of_neg {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α < 0) :
    0 < gammaParam M α := by
  rw [gammaParam_def]
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have : (0 : ℝ) < 1 / ((M : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  linarith

private lemma biasedState_actor_zero_after_step {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (m : ℕ) (o : Fin M) :
    ((biasedProcess N M hM α β).stateAtStep u ω (m + 1)).val
      ((biasedProcess N M hM α β).markAtStep u ω m).1 o = 0 := by
  simp [MarkJumpProcess.stateAtStep_succ, MarkJumpProcess.markAtStep_apply, biasOp_apply]

private lemma biasedState_step_row_le {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α β : ℝ} (hγ : 0 ≤ gammaParam M α) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (b : Fin N) (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hk : ∀ o : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω k).val b o ≤ R) :
    ∀ m ≥ k, ∀ o : Fin M,
      ((biasedProcess N M hM α β).stateAtStep u ω m).val b o ≤ R + ((m - k : ℕ) : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro o; simpa using hk o
  | succ m hm ih =>
    intro o
    rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
      biasedProcess_step, val_biasedStep, show m + 1 - k = m - k + 1 by omega,
      Nat.cast_add, Nat.cast_one]
    set m' := (biasedProcess N M hM α β).markAtStep u ω m
    by_cases hba : b = m'.1
    · simp only [biasOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hba h]; positivity
    · by_cases hoo : o = m'.2
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_left_iff.mpr fun h ↦ absurd hoo h]
        linarith [ih o]
      · rw [biasOp_eq_gamma α m'.1 m'.2 _ b o hba hoo]; linarith [ih o]

private lemma biasedProcess_block_entry_lt {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α β : ℝ} (hγ : 0 ≤ gammaParam M α) (u : BiasedState N M α)
    (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ∃ m ∈ Finset.Ico (k * N) ((k + 1) * N),
      ∀ o : Fin M, ((biasedProcess N M hM α β).stateAtStep u ω m).val
        ((biasedProcess N M hM α β).markAtStep u ω m).1 o < (N : ℝ) := by
  by_contra hnone; push Not at hnone
  have hm_ge : ∀ j : Fin N, ∃ o : Fin M, (N : ℝ) ≤
      ((biasedProcess N M hM α β).stateAtStep u ω (k * N + j.1)).val
        ((biasedProcess N M hM α β).markAtStep u ω (k * N + j.1)).1 o := fun j ↦
    hnone (k * N + j.1) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
      have := j.isLt; linarith [show (k + 1) * N = k * N + N by ring]⟩)
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff
    ((biasedProcess N M hM α β).stateAtStep u ω (k * N)).val).mp
    (biasedStateSpace_minRowNorm_eq_zero
      ((biasedProcess N M hM α β).stateAtStep u ω (k * N)).mem)
  let f : Fin (N + 1) → Fin N :=
    Fin.cases a₀ (fun j : Fin N ↦ ((biasedProcess N M hM α β).markAtStep u ω (k * N + j.1)).1)
  have hf_lt : ∀ i₁ i₂ : Fin (N + 1), i₁ < i₂ → f i₁ ≠ f i₂ := by
    intro i₁ i₂ hlt heq
    cases i₂ using Fin.cases with
    | zero => exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
    | succ j₂ =>
      obtain ⟨o, ho⟩ := hm_ge j₂
      cases i₁ using Fin.cases with
      | zero =>
        have hle := biasedState_step_row_le hM hγ u ω a₀ (k * N) le_rfl
          (fun p ↦ (ha₀ p).le) (k * N + j₂.1) (Nat.le_add_right _ _) o
        have hcast : ((k * N + j₂.1 - k * N : ℕ) : ℝ) < (N : ℝ) := by
          rw [Nat.add_sub_cancel_left]; exact_mod_cast j₂.isLt
        dsimp [f] at heq; rw [← heq] at ho; linarith
      | succ j₁ =>
        have hjlt : j₁.1 < j₂.1 := Nat.succ_lt_succ_iff.mp hlt
        have hz := biasedState_actor_zero_after_step hM α β u ω (k * N + j₁.1)
        have hle := biasedState_step_row_le hM hγ u ω
          ((biasedProcess N M hM α β).markAtStep u ω (k * N + j₁.1)).1 (k * N + j₁.1 + 1)
          le_rfl (fun p ↦ (hz p).le) (k * N + j₂.1) (by omega) o
        have hcast : ((k * N + j₂.1 - (k * N + j₁.1 + 1) : ℕ) : ℝ) < (N : ℝ) := by
          exact_mod_cast (by have := j₂.isLt; omega : k * N + j₂.1 - (k * N + j₁.1 + 1) < N)
        dsimp [f] at heq; rw [← heq] at ho; linarith
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hf_lt i₁ i₂ h heq
    · exact hf_lt i₂ i₁ h heq.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard; omega

/-- Non-explosivity for negative communication bias (Theorem 16): for `α < 0`
and `β ≥ 0`, the biased jump process has infinite explosion time almost surely. -/
theorem theorem_1_alpha {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 0) (hβ : 0 ≤ β) (u : BiasedState N M α) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (biasedProcess N M hM α β).explosionTime u ω = ⊤ := by
  have hγ : 0 ≤ gammaParam M α := (gammaParam_pos_of_neg hM hα).le
  refine MarkJumpProcess.ae_explosionTime_eq_top_of_block_rate_le (biasedProcess N M hM α β)
    (by omega : 1 ≤ N) (Real.exp_pos (β * N)) u fun ω _ k ↦ ?_
  obtain ⟨m, hm_mem, hm_lt⟩ := biasedProcess_block_entry_lt hM hγ u ω k
  refine ⟨m, hm_mem, ?_⟩
  simp only [biasedProcess_rate]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hm_lt ((biasedProcess N M hM α β).markAtStep u ω m).2).le hβ)

/-! ### Proposition 1_teo4: finite-step entry into `B_N^\alpha` -/

private lemma biasedProcess_greedy_mem_BNSet {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α β : ℝ} (hγ : 0 ≤ gammaParam M α) (u : BiasedState N M α)
    {ω : JumpClockSpace (Fin N × Fin M)}
    (hgreedy : ∀ j < N, IsGreedyPair ((biasedProcess N M hM α β).stateAtStep u ω j).val
      ((biasedProcess N M hM α β).markAtStep u ω j)) :
    ((biasedProcess N M hM α β).stateAtStep u ω N).val ∈ BNSet N M α := by
  refine mem_BNSet_iff.mpr
    ⟨((biasedProcess N M hM α β).stateAtStep u ω N).mem, maxEntry_le_iff.mpr fun a o ↦ ?_⟩
  let A : Fin N → Fin N := fun j ↦ ((biasedProcess N M hM α β).markAtStep u ω j.1).1
  by_cases hinj : Function.Injective A
  · obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj a
    have hz := biasedState_actor_zero_after_step hM α β u ω j.1
    have hle := biasedState_step_row_le hM hγ u ω (A j) (j.1 + 1) le_rfl
      (fun p ↦ (hz p).le) N j.isLt o
    rw [hj, zero_add] at hle; exact hle.trans (by exact_mod_cast Nat.sub_le N (j.1 + 1))
  · rw [Function.Injective] at hinj; push Not at hinj
    obtain ⟨i₁, i₂, heq, hne⟩ := hinj
    obtain ⟨j₁, j₂, hjlt, hAeq⟩ : ∃ j₁ j₂ : Fin N, j₁ < j₂ ∧ A j₁ = A j₂ := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i₁, i₂, h, heq⟩
      · exact ⟨i₂, i₁, h, heq.symm⟩
    have hz := biasedState_actor_zero_after_step hM α β u ω j₁.1
    set o₂ := ((biasedProcess N M hM α β).markAtStep u ω j₂.1).2
    have hle_j₂ := biasedState_step_row_le hM hγ u ω (A j₁) (j₁.1 + 1) le_rfl
      (fun p ↦ (hz p).le) j₂.1 hjlt o₂
    rw [hAeq, zero_add] at hle_j₂
    have hall_j₂ : ∀ p, ((biasedProcess N M hM α β).stateAtStep u ω j₂.1).val a p ≤
        ((j₂.1 - (j₁.1 + 1) : ℕ) : ℝ) := fun p ↦
      ((isGreedyPair_iff_forall_le.mp (hgreedy j₂.1 j₂.isLt)) a p).trans hle_j₂
    have hN_le := biasedState_step_row_le hM hγ u ω a j₂.1 (Nat.cast_nonneg _)
      hall_j₂ N j₂.isLt.le o
    exact hN_le.trans (by exact_mod_cast (by omega : j₂.1 - (j₁.1 + 1) + (N - j₂.1) ≤ N))

/-- Finite-step entry into `B_N^\alpha` (Proposition 17): starting from any
`u ∈ \mathcal{S}^\alpha`, the biased process hits `B_N^\alpha` at jump step `N` with probability
at least `(N * M)^{-N}`. -/
theorem prop1_teo4 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 0) (hβ : 0 ≤ β) (u : BiasedState N M α) :
    ENNReal.ofReal (((N : ℝ) * (M : ℝ)) ^ (-(N : ℤ))) ≤
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ((biasedProcess N M hM α β).stateAtStep u ω N).val ∈ BNSet N M α} := by
  let ζ : ℝ := ((N : ℝ) * (M : ℝ))⁻¹
  have hζ : 0 ≤ ζ := by positivity
  have hγ : 0 ≤ gammaParam M α := (gammaParam_pos_of_neg hM hα).le
  have hstep : ∀ s ∈ (Set.univ : Set (BiasedState N M α)), ENNReal.ofReal ζ ≤
      jumpClockStepMeasure (Fin N × Fin M)
        {w | IsGreedyPair s.val ((biasedProcess N M hM α β).stepMark s w)} := by
    intro s _
    obtain ⟨a₀, o₀, ha₀⟩ := exists_eq_maxEntry s.val
    let i₀ : Fin N × Fin M := (a₀, o₀)
    have htot_le : (biasedProcess N M hM α β).totalRate s ≤
        ((N : ℝ) * (M : ℝ)) * (biasedProcess N M hM α β).rate s i₀ := by
      rw [MarkJumpProcess.totalRate_apply]
      calc ∑ j : Fin N × Fin M, (biasedProcess N M hM α β).rate s j
          ≤ ∑ _ : Fin N × Fin M, (biasedProcess N M hM α β).rate s i₀ :=
            Finset.sum_le_sum fun j _ ↦ by
              simp only [biasedProcess_rate]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                ((le_maxEntry s.val j.1 j.2).trans_eq ha₀.symm) hβ)
        _ = ((N : ℝ) * (M : ℝ)) * (biasedProcess N M hM α β).rate s i₀ := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
    have hNM_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      positivity
    have hζ_le : ζ ≤
        (biasedProcess N M hM α β).rate s i₀ / (biasedProcess N M hM α β).totalRate s := by
      rw [le_div_iff₀ (MarkJumpProcess.totalRate_pos _ s)]
      calc ζ * (biasedProcess N M hM α β).totalRate s
          ≤ ζ * (((N : ℝ) * (M : ℝ)) * (biasedProcess N M hM α β).rate s i₀) :=
            mul_le_mul_of_nonneg_left htot_le hζ
        _ = (biasedProcess N M hM α β).rate s i₀ := by dsimp [ζ]; field_simp [hNM_pos.ne']
    have hsub : {w : (Fin N × Fin M) → ℝ | (biasedProcess N M hM α β).stepMark s w = i₀} ⊆
        {w | IsGreedyPair s.val ((biasedProcess N M hM α β).stepMark s w)} :=
      fun w hw ↦ by
        rw [Set.mem_ofPred_eq] at hw ⊢; rw [hw]; exact isGreedyPair_iff.mpr ha₀
    exact (ENNReal.ofReal_le_ofReal hζ_le).trans
      ((MarkJumpProcess.jumpClockStepMeasure_stepMark_eq _ s i₀).symm.trans_le
        (measure_mono hsub))
  have hgeom := MarkJumpProcess.markJumpClockMeasure_stepPred_geom
    (M := biasedProcess N M hM α β) Set.univ (fun s i ↦ IsGreedyPair s.val i)
    hζ (fun _ _ _ _ ↦ Set.mem_univ _) hstep (Set.mem_univ u) N
  have hpow : ζ ^ N = ((N : ℝ) * (M : ℝ)) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact (hpow ▸ hgeom).trans (measure_mono fun _ hω ↦
    biasedProcess_greedy_mem_BNSet hM hγ u hω)

/-! ### Proposition 2_teo4: positive probability of permanent single-actor fixation -/

private noncomputable def afterOpinionSeq {N M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (u : BiasedState N M α) (a₀ : Fin N) (m : ℕ) (o : Fin m → Fin M) : BiasedState N M α :=
  Fin.foldl m (fun s j ↦ biasedStep hM α (a₀, o j) s) u

private lemma stateAtStep_eq_afterOpinionSeq {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (u : BiasedState N M α) (ω : JumpClockSpace (Fin N × Fin M)) (a₀ : Fin N) :
    ∀ (m : ℕ) (o : Fin m → Fin M),
      (∀ j : Fin m, (biasedProcess N M hM α β).markAtStep u ω j.1 = (a₀, o j)) →
      (biasedProcess N M hM α β).stateAtStep u ω m = afterOpinionSeq hM α u a₀ m o
  | 0, _, _ => by simp [afterOpinionSeq]
  | m + 1, o, h => by
    rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply, biasedProcess_step,
      afterOpinionSeq, Fin.foldl_succ_last,
      stateAtStep_eq_afterOpinionSeq hM α β u ω a₀ m (fun j ↦ o j.castSucc)
        fun j ↦ h j.castSucc]
    have hm := h (Fin.last m); rw [Fin.val_last] at hm; rw [hm]; rfl

private lemma afterOpinionSeq_row_a0 {N M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (u : BiasedState N M α) (a₀ : Fin N) (ha₀ : ∀ p : Fin M, u.val a₀ p = 0) :
    ∀ (m : ℕ) (o : Fin m → Fin M) (p : Fin M), (afterOpinionSeq hM α u a₀ m o).val a₀ p = 0
  | 0, _, p => by simpa [afterOpinionSeq] using ha₀ p
  | m + 1, _, _ => by
    rw [afterOpinionSeq, Fin.foldl_succ_last, val_biasedStep, biasOp_apply]; simp

private lemma afterOpinionSeq_entry_other {N M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (u : BiasedState N M α) (a₀ : Fin N) (b : Fin N) (hb : b ≠ a₀) (p : Fin M) :
    ∀ (m : ℕ) (o : Fin m → Fin M),
      (afterOpinionSeq hM α u a₀ m o).val b p =
        u.val b p + ∑ k : Fin m, (if o k = p then (1 : ℝ) else -gammaParam M α)
  | 0, _ => by simp [afterOpinionSeq]
  | m + 1, o => by
    have ih := afterOpinionSeq_entry_other hM α u a₀ b hb p m (fun j ↦ o j.castSucc)
    rw [afterOpinionSeq, Fin.foldl_succ_last, val_biasedStep]
    by_cases hp : p = o (Fin.last m)
    · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        ite_eq_left_iff.mpr fun h ↦ absurd hp h, Fin.sum_univ_castSucc]
      rw [← afterOpinionSeq, ih]; simp [hp.symm]; ring
    · rw [biasOp_eq_gamma α a₀ (o (Fin.last m)) _ b p hb hp]
      change (afterOpinionSeq hM α u a₀ m (fun j ↦ o j.castSucc)).val b p - gammaParam M α = _
      rw [ih, Fin.sum_univ_castSucc]; simp [Ne.symm hp]; ring

private noncomputable def lambdaTerm (N M : ℕ) (α β : ℝ) (m : ℕ) (o : Fin m → Fin M) : ℝ :=
  ((N : ℝ) - 1) * ∑ p : Fin M,
    Real.exp (β * ((N : ℝ) + ∑ k : Fin m, if o k = p then (1 : ℝ) else -gammaParam M α))

private lemma lambdaTerm_nonneg {N M : ℕ} (hN : 1 ≤ N) (α β : ℝ) (m : ℕ) (o : Fin m → Fin M) :
    0 ≤ lambdaTerm N M α β m o :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN))
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma biasedProcess_stepMark_afterOpinionSeq_ge {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 1 ≤ N) (hM : 2 ≤ M) {α β : ℝ} (hβ : 0 < β) (u : BiasedState N M α)
    (hu : u.val ∈ BNSet N M α) (a₀ : Fin N) (ha₀ : ∀ p : Fin M, u.val a₀ p = 0)
    (m : ℕ) (o : Fin m → Fin M) (q : Fin M) :
    ENNReal.ofReal (1 / ((M : ℝ) + lambdaTerm N M α β m o)) ≤
      jumpClockStepMeasure (Fin N × Fin M)
        {w | (biasedProcess N M hM α β).stepMark
          (afterOpinionSeq hM α u a₀ m o) w = (a₀, q)} := by
  have huN : ∀ b p, u.val b p ≤ (N : ℝ) := fun b p ↦
    (le_maxEntry u.val b p).trans (mem_BNSet_iff.mp hu).2
  have htot_le : (biasedProcess N M hM α β).totalRate (afterOpinionSeq hM α u a₀ m o) ≤
      (M : ℝ) + lambdaTerm N M α β m o := by
    rw [biasedProcess_totalRate, Finset.sum_comm,
      ← Finset.add_sum_erase Finset.univ _ (mem_univ a₀)]
    have hrow0 : ∑ p : Fin M, Real.exp (β * (afterOpinionSeq hM α u a₀ m o).val a₀ p) = (M : ℝ) :=
      by simp [afterOpinionSeq_row_a0 hM α u a₀ ha₀ m o]
    have hother : ∑ b ∈ Finset.univ.erase a₀,
        ∑ p : Fin M, Real.exp (β * (afterOpinionSeq hM α u a₀ m o).val b p) ≤
        lambdaTerm N M α β m o := by
      calc ∑ b ∈ Finset.univ.erase a₀,
            ∑ p : Fin M, Real.exp (β * (afterOpinionSeq hM α u a₀ m o).val b p)
          ≤ ∑ _ ∈ Finset.univ.erase a₀, ∑ p : Fin M, Real.exp (β * ((N : ℝ) +
              ∑ k : Fin m, if o k = p then (1 : ℝ) else -gammaParam M α)) := by
            refine Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun p _ ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ.le)
            rw [afterOpinionSeq_entry_other hM α u a₀ b (Finset.ne_of_mem_erase hb) p m o]
            linarith [huN b p]
        _ = lambdaTerm N M α β m o := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one, lambdaTerm]
    rw [hrow0]; linarith
  rw [MarkJumpProcess.jumpClockStepMeasure_stepMark_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [biasedProcess_rate, afterOpinionSeq_row_a0 hM α u a₀ ha₀ m o q, mul_zero,
    Real.exp_zero]
  exact one_div_le_one_div_of_le (MarkJumpProcess.totalRate_pos _ _) htot_le

private def actorOpinionCyl {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (α β : ℝ)
    (u : BiasedState N M α) (a₀ : Fin N) (n : ℕ) (o : Fin n → Fin M) :
    Set (JumpClockSpace (Fin N × Fin M)) :=
  {ω | ∀ j : Fin n, (biasedProcess N M hM α β).markAtStep u ω j.1 = (a₀, o j)}

private lemma isPrefixMeasurableSet_actorOpinionCyl {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (u : BiasedState N M α) (a₀ : Fin N) (n : ℕ) (o : Fin n → Fin M) :
    IsPrefixMeasurableSet n (actorOpinionCyl hM α β u a₀ n o) := by
  rw [show actorOpinionCyl hM α β u a₀ n o = ⋂ j ∈ (Finset.univ : Finset (Fin n)),
      {ω | (biasedProcess N M hM α β).markAtStep u ω j.1 = (a₀, o j)} by
    ext ω; simp [actorOpinionCyl]]
  exact isPrefixMeasurableSet_biInter _ fun j _ ↦
    ((biasedProcess N M hM α β).isPrefixMeasurableSet_step_mark_pred u j.1
      (fun _ i ↦ i = (a₀, o j))).mono_le j.isLt

private lemma markJumpClockMeasure_actorOpinionCyl_ge {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 1 ≤ N) (hM : 2 ≤ M) {α β : ℝ} (hβ : 0 < β) (u : BiasedState N M α)
    (hu : u.val ∈ BNSet N M α) (a₀ : Fin N) (ha₀ : ∀ p : Fin M, u.val a₀ p = 0) :
    ∀ (n : ℕ) (o : Fin n → Fin M),
      ENNReal.ofReal (∏ m : Fin n, 1 / ((M : ℝ) +
        lambdaTerm N M α β m.1 (fun k : Fin m.1 ↦ o ⟨k.1, k.2.trans m.2⟩))) ≤
      markJumpClockMeasure (Fin N × Fin M) (actorOpinionCyl hM α β u a₀ n o)
  | 0, _ => by simp [actorOpinionCyl]
  | n + 1, o => by
    let oPre : Fin n → Fin M := fun j ↦ o j.castSucc
    let q : Fin M := o (Fin.last n)
    let s : BiasedState N M α := afterOpinionSeq hM α u a₀ n oPre
    let B : Set (JumpClockSpace (Fin N × Fin M)) :=
      {ω' | (biasedProcess N M hM α β).stepMark s (ω' 0) = (a₀, q)}
    have hsplit : actorOpinionCyl hM α β u a₀ (n + 1) o =
        actorOpinionCyl hM α β u a₀ n oPre ∩ shiftJumpClock n ⁻¹' B := by
      ext ω
      simp only [actorOpinionCyl, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, B]
      refine ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, ?_⟩, fun ⟨hpre, hstep⟩ j ↦ ?_⟩
      · have hst := stateAtStep_eq_afterOpinionSeq hM α β u ω a₀ n oPre fun j ↦ h j.castSucc
        have hmn := h (Fin.last n)
        rw [Fin.val_last, MarkJumpProcess.markAtStep_apply, hst] at hmn
        simpa [shiftJumpClock_apply, q] using hmn
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hj | hj
        · exact hpre ⟨j.1, hj⟩
        · have hj_last : j = Fin.last n := Fin.ext hj
          have hst := stateAtStep_eq_afterOpinionSeq hM α β u ω a₀ n oPre hpre
          rw [hj_last, Fin.val_last, MarkJumpProcess.markAtStep_apply, hst]
          simpa [shiftJumpClock_apply, q] using hstep
    have hB_meas : MeasurableSet B :=
      ((biasedProcess N M hM α β).measurableSet_stepMark_eq s (a₀, q)).preimage
        (measurable_pi_apply 0)
    have hB_eq : markJumpClockMeasure (Fin N × Fin M) B =
        jumpClockStepMeasure (Fin N × Fin M)
          {w | (biasedProcess N M hM α β).stepMark s w = (a₀, q)} := by
      rw [← (hasLaw_eval_markJumpClockMeasure (ι := Fin N × Fin M) 0).map_eq,
        Measure.map_apply (measurable_pi_apply 0)
          ((biasedProcess N M hM α β).measurableSet_stepMark_eq s (a₀, q))]; rfl
    rw [hsplit, markJumpClockMeasure_inter_preimage_shiftJumpClock
      (isPrefixMeasurableSet_actorOpinionCyl hM α β u a₀ n oPre) hB_meas, hB_eq]
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun m _ ↦ div_nonneg zero_le_one (by
      have := lambdaTerm_nonneg hN α β m.1
        (fun k : Fin m.1 ↦ o ⟨k.1, k.2.trans (Nat.lt_succ_of_lt m.2)⟩)
      linarith))]
    exact mul_le_mul' (markJumpClockMeasure_actorOpinionCyl_ge hN hM hβ u hu a₀ ha₀ n oPre)
      (biasedProcess_stepMark_afterOpinionSeq_ge hN hM hβ u hu a₀ ha₀ n oPre q)

private lemma inv_add_ge_inv_mul_exp_neg {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    (M : ℝ)⁻¹ * Real.exp (-x) ≤ 1 / ((M : ℝ) + x) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by positivity
  have hinv : Real.exp (-(x / (M : ℝ))) ≤ (1 + x / (M : ℝ))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (x / M)])
  have hpos : (M : ℝ) + x ≠ 0 := by linarith
  exact (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg (div_le_self hx hM1))).trans hinv) (by positivity)).trans_eq
    (by field_simp [hM0.ne', hpos])

private noncomputable def unifOpinionStep (M : ℕ) : Measure (Fin M) :=
  (M : ℝ≥0∞)⁻¹ • Measure.sum fun p : Fin M ↦ Measure.dirac p

private noncomputable def unifOpinionMeasure (M : ℕ) : Measure (ℕ → Fin M) :=
  Measure.infinitePi fun _ : ℕ ↦ unifOpinionStep M

private lemma unifOpinionStep_singleton {M : ℕ} [NeZero M] (q : Fin M) :
    unifOpinionStep M {q} = ENNReal.ofReal (M : ℝ)⁻¹ := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [unifOpinionStep, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_fintype, show ∑ p : Fin M, Measure.dirac p ({q} : Set (Fin M)) = 1 by
      simp [Measure.dirac_apply'], mul_one, ENNReal.ofReal_inv_of_pos hMpos, ENNReal.ofReal_natCast]

private lemma isProbabilityMeasure_unifOpinionStep {M : ℕ} [NeZero M] :
    IsProbabilityMeasure (unifOpinionStep M) := ⟨by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [unifOpinionStep, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp [ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)]⟩

private def sllnGoodEvent (M : ℕ) (ε : ℝ) (k : ℕ) : Set (ℕ → Fin M) :=
  {V | ∀ n ≥ k, ∀ p : Fin M,
    ((M : ℝ)⁻¹ - ε) * (n : ℝ) ≤ (∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0) ∧
    (∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0) ≤ ((M : ℝ)⁻¹ + ε) * (n : ℝ)}

private lemma measurableSet_sllnGoodEvent (M : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSet (sllnGoodEvent M ε k) := by
  rw [show sllnGoodEvent M ε k = ⋂ n : ℕ, ⋂ (_ : k ≤ n), ⋂ p : Fin M,
      {V : ℕ → Fin M | ((M : ℝ)⁻¹ - ε) * (n : ℝ) ≤
        (∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0)} ∩
      {V : ℕ → Fin M | (∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0) ≤
        ((M : ℝ)⁻¹ + ε) * (n : ℝ)} by ext; simp [sllnGoodEvent]]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun p ↦ ?_
  have hm : Measurable (fun V : ℕ → Fin M ↦
      ∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0) :=
    Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma exists_pos_measure_sllnGoodEvent {M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ 1, 0 < unifOpinionMeasure M (sllnGoodEvent M ε k) := by
  have : IsProbabilityMeasure (unifOpinionStep M) := isProbabilityMeasure_unifOpinionStep
  have : IsProbabilityMeasure (unifOpinionMeasure M) := by rw [unifOpinionMeasure]; infer_instance
  let indOp : Fin M → Fin M → ℝ := fun p q ↦ if q = p then 1 else 0
  have hint_eq : ∀ p : Fin M, ∫ q, indOp p q ∂(unifOpinionStep M) = (M : ℝ)⁻¹ := fun p ↦ by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    simp [Measure.real, unifOpinionStep_singleton,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹), indOp]
  have hae_all : ∀ᵐ V ∂unifOpinionMeasure M, ∀ p : Fin M,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, indOp p (V i)) atTop
        (𝓝 ((M : ℝ)⁻¹)) := by
    rw [ae_all_iff]; intro p
    simpa [hint_eq p, unifOpinionMeasure] using TauCeti.Probability.strong_law_ae_infinitePi
      (unifOpinionStep M) (Integrable.of_finite (f := indOp p) (μ := unifOpinionStep M))
  have hae_mem : ∀ᵐ V ∂unifOpinionMeasure M, V ∈ ⋃ k : ℕ, sllnGoodEvent M ε (k + 1) := by
    filter_upwards [hae_all] with V hV
    choose kp hkp using fun p ↦ Metric.tendsto_atTop.mp (hV p) ε hε
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup kp, fun n hn p ↦ ?_⟩
    have hdist := hkp p n ((Finset.le_sup (mem_univ p)).trans (Nat.le_of_succ_le hn))
    rw [Real.dist_eq, abs_lt, smul_eq_mul] at hdist
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hinv : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, indOp p (V i)) * (n : ℝ) =
        ∑ i ∈ Finset.range n, if V i = p then (1 : ℝ) else 0 := by
      field_simp [hn_pos.ne']; rfl
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hdist.1.le hn_pos.le],
      by linarith [mul_le_mul_of_nonneg_right hdist.2.le hn_pos.le]⟩
  by_contra hnone; push Not at hnone
  have hnull : unifOpinionMeasure M (⋃ k : ℕ, sllnGoodEvent M ε (k + 1)) = 0 :=
    measure_iUnion_null fun k ↦ le_antisymm (hnone (k + 1) (by omega)) bot_le
  have hcompl : unifOpinionMeasure M (⋃ k : ℕ, sllnGoodEvent M ε (k + 1))ᶜ = 0 :=
    ae_iff.mp hae_mem
  have h1 : unifOpinionMeasure M (⋃ k : ℕ, sllnGoodEvent M ε (k + 1)) = 1 := by
    rw [← compl_compl (⋃ k : ℕ, sllnGoodEvent M ε (k + 1)), measure_compl
      (MeasurableSet.iUnion fun k ↦ measurableSet_sllnGoodEvent M ε (k + 1)).compl
      (measure_ne_top _ _), hcompl, measure_univ, tsub_zero]
  exact zero_ne_one (hnull.symm.trans h1)

private lemma unifOpinionMeasure_cyl {M : ℕ} [NeZero M] (n : ℕ) (o : Fin n → Fin M) :
    unifOpinionMeasure M {V : ℕ → Fin M | ∀ j : Fin n, V j.1 = o j} =
      ENNReal.ofReal ((M : ℝ)⁻¹ ^ n) := by
  have : IsProbabilityMeasure (unifOpinionStep M) := isProbabilityMeasure_unifOpinionStep
  let t : ℕ → Set (Fin M) := fun i ↦ if h : i < n then {o ⟨i, h⟩} else Set.univ
  have hpi : {V : ℕ → Fin M | ∀ j : Fin n, V j.1 = o j} = Set.pi (Finset.range n : Set ℕ) t := by
    ext V; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h j ↦ by simpa [j.isLt] using h j.1 j.isLt⟩
  rw [hpi, unifOpinionMeasure, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    Finset.prod_congr rfl fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [show t i = {o ⟨i, hi_lt⟩} by dsimp only [t]; split_ifs; rfl]
      exact unifOpinionStep_singleton _,
    Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (by positivity)]

private noncomputable def epsChoice (M : ℕ) (α : ℝ) : ℝ :=
  min (1 / (2 * (M : ℝ))) ((-α) / (8 * (M : ℝ)))

private noncomputable def cAlphaEps (M : ℕ) (α : ℝ) : ℝ :=
  -(2 * epsChoice M α + α * ((M : ℝ) - 1) * (1 / (M : ℝ) - epsChoice M α))

private lemma cAlphaEps_pos {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α < 0) : 0 < cAlphaEps M α := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hsub : 1 / (2 * (M : ℝ)) ≤ 1 / (M : ℝ) - epsChoice M α := by
    have : epsChoice M α ≤ 1 / (2 * (M : ℝ)) := min_le_left _ _
    have : 1 / (M : ℝ) - 1 / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by field_simp; ring
    linarith
  have hprod1 := (one_mul _).symm.trans_le (mul_le_mul (by linarith : (1 : ℝ) ≤ M - 1) hsub
    (by positivity) (by linarith))
  have hprod2 : α * ((M : ℝ) - 1) * (1 / (M : ℝ) - epsChoice M α) ≤ α / (2 * (M : ℝ)) := by
    linarith [mul_le_mul_of_nonpos_left hprod1 hα.le,
      show α * (1 / (2 * (M : ℝ))) = α / (2 * (M : ℝ)) by ring]
  have : epsChoice M α ≤ (-α) / (8 * (M : ℝ)) := min_le_right _ _
  have : α / (4 * (M : ℝ)) < 0 := div_neg_of_neg_of_pos hα (by positivity)
  rw [cAlphaEps]; linarith [show 2 * ((-α) / (8 * (M : ℝ))) = (-α) / (4 * (M : ℝ)) by ring,
    show (-α) / (4 * (M : ℝ)) + α / (2 * (M : ℝ)) = α / (4 * (M : ℝ)) by ring]

private lemma sllnGoodEvent_sum_lambda_le {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ V ∈ sllnGoodEvent M (epsChoice M α) k, ∀ n : ℕ,
      ∑ m ∈ Finset.range n, lambdaTerm N M α β m (fun j : Fin m ↦ V j.1) ≤ L := by
  let ε := epsChoice M α; let c_αε := cAlphaEps M α
  have hc_pos : 0 < c_αε := cAlphaEps_pos hM hα
  have hM_pos : (0 : ℝ) < M := by positivity
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  let r : ℝ := Real.exp (-β * c_αε)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let A : ℝ := ((N : ℝ) - 1) * (M : ℝ) * Real.exp (β * (N : ℝ))
  let L : ℝ := (k : ℝ) * (((N : ℝ) - 1) * (M : ℝ) * Real.exp (β * ((N : ℝ) + (k : ℝ)))) +
    A * (1 - r)⁻¹
  refine ⟨L, by have := sub_pos.mpr hr_lt; positivity, fun V hV n ↦ ?_⟩
  have hγ_pos : 0 < gammaParam M α := gammaParam_pos_of_neg hM hα
  have hpre_bound : ∀ m < k, lambdaTerm N M α β m (fun j : Fin m ↦ V j.1) ≤
      ((N : ℝ) - 1) * (M : ℝ) * Real.exp (β * ((N : ℝ) + (k : ℝ))) := fun m hm ↦ by
    have hsum_le : ∀ p : Fin M,
        ∑ j : Fin m, (if V j.1 = p then (1 : ℝ) else -gammaParam M α) ≤ (k : ℝ) := fun p ↦
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> linarith).trans
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]; exact_mod_cast hm.le)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (β * ((N : ℝ) + (k : ℝ)))) fun p _ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [hsum_le p]) hβ.le)) hN1).trans_eq
      (by simp [Finset.sum_const, Fintype.card_fin]; ring)
  have htail_bound : ∀ m ≥ k,
      lambdaTerm N M α β m (fun j : Fin m ↦ V j.1) ≤ A * r ^ m := fun m hm ↦ by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (β * (N : ℝ)) * r ^ m) fun p _ ↦ ?_) hN1).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, A]; ring)
    let S : Fin M → ℝ := fun q ↦ ∑ i ∈ Finset.range m, if V i = q then (1 : ℝ) else 0
    have hid : ∑ j : Fin m, (if V j.1 = p then (1 : ℝ) else -gammaParam M α) =
        S p - gammaParam M α * ∑ q ∈ Finset.univ.erase p, S q := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if V j = p then (1 : ℝ) else -gammaParam M α)]
      dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hip : V i = p <;> simp [hip]
    have hSq : ((M : ℝ) - 1) * (((M : ℝ)⁻¹ - ε) * (m : ℝ)) ≤
        ∑ q ∈ Finset.univ.erase p, S q := le_trans (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ p), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one])
      (Finset.sum_le_sum fun q _ ↦ (hV m hm q).1)
    have hlin : S p - gammaParam M α * ∑ q ∈ Finset.univ.erase p, S q ≤ -c_αε * (m : ℝ) := by
      refine (sub_le_sub (hV m hm p).2 (mul_le_mul_of_nonneg_left hSq hγ_pos.le)).trans_eq ?_
      have hMne : (M : ℝ) - 1 ≠ 0 := by linarith
      rw [show c_αε = cAlphaEps M α from rfl, cAlphaEps, gammaParam_def]
      dsimp only [ε]; field_simp [hM_pos.ne', hMne]; ring
    exact (Real.exp_le_exp (y := β * ((N : ℝ) + -c_αε * (m : ℝ))).mpr
      (mul_le_mul_of_nonneg_left (by linarith [hid, hlin]) hβ.le)).trans_eq
      (by rw [show r = Real.exp (-β * c_αε) from rfl, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hgeom : ∑ m ∈ Finset.range n, r ^ m ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
      have : r - 1 ≠ 0 := by linarith
      field_simp [h1r.ne']; ring, div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
    linarith [pow_nonneg hr_pos.le n]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range k ∪ Finset.Ico k n)
    (fun m hm ↦ (lt_or_ge m k).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_range.mpr h))
      fun h ↦ Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hm⟩))
    fun m _ _ ↦ lambdaTerm_nonneg hN α β m _).trans ?_
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦
    Nat.not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_range.mp h1))]
  refine (add_le_add (Finset.sum_le_sum fun m hm ↦ hpre_bound m (Finset.mem_range.mp hm))
    (Finset.sum_le_sum fun m hm ↦ htail_bound m (Finset.mem_Ico.mp hm).1)).trans ?_
  refine add_le_add (by simp [Finset.sum_const, nsmul_eq_mul]) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
    fun _ _ _ ↦ pow_nonneg hr_pos.le _).trans hgeom) (by positivity)

/-- Positive probability of permanent single-actor fixation from `B_N^\alpha`
(Proposition 18). -/
theorem prop2_teo4 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : BiasedState N M α, u.val ∈ BNSet N M α →
      ENNReal.ofReal c ≤ markJumpClockMeasure (Fin N × Fin M)
        {ω | ∀ j : ℕ, ((biasedProcess N M hM α β).markAtStep u ω j).1 =
          ((biasedProcess N M hM α β).markAtStep u ω 0).1} := by
  have hN1 : 1 ≤ N := by omega
  have hε0 : 0 < epsChoice M α := lt_min (by positivity)
    (div_pos (neg_pos.mpr hα) (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))))
  obtain ⟨k, _, hk_pos⟩ := exists_pos_measure_sllnGoodEvent (M := M) hε0
  obtain ⟨L, _, hL_bound⟩ := sllnGoodEvent_sum_lambda_le hN1 hM hα hβ k
  have : IsProbabilityMeasure (unifOpinionStep M) := isProbabilityMeasure_unifOpinionStep
  have : IsProbabilityMeasure (unifOpinionMeasure M) := by rw [unifOpinionMeasure]; infer_instance
  have hk_ne_top : unifOpinionMeasure M (sllnGoodEvent M (epsChoice M α) k) ≠ ⊤ :=
    measure_ne_top _ _
  let pE : ℝ := (unifOpinionMeasure M).real (sllnGoodEvent M (epsChoice M α) k)
  let c : ℝ := Real.exp (-L) * pE
  refine ⟨c, mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hk_pos.ne' hk_ne_top), fun u hu ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff u.val).mp
    (biasedStateSpace_minRowNorm_eq_zero u.mem)
  let E : ℕ → Set (JumpClockSpace (Fin N × Fin M)) := fun n ↦
    {ω | ∀ j < n, ((biasedProcess N M hM α β).markAtStep u ω j).1 = a₀}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    rw [show E n = ⋂ j ∈ Finset.range n,
        {ω | ((biasedProcess N M hM α β).markAtStep u ω j).1 = a₀} by ext; simp [E]]
    exact Finset.measurableSet_biInter (Finset.range n) fun j _ ↦
      ((biasedProcess N M hM α β).isPrefixMeasurableSet_step_mark_pred u j
        (fun _ i ↦ i.1 = a₀)).measurableSet
  have hfinite_bound : ∀ n : ℕ, ENNReal.ofReal c ≤ markJumpClockMeasure (Fin N × Fin M) (E n) :=
    fun n ↦ by
      let Cyl : (Fin n → Fin M) → Set (ℕ → Fin M) := fun o ↦ {V | ∀ j : Fin n, V j.1 = o j}
      have hCyl_meas : ∀ o, MeasurableSet (Cyl o) := fun o ↦ by
        rw [show Cyl o = ⋂ j : Fin n, {V : ℕ → Fin M | V j.1 = o j} by ext; simp [Cyl]]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const
      have hdisj_unif : ((Finset.univ : Finset (Fin n → Fin M)) :
          Set (Fin n → Fin M)).PairwiseDisjoint
            (fun o ↦ sllnGoodEvent M (epsChoice M α) k ∩ Cyl o) := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun j ↦ (h1.2 j).symm.trans (h2.2 j))
      have hc_eq : ENNReal.ofReal c = ∑ o : Fin n → Fin M, ENNReal.ofReal (Real.exp (-L)) *
          unifOpinionMeasure M (sllnGoodEvent M (epsChoice M α) k ∩ Cyl o) := by
        have hpart : sllnGoodEvent M (epsChoice M α) k =
            ⋃ o ∈ (Finset.univ : Finset (Fin n → Fin M)),
              (sllnGoodEvent M (epsChoice M α) k ∩ Cyl o) := by
          ext V; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
            exists_true_left, Cyl]
          exact ⟨fun h ↦ ⟨fun j ↦ V j.1, h, fun _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
        rw [← Finset.mul_sum, ← measure_biUnion_finset hdisj_unif
          fun o _ ↦ (measurableSet_sllnGoodEvent M _ k).inter (hCyl_meas o),
          ← hpart, ← ENNReal.ofReal_toReal hk_ne_top, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        dsimp only [c, pE]; rw [Measure.real]
      have hterm : ∀ o : Fin n → Fin M,
          ENNReal.ofReal (Real.exp (-L)) *
              unifOpinionMeasure M (sllnGoodEvent M (epsChoice M α) k ∩ Cyl o) ≤
            markJumpClockMeasure (Fin N × Fin M) (actorOpinionCyl hM α β u a₀ n o) := by
        intro o
        by_cases hne : (sllnGoodEvent M (epsChoice M α) k ∩ Cyl o).Nonempty
        · obtain ⟨V, hVgood, hVcyl⟩ := hne
          have hsum_le : ∑ m : Fin n, lambdaTerm N M α β m.1
              (fun k : Fin m.1 ↦ o ⟨k.1, k.2.trans m.2⟩) ≤ L := by
            rw [show ∑ m : Fin n, lambdaTerm N M α β m.1
                  (fun k : Fin m.1 ↦ o ⟨k.1, k.2.trans m.2⟩) =
                ∑ m ∈ Finset.range n, lambdaTerm N M α β m (fun j : Fin m ↦ V j.1) by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun m _ ↦ congrArg (lambdaTerm N M α β m.1)
                (funext fun j ↦ (hVcyl ⟨j.1, j.2.trans m.2⟩).symm)]
            exact hL_bound V hVgood n
          have h2 : Real.exp (-L) * (M : ℝ)⁻¹ ^ n ≤ ∏ m : Fin n, 1 / ((M : ℝ) +
              lambdaTerm N M α β m.1 (fun k : Fin m.1 ↦ o ⟨k.1, k.2.trans m.2⟩)) := by
            refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun m _ ↦ inv_add_ge_inv_mul_exp_neg hM (lambdaTerm_nonneg hN1 α β m.1 _))
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum, Finset.sum_neg_distrib, mul_comm ((M : ℝ)⁻¹ ^ n)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsum_le))
              (by positivity)
          refine (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) bot_le).trans ?_
          rw [unifOpinionMeasure_cyl n o, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact (ENNReal.ofReal_le_ofReal h2).trans
            (markJumpClockMeasure_actorOpinionCyl_ge hN1 hM hβ u hu a₀ ha₀ n o)
        · simp [Set.not_nonempty_iff_eq_empty.mp hne]
      have hdisj_cyl : ((Finset.univ : Finset (Fin n → Fin M)) :
          Set (Fin n → Fin M)).PairwiseDisjoint (actorOpinionCyl hM α β u a₀ n) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne (funext fun j ↦ congrArg Prod.snd ((h1 j).symm.trans (h2 j)))
      refine (hc_eq.trans_le (Finset.sum_le_sum fun o _ ↦ hterm o)).trans ?_
      rw [← measure_biUnion_finset hdisj_cyl fun o _ ↦
        (isPrefixMeasurableSet_actorOpinionCyl hM α β u a₀ n o).measurableSet]
      refine measure_mono fun _ hω j hj ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, actorOpinionCyl] at hω
      exact congrArg Prod.fst (hω.choose_spec ⟨j, hj⟩)
  have htend : Tendsto (fun n : ℕ ↦ markJumpClockMeasure (Fin N × Fin M) (E n)) atTop
      (𝓝 (markJumpClockMeasure (Fin N × Fin M) (⋂ n : ℕ, E n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet)
      (fun _ _ hmn _ hω j hj ↦ hω j (hj.trans_le hmn)) ⟨0, measure_ne_top _ _⟩
  refine (ge_of_tendsto htend (Eventually.of_forall hfinite_bound)).trans (measure_mono ?_)
  intro ω hω j; have hmem := Set.mem_iInter.mp hω
  exact (hmem (j + 1) j (Nat.lt_succ_self j)).trans (hmem 1 0 zero_lt_one).symm

/-! ### Theorem 4, Part 1: Phase transition for `α < 0` -/

private lemma isPrefixMeasurableSet_compl {ι : Type*} {k : ℕ} {F : Set (JumpClockSpace ι)}
    (hF : IsPrefixMeasurableSet k F) : IsPrefixMeasurableSet k Fᶜ := by
  rcases isPrefixMeasurableSet_iff.mp hF with ⟨A, hA, rfl⟩
  exact isPrefixMeasurableSet_iff.mpr ⟨Aᶜ, hA.compl, rfl⟩

private lemma isPrefixMeasurableSet_biUnion {ι α : Type*} {k : ℕ} (s : Finset α)
    {F : α → Set (JumpClockSpace ι)} (hF : ∀ a ∈ s, IsPrefixMeasurableSet k (F a)) :
    IsPrefixMeasurableSet k (⋃ a ∈ s, F a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact isPrefixMeasurableSet_iff.mpr ⟨∅, MeasurableSet.empty, by simp⟩
  | cons a s _ ih =>
    rw [Finset.cons_eq_insert, show (⋃ x ∈ insert a s, F x) = F a ∪ ⋃ x ∈ s, F x by ext; simp]
    rcases isPrefixMeasurableSet_iff.mp (hF a (Finset.mem_cons_self a s)) with ⟨A₁, hA₁, h1⟩
    rcases isPrefixMeasurableSet_iff.mp (ih fun b hb ↦ hF b (Finset.mem_cons_of_mem hb)) with
      ⟨A₂, hA₂, h2⟩
    rw [h1, h2]; exact isPrefixMeasurableSet_iff.mpr ⟨A₁ ∪ A₂, hA₁.union hA₂, rfl⟩

private lemma isPrefixMeasurableSet_mark_fst_eq {S A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (P : MarkJumpProcess S (A × B)) (u : S) (i j k : ℕ)
    (hik : i < k) (hjk : j < k) :
    IsPrefixMeasurableSet k {ω | (P.markAtStep u ω i).1 = (P.markAtStep u ω j).1} := by
  rw [show {ω | (P.markAtStep u ω i).1 = (P.markAtStep u ω j).1} = ⋃ a ∈ (Finset.univ : Finset A),
      ({ω | (P.markAtStep u ω i).1 = a} ∩ {ω | (P.markAtStep u ω j).1 = a}) by
    ext; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      exists_true_left]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩]
  exact isPrefixMeasurableSet_biUnion _ fun a _ ↦
    ((P.isPrefixMeasurableSet_step_mark_pred u i (fun _ p ↦ p.1 = a)).mono_le hik).inter
      ((P.isPrefixMeasurableSet_step_mark_pred u j (fun _ p ↦ p.1 = a)).mono_le hjk)

private lemma measurableSet_forall_mark_fst_eq_shift {S A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (P : MarkJumpProcess S (A × B)) (v : S) (r : ℕ) :
    MeasurableSet {ω | ∀ j : ℕ, (P.markAtStep v ω (r + j)).1 = (P.markAtStep v ω r).1} := by
  rw [show {ω | ∀ j : ℕ, (P.markAtStep v ω (r + j)).1 = (P.markAtStep v ω r).1} =
      ⋂ j : ℕ, {ω | (P.markAtStep v ω (r + j)).1 = (P.markAtStep v ω r).1} by ext; simp]
  exact MeasurableSet.iInter fun j ↦ (isPrefixMeasurableSet_mark_fst_eq P v (r + j) r
    (r + j + 1) (by omega) (by omega)).measurableSet

private lemma sInf_succ_nat_eq_coe_iff {P : ℕ → Prop} {s : ℕ} :
    sInf {n : ℕ∞ | ∃ m : ℕ, n = ((m + 1 : ℕ) : ℕ∞) ∧ P m} = (s : ℕ∞) ↔
      ∃ m : ℕ, s = m + 1 ∧ P m ∧ ∀ j < m, ¬ P j := by
  let A : Set ℕ∞ := {n : ℕ∞ | ∃ m : ℕ, n = ((m + 1 : ℕ) : ℕ∞) ∧ P m}
  change sInf A = (s : ℕ∞) ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨m, hs, hm, hprev⟩ ↦ ?_⟩
  · have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hE ↦
      ENat.natCast_ne_top s (by rw [← heq, hE, sInf_empty])
    rcases (heq ▸ csInf_mem hne) with ⟨m, hm_eq, hmP⟩
    refine ⟨m, Nat.cast_injective hm_eq, hmP, fun j hjm hjP ↦ ?_⟩
    have : m + 1 ≤ j + 1 := Nat.cast_injective hm_eq ▸
      Nat.cast_le.mp (heq ▸ sInf_le (s := A) ⟨j, rfl, hjP⟩)
    omega
  · subst hs; refine le_antisymm (sInf_le (s := A) ⟨m, rfl, hm⟩)
      (le_sInf fun _ ⟨j, hj_eq, _⟩ ↦ ?_)
    subst hj_eq; exact Nat.cast_le.mpr (Nat.succ_le_succ (not_lt.mp fun hlt ↦ hprev j hlt ‹_›))

private noncomputable def etaStop {S A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] (P : MarkJumpProcess S (A × B)) (N : ℕ) (u : S) :
    ℕ → JumpClockSpace (A × B) → ℕ∞
  | 0, _ => 0
  | k + 1, ω => if etaStop P N u k ω = ⊤ then ⊤ else
      let r := (etaStop P N u k ω).toNat
      sInf {n : ℕ∞ | ∃ m : ℕ, n = ((m + 1 : ℕ) : ℕ∞) ∧ r + N < m ∧
        (P.markAtStep u ω m).1 ≠ (P.markAtStep u ω (r + N)).1}

private lemma etaStop_succ_eq {S A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : MarkJumpProcess S (A × B)) (N : ℕ) (u : S) (k : ℕ) (ω : JumpClockSpace (A × B)) :
    etaStop P N u (k + 1) ω = if etaStop P N u k ω = ⊤ then ⊤ else
      let r := (etaStop P N u k ω).toNat
      sInf {n : ℕ∞ | ∃ m : ℕ, n = ((m + 1 : ℕ) : ℕ∞) ∧ r + N < m ∧
        (P.markAtStep u ω m).1 ≠ (P.markAtStep u ω (r + N)).1} := rfl

private lemma etaStop_succ_eq_top_iff {S A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] (P : MarkJumpProcess S (A × B)) (N : ℕ) (u : S) (k r : ℕ)
    (ω : JumpClockSpace (A × B)) (hk : etaStop P N u k ω = (r : ℕ∞)) :
    etaStop P N u (k + 1) ω = ⊤ ↔
      ∀ j : ℕ, (P.markAtStep u ω (r + N + j)).1 = (P.markAtStep u ω (r + N)).1 := by
  simp only [etaStop_succ_eq, hk, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast, sInf_eq_top]
  refine ⟨fun hall j ↦ ?_, fun hall _ ⟨m, _, hm, hdiff⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · exact by_contra fun hd ↦ ENat.natCast_ne_top _ (hall _ ⟨r + N + j, rfl, by omega, hd⟩)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [show r + N + j + 1 = r + N + (j + 1) by ring] at hdiff; exact absurd (hall (j + 1)) hdiff

private lemma isPrefixMeasurableSet_etaStop_eq {S A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] (P : MarkJumpProcess S (A × B)) (N : ℕ) (u : S) :
    ∀ k s : ℕ, IsPrefixMeasurableSet s {ω | etaStop P N u k ω = (s : ℕ∞)}
  | 0, 0 => isPrefixMeasurableSet_iff.mpr ⟨Set.univ, MeasurableSet.univ, by ext; simp [etaStop]⟩
  | 0, s + 1 => isPrefixMeasurableSet_iff.mpr ⟨∅, MeasurableSet.empty, by
      ext; simp only [Set.mem_ofPred_eq, Set.preimage_empty, Set.mem_empty_iff_false, iff_false,
        etaStop]
      intro h; have := Nat.cast_injective (h.trans (Nat.cast_add_one s).symm); omega⟩
  | k + 1, 0 => isPrefixMeasurableSet_iff.mpr ⟨∅, MeasurableSet.empty, by
      ext ω; simp only [Set.mem_ofPred_eq, Set.preimage_empty, Set.mem_empty_iff_false, iff_false,
        etaStop_succ_eq]
      split_ifs
      · exact ENat.top_ne_zero
      · rw [sInf_succ_nat_eq_coe_iff]; rintro ⟨m, hm, _⟩; omega⟩
  | k + 1, s + 1 => by
    let F : ℕ → Set (JumpClockSpace (A × B)) := fun r ↦ {ω | etaStop P N u k ω = (r : ℕ∞)} ∩
      {ω | (P.markAtStep u ω s).1 ≠ (P.markAtStep u ω (r + N)).1} ∩
      ⋂ j ∈ Finset.Ioo (r + N) s, {ω | (P.markAtStep u ω j).1 = (P.markAtStep u ω (r + N)).1}
    have heq : {ω | etaStop P N u (k + 1) ω = ((s + 1 : ℕ) : ℕ∞)} =
        ⋃ r ∈ (Finset.range s).filter (· + N < s), F r := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioo, F]
      refine ⟨fun h ↦ ?_, fun ⟨r, ⟨_, hlt⟩, ⟨hr, hd⟩, hall⟩ ↦ ?_⟩
      · have hk : etaStop P N u k ω ≠ ⊤ := fun ht ↦ ENat.natCast_ne_top (s + 1)
          (by rw [etaStop_succ_eq, ite_eq_left_iff.mpr fun hc ↦ absurd ht hc] at h; exact h.symm)
        obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hk
        rw [etaStop_succ_eq, ite_eq_right_iff.mpr fun hc ↦ absurd hc hk, ← hr,
          ENat.toNat_natCast, sInf_succ_nat_eq_coe_iff] at h
        rcases h with ⟨m, hm_eq, ⟨hm_gt, hd⟩, hp⟩; have hm : m = s := by omega
        subst hm; exact ⟨r, ⟨by omega, hm_gt⟩, ⟨hr.symm, hd⟩,
          fun j hj ↦ by_contra fun hne ↦ hp j hj.2 ⟨hj.1, hne⟩⟩
      · have hk : etaStop P N u k ω ≠ ⊤ := by rw [hr]; exact ENat.natCast_ne_top r
        rw [etaStop_succ_eq, ite_eq_right_iff.mpr fun hc ↦ absurd hc hk, hr, ENat.toNat_natCast,
          sInf_succ_nat_eq_coe_iff]
        exact ⟨s, rfl, ⟨hlt, hd⟩, fun j hjs hj ↦ hj.2 (hall j ⟨hj.1, hjs⟩)⟩
    rw [heq]; refine isPrefixMeasurableSet_biUnion _ fun r hr ↦ ?_
    have hlt : r + N < s := (Finset.mem_filter.mp hr).2
    exact (((isPrefixMeasurableSet_etaStop_eq P N u k r).mono_le (by omega)).inter
      (isPrefixMeasurableSet_compl (isPrefixMeasurableSet_mark_fst_eq P u s (r + N) (s + 1)
        (by omega) (by omega)))).inter (isPrefixMeasurableSet_biInter _ fun j hj ↦
      isPrefixMeasurableSet_mark_fst_eq P u j (r + N) (s + 1)
        ((Finset.mem_Ioo.mp hj).2.trans (Nat.lt_succ_self s)) (by omega))

private lemma markJumpClockMeasure_const_after_N_ge {S A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (P : MarkJumpProcess S (A × B)) (N : ℕ)
    (Inv : Set S) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁_le : ∀ v ∈ Inv, ENNReal.ofReal c₁ ≤
      markJumpClockMeasure (A × B) {ω | ∀ j : ℕ, (P.markAtStep v ω j).1 = (P.markAtStep v ω 0).1})
    (hc₀_le : ∀ s : S,
      ENNReal.ofReal c₀ ≤ markJumpClockMeasure (A × B) {ω | P.stateAtStep s ω N ∈ Inv})
    (s : S) : ENNReal.ofReal (c₀ * c₁) ≤
      markJumpClockMeasure (A × B)
        {ω | ∀ j : ℕ, (P.markAtStep s ω (N + j)).1 = (P.markAtStep s ω N).1} := by
  let st : (Fin N → A × B) → S := fun σ ↦ Fin.foldl N (fun x j ↦ P.step (σ j) x) s
  have hconst : ∀ (σ : Fin N → A × B) (ω : JumpClockSpace (A × B)),
      (∀ j : Fin N, P.markAtStep s ω j.1 = σ j) → P.stateAtStep s ω N = st σ := by
    intro σ ω hσ
    suffices h : ∀ k (hk : k ≤ N), P.stateAtStep s ω k =
        Fin.foldl k (fun x (j : Fin k) ↦ P.step (σ ⟨j.1, j.2.trans_le hk⟩) x) s from h N le_rfl
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Fin.foldl_succ_last, MarkJumpProcess.stateAtStep_succ, ih (by omega)]
      have hmk := hσ ⟨k, hk⟩
      rw [MarkJumpProcess.markAtStep_apply, ih (by omega)] at hmk; simp [hmk]
  let F : Set (JumpClockSpace (A × B)) := {ω | P.stateAtStep s ω N ∈ Inv}
  let Fσ : (Fin N → A × B) → Set (JumpClockSpace (A × B)) := fun σ ↦
    F ∩ ⋂ j : Fin N, {ω | P.markAtStep s ω j.1 = σ j}
  have hF_eq : F = ⋃ σ ∈ (Finset.univ : Finset (Fin N → A × B)), Fσ σ := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, exists_true_left, Fσ]
    exact ⟨fun h ↦ ⟨fun j ↦ P.markAtStep s ω j.1, h, fun _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hFσ_pre : ∀ σ, IsPrefixMeasurableSet N (Fσ σ) := fun σ ↦ by
    rw [show Fσ σ = F ∩ ⋂ j ∈ (Finset.univ : Finset (Fin N)),
        {ω | P.markAtStep s ω j.1 = σ j} by ext; simp [Fσ]]
    exact (P.isPrefixMeasurableSet_stateAtStep_pred s N (· ∈ Inv)).inter
      (isPrefixMeasurableSet_biInter _ fun j _ ↦
        (P.isPrefixMeasurableSet_step_mark_pred s j.1 (fun _ i ↦ i = σ j)).mono_le j.isLt)
  have hdisj : ((Finset.univ : Finset (Fin N → A × B)) : Set (Fin N → A × B)).PairwiseDisjoint
      Fσ := fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (funext fun j ↦ (Set.mem_iInter.mp h1.2 j).symm.trans (Set.mem_iInter.mp h2.2 j))
  let Tail : S → Set (JumpClockSpace (A × B)) := fun v ↦
    {ω' | ∀ j : ℕ, (P.markAtStep v ω' (0 + j)).1 = (P.markAtStep v ω' 0).1}
  calc ENNReal.ofReal (c₀ * c₁) = ENNReal.ofReal c₀ * ENNReal.ofReal c₁ := ENNReal.ofReal_mul hc₀
    _ ≤ markJumpClockMeasure (A × B) F * ENNReal.ofReal c₁ := by gcongr; exact hc₀_le s
    _ = ∑ σ : Fin N → A × B, markJumpClockMeasure (A × B) (Fσ σ) * ENNReal.ofReal c₁ := by
        rw [← Finset.sum_mul, ← measure_biUnion_finset hdisj fun σ _ ↦ (hFσ_pre σ).measurableSet,
          ← hF_eq]
    _ ≤ ∑ σ : Fin N → A × B,
          markJumpClockMeasure (A × B) (Fσ σ ∩ shiftJumpClock N ⁻¹' Tail (st σ)) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hFσ_pre σ)
          (measurableSet_forall_mark_fst_eq_shift P (st σ) 0)]
        by_cases hne : (Fσ σ).Nonempty
        · obtain ⟨ω₀, hω₀⟩ := hne
          have hv : st σ ∈ Inv := by
            rw [← hconst σ ω₀ (fun j ↦ Set.mem_iInter.mp hω₀.2 j)]; exact hω₀.1
          gcongr; simpa [Tail] using hc₁_le (st σ) hv
        · simp [Set.not_nonempty_iff_eq_empty.mp hne]
    _ = markJumpClockMeasure (A × B) (⋃ σ ∈ (Finset.univ : Finset (Fin N → A × B)),
          Fσ σ ∩ shiftJumpClock N ⁻¹' Tail (st σ)) :=
        (measure_biUnion_finset (fun _ _ _ _ hne ↦ (hdisj (mem_univ _) (mem_univ _) hne).mono
          Set.inter_subset_left Set.inter_subset_left) fun σ _ ↦ (hFσ_pre σ).measurableSet.inter
            ((measurableSet_forall_mark_fst_eq_shift P _ 0).preimage
              (measurable_shiftJumpClock N))).symm
    _ ≤ _ := by
        refine measure_mono fun ω hω j ↦ ?_
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
          exists_true_left, Tail] at hω
        obtain ⟨σ, ⟨_, hmark⟩, htail⟩ := hω; have h1 := htail j
        simp_rw [← hconst σ ω fun i ↦ Set.mem_iInter.mp hmark i,
          MarkJumpProcess.markAtStep_shiftJumpClock] at h1
        simpa only [zero_add, Nat.add_comm j N] using h1

/-- `Theorem 4`, Part 1 (Phase transition, `α < 0`): for any `β > 0`, `α < 0`, and initial state
`u ∈ \mathcal{S}^\alpha`, almost surely all actors except one eventually stop expressing
opinions. -/
theorem theorem_4_part1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (u : BiasedState N M α) :
    markJumpClockMeasure (Fin N × Fin M)
      (⋃ n ≥ 1, ⋂ m ≥ n, {ω | ((biasedProcess N M hM α β).markAtStep u ω (n - 1)).1 =
        ((biasedProcess N M hM α β).markAtStep u ω (m - 1)).1}) = 1 := by
  let P := biasedProcess N M hM α β
  let c₀ : ℝ := ((N : ℝ) * (M : ℝ)) ^ (-(N : ℤ))
  have hc₀_pos : 0 < c₀ :=
    zpow_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := prop2_teo4 hN hM hα hβ
  let c : ℝ := c₀ * c₁
  let Good : BiasedState N M α → Set (JumpClockSpace (Fin N × Fin M)) := fun s ↦
    {ω | ∀ j : ℕ, (P.markAtStep s ω (N + j)).1 = (P.markAtStep s ω N).1}
  have hGood_ge : ∀ s : BiasedState N M α,
      ENNReal.ofReal c ≤ markJumpClockMeasure (Fin N × Fin M) (Good s) :=
    markJumpClockMeasure_const_after_N_ge P N {s : BiasedState N M α | s.val ∈ BNSet N M α}
      hc₀_pos.le (fun v hv ↦ hc₁ v hv) (prop1_teo4 hN hM hα hβ.le)
  have heta_meas : ∀ k : ℕ, MeasurableSet {ω | etaStop P N u k ω < ⊤} := fun k ↦ by
    rw [show {ω | etaStop P N u k ω < ⊤} = ⋃ r : ℕ, {ω | etaStop P N u k ω = (r : ℕ∞)} by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ let ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h.ne; ⟨r, hr.symm⟩,
        fun ⟨r, hr⟩ ↦ by rw [hr]; exact ENat.natCast_lt_top r⟩]
    exact MeasurableSet.iUnion fun r ↦ (isPrefixMeasurableSet_etaStop_eq P N u k r).measurableSet
  have hdecay : ∀ k : ℕ,
      markJumpClockMeasure (Fin N × Fin M) {ω | etaStop P N u (k + 1) ω < ⊤} ≤
        (1 - ENNReal.ofReal c) *
          markJumpClockMeasure (Fin N × Fin M) {ω | etaStop P N u k ω < ⊤} := fun k ↦ by
    let F_rs : ℕ × BiasedState N M α → Set (JumpClockSpace (Fin N × Fin M)) := fun p ↦
      {ω | etaStop P N u k ω = (p.1 : ℕ∞)} ∩ {ω | P.stateAtStep u ω p.1 = p.2}
    have hF_pre : ∀ p, IsPrefixMeasurableSet p.1 (F_rs p) := fun p ↦
      (isPrefixMeasurableSet_etaStop_eq P N u k p.1).inter
        (P.isPrefixMeasurableSet_stateAtStep_pred u p.1 (· = p.2))
    have hF_disj : Pairwise (fun p₁ p₂ ↦ Disjoint (F_rs p₁) (F_rs p₂)) :=
      fun ⟨r₁, _⟩ ⟨r₂, _⟩ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        apply hne; have hr : r₁ = r₂ := Nat.cast_injective (h1.1.symm.trans h2.1)
        subst hr; exact congrArg (r₁, ·) (h1.2.symm.trans h2.2)
    have hU_k : {ω | etaStop P N u k ω < ⊤} = ⋃ p : ℕ × BiasedState N M α, F_rs p := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, F_rs]
      exact ⟨fun h ↦ let ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h.ne
          ⟨(r, P.stateAtStep u ω r), hr.symm, rfl⟩,
        fun ⟨_, hr, _⟩ ↦ by rw [hr]; exact ENat.natCast_lt_top _⟩
    have hU_k1 : {ω | etaStop P N u (k + 1) ω < ⊤} =
        ⋃ p : ℕ × BiasedState N M α, F_rs p ∩ {ω | etaStop P N u (k + 1) ω < ⊤} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ h⟩
      have hk : ω ∈ {ω | etaStop P N u k ω < ⊤} := by_contra fun hnot ↦ by
        have hk_top : etaStop P N u k ω = ⊤ := top_unique (not_lt.mp (by simpa using hnot))
        have htop1 : etaStop P N u (k + 1) ω = ⊤ := by simp [etaStop_succ_eq, hk_top]
        change etaStop P N u (k + 1) ω < ⊤ at h; rw [htop1] at h; exact lt_irrefl _ h
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hU_k ▸ hk); exact ⟨p, hp, h⟩
    have hstep_p : ∀ p : ℕ × BiasedState N M α,
        markJumpClockMeasure (Fin N × Fin M) (F_rs p ∩ {ω | etaStop P N u (k + 1) ω < ⊤}) ≤
          (1 - ENNReal.ofReal c) * markJumpClockMeasure (Fin N × Fin M) (F_rs p) := fun p ↦ by
      have htop_eq : F_rs p ∩ {ω | etaStop P N u (k + 1) ω = ⊤} =
          F_rs p ∩ shiftJumpClock p.1 ⁻¹' Good p.2 := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        refine and_congr_right fun hω ↦ ?_
        rw [etaStop_succ_eq_top_iff P N u k p.1 ω hω.1]
        refine forall_congr' fun j ↦ ?_
        rw [← hω.2, MarkJumpProcess.markAtStep_shiftJumpClock,
          MarkJumpProcess.markAtStep_shiftJumpClock, add_comm N p.1, add_comm (N + j) p.1,
          add_assoc]
      have hsum_p : markJumpClockMeasure (Fin N × Fin M) (F_rs p) =
          markJumpClockMeasure (Fin N × Fin M) (F_rs p ∩ {ω | etaStop P N u (k + 1) ω < ⊤}) +
          markJumpClockMeasure (Fin N × Fin M) (F_rs p ∩ {ω | etaStop P N u (k + 1) ω = ⊤}) := by
        conv_lhs => rw [show F_rs p = (F_rs p ∩ {ω | etaStop P N u (k + 1) ω < ⊤}) ∪
            (F_rs p ∩ {ω | etaStop P N u (k + 1) ω = ⊤}) by
          ext; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, lt_top_iff_ne_top]
          tauto]
        exact measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.ne h2.2)
          (htop_eq ▸ (hF_pre p).measurableSet.inter
            ((measurableSet_forall_mark_fst_eq_shift P p.2 N).preimage
              (measurable_shiftJumpClock p.1)))
      have hge_top : markJumpClockMeasure (Fin N × Fin M) (F_rs p) * ENNReal.ofReal c ≤
          markJumpClockMeasure (Fin N × Fin M) (F_rs p ∩ {ω | etaStop P N u (k + 1) ω = ⊤}) := by
        rw [htop_eq, markJumpClockMeasure_inter_preimage_shiftJumpClock (hF_pre p)
          (measurableSet_forall_mark_fst_eq_shift P p.2 N)]
        gcongr; exact hGood_ge p.2
      exact (ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum_p.symm ▸
        tsub_le_tsub_left hge_top _).trans_eq (by
          rw [ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul, mul_comm (ENNReal.ofReal c)])
    rw [hU_k1, measure_iUnion (fun _ _ hne ↦ (hF_disj hne).mono Set.inter_subset_left
        Set.inter_subset_left) fun p ↦ (hF_pre p).measurableSet.inter (heta_meas (k + 1)),
      hU_k, measure_iUnion hF_disj fun p ↦ (hF_pre p).measurableSet, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hstep_p
  have hpow_le : ∀ k : ℕ, markJumpClockMeasure (Fin N × Fin M) {ω | etaStop P N u k ω < ⊤} ≤
      (1 - ENNReal.ofReal c) ^ k := fun k ↦ by
    induction k with
    | zero => simp [prob_le_one]
    | succ k ih => rw [pow_succ']; exact (hdecay k).trans (mul_le_mul_of_nonneg_left ih bot_le)
  have hnull_iInter : markJumpClockMeasure (Fin N × Fin M)
      (⋂ k : ℕ, {ω | etaStop P N u k ω < ⊤}) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.sub_lt_self ENNReal.one_ne_top
        one_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hc₀_pos hc₁_pos)).ne')) fun k ↦
        (measure_mono (Set.iInter_subset _ k)).trans (hpow_le k)) bot_le
  let S : Set (JumpClockSpace (Fin N × Fin M)) :=
    ⋃ n ≥ 1, ⋂ m ≥ n, {ω | (P.markAtStep u ω (n - 1)).1 = (P.markAtStep u ω (m - 1)).1}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (isPrefixMeasurableSet_mark_fst_eq P u (n - 1) (m - 1) (max n m)
        (by omega) (by omega)).measurableSet
  have hcompl_sub : Sᶜ ⊆ ⋂ k : ℕ, {ω | etaStop P N u k ω < ⊤} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      not_exists, not_forall, S] at hω
    refine Set.mem_iInter.mpr fun k ↦ ?_
    induction k with
    | zero => simp [etaStop]
    | succ k ih =>
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp ih.ne
      obtain ⟨m, hm_ge, hdiff⟩ := hω (r + N + 1) (by omega)
      rw [show r + N + 1 - 1 = r + N by omega] at hdiff
      have hm_ne : m ≠ r + N + 1 := by rintro rfl; exact hdiff rfl
      have hne : etaStop P N u k ω ≠ ⊤ := by rw [← hr]; exact ENat.natCast_ne_top r
      rw [Set.mem_ofPred_eq, etaStop_succ_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne, ← hr,
        ENat.toNat_natCast]
      have hsInf : sInf {n : ℕ∞ | ∃ m' : ℕ, n = ((m' + 1 : ℕ) : ℕ∞) ∧ r + N < m' ∧
          (P.markAtStep u ω m').1 ≠ (P.markAtStep u ω (r + N)).1} ≤ ((m : ℕ) : ℕ∞) :=
        sInf_le ⟨m - 1, by rw [show m - 1 + 1 = m by omega], by omega, Ne.symm hdiff⟩
      exact hsInf.trans_lt (ENat.natCast_lt_top m)
  change markJumpClockMeasure (Fin N × Fin M) S = 1
  rw [← compl_compl S, measure_compl hS_meas.compl (measure_ne_top _ _),
    measure_mono_null hcompl_sub hnull_iInter, measure_univ, tsub_zero]

end Papers.arxiv_2607_19651
