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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbiased Greedy Dynamics for the Multi-Opinion Social Network Model

This module formalizes the unbiased greedy estimates (Section 5, Propositions
5–8, Remark 4, Appendix Lemma
19), the concrete counterexample and standard-axioms disproof of Appendix
Lemma 20, and the `offColMax` Lyapunov proof of Proposition 7.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory

/-! ### Shared entry bounds, off-column potential, and step-probability lower bound -/

private theorem m_sub_one_pos {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_pos {M : ℕ} (hM : 2 ≤ M) : 0 < 1 / ((M : ℝ) - 1) :=
  div_pos zero_lt_one (m_sub_one_pos hM)

private theorem one_div_sub_le_one {M : ℕ} (hM : 2 ≤ M) : 1 / ((M : ℝ) - 1) ≤ 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private theorem unbiased_stateAtStep_succ {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ((unbiasedProcess N M hM β).stateAtStep u ω (k + 1)).val =
      piOp ((unbiasedProcess N M hM β).markAtStep u ω k).1
        ((unbiasedProcess N M hM β).markAtStep u ω k).2
        ((unbiasedProcess N M hM β).stateAtStep u ω k).val := by
  rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
    unbiasedProcess_step, val_unbiasedStep]

private theorem unbiased_entry_le_of_zero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((unbiasedProcess N M hM β).stateAtStep u ω k).val b p = 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      |((unbiasedProcess N M hM β).stateAtStep u ω (k + t)).val b p| ≤ (t : ℝ) := by
  intro t; induction t with
  | zero => intro p; simp [hz p]
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, unbiased_stateAtStep_succ]
    have h1 := one_div_sub_le_one hM; have h0 := one_div_sub_pos hM
    simp only [piOp_apply]; split_ifs
    · simpa using (Nat.cast_nonneg (t + 1) : (0 : ℝ) ≤ (t + 1 : ℕ))
    all_goals have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem unbiased_entry_le_maxEntry_add {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k t : ℕ) :
    ∀ a o, ((unbiasedProcess N M hM β).stateAtStep u ω (k + t)).val a o ≤
      maxEntry ((unbiasedProcess N M hM β).stateAtStep u ω k).val + (t : ℝ) := by
  induction t with
  | zero => intro a o; simpa using le_maxEntry _ a o
  | succ t ih =>
    intro a o; rw [← Nat.add_assoc, unbiased_stateAtStep_succ]
    have h0 : 0 ≤ maxEntry ((unbiasedProcess N M hM β).stateAtStep u ω k).val :=
      maxEntry_nonneg (mem_unbiasedStateSpace_iff.mp
        ((unbiasedProcess N M hM β).stateAtStep u ω k).mem).2.1
    have hpos := one_div_sub_pos hM
    simp only [piOp_apply]; split_ifs <;> have := ih a o <;> push_cast <;> linarith

/-- Non-negative off-column maximum potential `max(0, max_{b, p ≠ o} u(b, p))`. -/
noncomputable def offColMax {N M : ℕ} [NeZero N] [NeZero M]
    (u : Matrix (Fin N) (Fin M) ℝ) (o : Fin M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin M ↦ if p.2 = o then 0 else u p.1 p.2)

theorem offColMax_nonneg {N M : ℕ} [NeZero N] [NeZero M]
    (u : Matrix (Fin N) (Fin M) ℝ) (o : Fin M) : 0 ≤ offColMax u o := by
  have h := Finset.le_sup' (fun p : Fin N × Fin M ↦ if p.2 = o then (0 : ℝ) else u p.1 p.2)
    (mem_univ ((0 : Fin N), o))
  simp only [ite_true] at h; exact h

theorem le_offColMax {N M : ℕ} [NeZero N] [NeZero M]
    (u : Matrix (Fin N) (Fin M) ℝ) (o : Fin M) {b : Fin N} {p : Fin M} (hp : p ≠ o) :
    u b p ≤ offColMax u o := by
  have h := Finset.le_sup' (fun q : Fin N × Fin M ↦ if q.2 = o then (0 : ℝ) else u q.1 q.2)
    (mem_univ (b, p))
  simp only [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp] at h; exact h

theorem offColMax_le_iff {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} {r : ℝ} (hr : 0 ≤ r) :
    offColMax u o ≤ r ↔ ∀ b p, p ≠ o → u b p ≤ r := by
  refine ⟨fun h b p hp ↦ (le_offColMax u o hp).trans h, fun h ↦
    Finset.sup'_le _ _ fun ⟨b, p⟩ _ ↦ ?_⟩
  split_ifs with hp; exacts [hr, h b p hp]

theorem offColMax_le_maxEntry {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} (h0 : 0 ≤ maxEntry u) (o : Fin M) :
    offColMax u o ≤ maxEntry u :=
  (offColMax_le_iff h0).mpr fun b p _ ↦ le_maxEntry u b p

theorem exists_repeat_mark {N : ℕ} (f : ℕ → Fin N) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ ∃ i < j, f i = f j := by
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨x, y, hxy, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) ↦ f k.1) hcard
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨y.1, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt, Nat.lt_succ_iff.mp y.2, x.1, hlt, heq⟩
  · exact ⟨x.1, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt, Nat.lt_succ_iff.mp x.2, y.1, hlt,
      heq.symm⟩

theorem stepProb_ge_of_witness {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (s : S) (P : ι → Prop) (i₀ : ι) (hi₀ : P i₀) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ i : ι, ¬ P i → M.rate s i ≤ c * M.rate s i₀) :
    ENNReal.ofReal (1 / (1 + (Fintype.card ι : ℝ) * c)) ≤
      jumpClockStepMeasure ι {w | P (M.stepMark s w)} := by
  classical
  let Y : Finset ι := Finset.univ.filter P
  have hset : {w : ι → ℝ | P (M.stepMark s w)} = ⋃ i ∈ Y, {w | M.stepMark s w = i} := by
    ext w; simp [Y]
  have hdisj : (Y : Set ι).PairwiseDisjoint (fun i ↦ {w : ι → ℝ | M.stepMark s w = i}) :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hi hj ↦
      hij ((Set.mem_ofPred_eq.mp hi).symm.trans (Set.mem_ofPred_eq.mp hj))
  rw [hset, measure_biUnion_finset hdisj fun i _ ↦ M.measurableSet_stepMark_eq s i]
  simp_rw [M.jumpClockStepMeasure_stepMark_eq s]
  have hnonneg : ∀ i ∈ Y, 0 ≤ M.rate s i / M.totalRate s := fun i _ ↦
    div_nonneg (M.rate_pos s i).le (M.totalRate_pos s).le
  have hsum_nonneg : 0 ≤ (∑ i ∈ Y, M.rate s i) / M.totalRate s :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ (M.rate_pos s i).le) (M.totalRate_pos s).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.sum_div,
    ENNReal.ofReal_le_ofReal_iff hsum_nonneg]
  let A : ℝ := ∑ i ∈ Y, M.rate s i; let B : ℝ := ∑ i ∈ Yᶜ, M.rate s i
  have htot : M.totalRate s = A + B := by
    rw [MarkJumpProcess.totalRate_apply]; exact (Finset.sum_add_sum_compl Y (M.rate s)).symm
  have hA : M.rate s i₀ ≤ A := Finset.single_le_sum (fun i _ ↦ (M.rate_pos s i).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)
  have hB : B ≤ (Fintype.card ι : ℝ) * c * A := calc
    B ≤ ∑ _ ∈ Yᶜ, c * M.rate s i₀ := Finset.sum_le_sum fun i hi ↦ hle i (by simpa [Y] using hi)
    _ = (Yᶜ.card : ℝ) * (c * M.rate s i₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * (c * A) := mul_le_mul
      (by exact_mod_cast Finset.card_le_univ Yᶜ) (mul_le_mul_of_nonneg_left hA hc)
      (mul_nonneg hc (M.rate_pos s i₀).le) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) * c * A := by ring
  have hden1 : 0 < 1 + (Fintype.card ι : ℝ) * c := by positivity
  have hden2 : 0 < A + B := by
    linarith [show 0 ≤ B from Finset.sum_nonneg fun i _ ↦ (M.rate_pos s i).le, M.rate_pos s i₀]
  rw [htot, div_le_div_iff₀ hden1 hden2]
  linarith [show A * (1 + (Fintype.card ι : ℝ) * c) = A + (Fintype.card ι : ℝ) * c * A by ring]

/-! ### Unbiased `prop1`, `prop2`, `firstRepeatStep`, `appendix_lemma1` -/

/-- Proposition 5: among the first `N` jumps of the unbiased process, at least one
expression comes from an actor whose row norm is strictly less than `N`. -/
theorem prop1 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) (u : UnbiasedState N M)
    (ω : JumpClockSpace (Fin N × Fin M)) :
    ∃ n < N, rowNorm ((unbiasedProcess N M hM β).stateAtStep u ω n).val
      ((unbiasedProcess N M hM β).markAtStep u ω n).1 < (N : ℝ) := by
  by_contra hcon; push Not at hcon
  let P := unbiasedProcess N M hM β
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff u.val).mp (mem_unbiasedStateSpace_iff.mp u.mem).2.1
  let A : ℕ → Fin N := fun k ↦ (P.markAtStep u ω k).1
  let f : Fin (N + 1) → Fin N := fun k ↦ if k.1 = 0 then a₀ else A (k.1 - 1)
  obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  let n : ℕ := y.1 - 1; have hnN : n < N := by omega
  have hfy : f y = A n :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by have : x.1 < y.1 := hlt; omega)
  refine not_lt_of_ge (hcon n hnN) (rowNorm_lt_iff.mpr fun p ↦ ?_)
  have hk₀ : ∃ k₀ ≤ n, ∀ q : Fin M, (P.stateAtStep u ω k₀).val (A n) q = 0 := by
    by_cases hx0 : x.1 = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have ha : A n = a₀ := by rw [← hfy, ← hfeq]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
      simpa [ha] using ha₀
    · let m : ℕ := x.1 - 1; have hxm : x.1 = m + 1 := by have : x.1 < y.1 := hlt; omega
      refine ⟨x.1, by have : x.1 < y.1 := hlt; omega, fun q ↦ ?_⟩
      have ha : A n = A m := by
        rw [← hfy, ← hfeq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
      rw [ha, hxm, unbiased_stateAtStep_succ, piOp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨k₀, hk₀n, hz⟩ := hk₀
  have hle := unbiased_entry_le_of_zero hM β u ω k₀ (A n) hz (n - k₀) p
  rw [Nat.add_sub_cancel' hk₀n] at hle
  exact hle.trans_lt (by exact_mod_cast (by omega : n - k₀ < N))

/-- `ℕ∞`-infimum form of Proposition 5. -/
theorem prop1_sInf {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) (u : UnbiasedState N M)
    (ω : JumpClockSpace (Fin N × Fin M)) :
    sInf {n : ℕ∞ | ∃ m : ℕ, 1 ≤ m ∧ n = (m : ℕ∞) ∧
      rowNorm ((unbiasedProcess N M hM β).stateAtStep u ω (m - 1)).val
        ((unbiasedProcess N M hM β).markAtStep u ω (m - 1)).1 < (N : ℝ)} ≤ (N : ℕ∞) := by
  obtain ⟨k, _, hk⟩ := prop1 hM β u ω
  exact le_trans (sInf_le ⟨k + 1, by omega, rfl, by simpa using hk⟩)
    (by exact_mod_cast (by omega : k + 1 ≤ N))

/-- Proposition 6: after `N` consecutive greedy steps from `u ∈ S`, every entry of
`U_{T_N}` lies strictly in `(-M * N, N)`. -/
theorem prop2 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) (u : UnbiasedState N M)
    {ω : JumpClockSpace (Fin N × Fin M)} (hω : ∀ j < N, ω ∈ greedyEvent hM β u j) :
    ∀ (a : Fin N) (o : Fin M),
      -((M * N : ℕ) : ℝ) < ((unbiasedProcess N M hM β).stateAtStep u ω N).val a o ∧
        ((unbiasedProcess N M hM β).stateAtStep u ω N).val a o < (N : ℝ) := by
  let P := unbiasedProcess N M hM β
  let A : Fin N → Fin N := fun j ↦ (P.markAtStep u ω j.1).1
  have hupper : ∀ (a : Fin N) (o : Fin M), (P.stateAtStep u ω N).val a o < (N : ℝ) := by
    by_cases hinj : Function.Injective A
    · intro a o; obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj a
      have hreset : ∀ p : Fin M, (P.stateAtStep u ω (j.1 + 1)).val a p = 0 := fun p ↦ by
        rw [unbiased_stateAtStep_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj.symm h]
      have hle := unbiased_entry_le_of_zero hM β u ω (j.1 + 1) a hreset (N - (j.1 + 1)) o
      rw [Nat.add_sub_cancel' j.2] at hle
      exact (le_abs_self _).trans_lt
        (hle.trans_lt (by exact_mod_cast (by omega : N - (j.1 + 1) < N)))
    · have hnot := hinj; simp only [Function.Injective, not_forall] at hnot
      rcases hnot with ⟨i, m, him, hne⟩
      wlog hlt : i < m generalizing i m
      · exact this m i him.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hreset : ∀ p : Fin M, (P.stateAtStep u ω (i.1 + 1)).val (A m) p = 0 := fun p ↦ by
        rw [unbiased_stateAtStep_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd him.symm h]
      have hle := unbiased_entry_le_of_zero hM β u ω (i.1 + 1) (A m) hreset
        (m.1 - (i.1 + 1)) (P.markAtStep u ω m.1).2
      rw [Nat.add_sub_cancel' hlt] at hle
      have hgreedy := isGreedyPair_iff.mp (mem_greedyEvent_iff.mp (hω m.1 m.2))
      have hmax_m : maxEntry (P.stateAtStep u ω m.1).val ≤ (m.1 : ℝ) - 1 := by
        rw [← hgreedy]; refine (le_abs_self _).trans (hle.trans ?_)
        have hsub : ((m.1 - (i.1 + 1) : ℕ) : ℝ) ≤ ((m.1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m.1 - (i.1 + 1) ≤ m.1 - 1)
        rwa [Nat.cast_sub (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), Nat.cast_one] at hsub
      intro a o; have hN := unbiased_entry_le_maxEntry_add hM β u ω m.1 (N - m.1) a o
      rw [Nat.add_sub_cancel' m.2.le, Nat.cast_sub m.2.le] at hN; linarith
  intro a o; refine ⟨?_, hupper a o⟩
  have hsum := (mem_unbiasedStateSpace_iff.mp (P.stateAtStep u ω N).mem).2.2 a
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun p ↦ (P.stateAtStep u ω N).val a p) (mem_univ o)
  have hne : (Finset.univ.erase o : Finset (Fin M)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
      Fintype.card_fin]; omega
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hupper a p
  have hconst : ∑ _ ∈ Finset.univ.erase o, (N : ℝ) = ((M - 1 : ℕ) : ℝ) * (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hMN : ((M - 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ M)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

/-- Sharp lattice-spacing upper bound `maxEntry ≤ N - 1 / (M - 1)` from Proposition 6.
-/
theorem prop2_maxEntry_le {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) {ω : JumpClockSpace (Fin N × Fin M)}
    (hω : ∀ j < N, ω ∈ greedyEvent hM β u j) :
    maxEntry ((unbiasedProcess N M hM β).stateAtStep u ω N).val ≤
      (N : ℝ) - 1 / ((M : ℝ) - 1) := by
  let v := (unbiasedProcess N M hM β).stateAtStep u ω N
  obtain ⟨a, o, hao⟩ := exists_eq_maxEntry v.val
  obtain ⟨z, hz⟩ := unbiasedStateSpace_entry_eq_div hM v.mem a o
  have hMsub := m_sub_one_pos hM
  have hz_int : z < (N : ℤ) * ((M : ℤ) - 1) := by
    exact_mod_cast (div_lt_iff₀ hMsub).mp (hz ▸ (prop2 hM β u hω a o).2)
  have hz_le : (z : ℝ) ≤ (N : ℝ) * ((M : ℝ) - 1) - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt hz_int
  rw [← hao, hz, div_le_iff₀ hMsub]
  calc (z : ℝ) ≤ (N : ℝ) * ((M : ℝ) - 1) - 1 := hz_le
    _ = ((N : ℝ) - 1 / ((M : ℝ) - 1)) * ((M : ℝ) - 1) := by field_simp [hMsub.ne']

/-- Zero-indexed first repeat step `\tau(u) - 1 \in \{1, \dots, N\}` where an actor expresses
an opinion for the second time (so `firstRepeatStep + 1 = \tau(u) \in \{2, \dots, N + 1\}`). -/
noncomputable def firstRepeatStep {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) : ℕ :=
  Nat.find (exists_repeat_mark fun k ↦ ((unbiasedProcess N M hM β).markAtStep u ω k).1)

theorem firstRepeatStep_ge_one {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) : 1 ≤ firstRepeatStep hM β u ω :=
  (Nat.find_spec (exists_repeat_mark fun k ↦ ((unbiasedProcess N M hM β).markAtStep u ω k).1)).1

theorem firstRepeatStep_le {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) : firstRepeatStep hM β u ω ≤ N :=
  (Nat.find_spec (exists_repeat_mark fun k ↦ ((unbiasedProcess N M hM β).markAtStep u ω k).1)).2.1

theorem exists_eq_markAtStep_firstRepeatStep {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) :
    ∃ i < firstRepeatStep hM β u ω, ((unbiasedProcess N M hM β).markAtStep u ω i).1 =
      ((unbiasedProcess N M hM β).markAtStep u ω (firstRepeatStep hM β u ω)).1 :=
  (Nat.find_spec (exists_repeat_mark fun k ↦ ((unbiasedProcess N M hM β).markAtStep u ω k).1)).2.2

theorem markAtStep_injOn_lt_firstRepeatStep {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) :
    ∀ i k, i < k → k < firstRepeatStep hM β u ω →
      ((unbiasedProcess N M hM β).markAtStep u ω i).1 ≠
        ((unbiasedProcess N M hM β).markAtStep u ω k).1 := by
  intro i k hik hk heq
  exact Nat.find_min (exists_repeat_mark fun m ↦ ((unbiasedProcess N M hM β).markAtStep u ω m).1)
    hk ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hik, (firstRepeatStep_le hM β u ω).trans' hk.le,
      i, hik, heq⟩

private theorem entry_diff_of_unmarked {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (o : Fin M)
    {t K : ℕ} (htK : t + 2 ≤ K)
    (h1 : ∀ s, t + 1 ≤ s → s < K → ((unbiasedProcess N M hM β).markAtStep u ω s).1 ≠
        ((unbiasedProcess N M hM β).markAtStep u ω t).1)
    (h2 : ∀ s, t + 2 ≤ s → s < K → ((unbiasedProcess N M hM β).markAtStep u ω s).1 ≠
        ((unbiasedProcess N M hM β).markAtStep u ω (t + 1)).1) :
    ((unbiasedProcess N M hM β).stateAtStep u ω K).val
        ((unbiasedProcess N M hM β).markAtStep u ω t).1 o ≤
      ((unbiasedProcess N M hM β).stateAtStep u ω K).val
        ((unbiasedProcess N M hM β).markAtStep u ω (t + 1)).1 o + 1 := by
  let P := unbiasedProcess N M hM β
  let S : ℕ → Matrix (Fin N) (Fin M) ℝ := fun k ↦ (P.stateAtStep u ω k).val
  let a0 := (P.markAtStep u ω t).1; let a1 := (P.markAtStep u ω (t + 1)).1
  have ha12 : a1 ≠ a0 := h1 (t + 1) le_rfl (by omega)
  have hbase : S (t + 2) a0 o - S (t + 2) a1 o ≤ 1 := by
    have hz1 : S (t + 1) a0 o = 0 := by
      dsimp [S, a0]; rw [unbiased_stateAtStep_succ, piOp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    dsimp [S, a0, a1] at hz1 ⊢
    rw [unbiased_stateAtStep_succ, piOp_apply, piOp_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha12.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hz1]
    have hpos := one_div_sub_pos hM; split_ifs <;> linarith
  have hinv : ∀ d : ℕ, t + 2 + d ≤ K →
      S (t + 2 + d) a0 o - S (t + 2 + d) a1 o = S (t + 2) a0 o - S (t + 2) a1 o := fun d ↦ by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd; have hd1 := (h1 (t + 2 + d) (by omega) (by omega)).symm
      have hd2 := (h2 (t + 2 + d) (by omega) (by omega)).symm
      dsimp [S, a0, a1, P] at hd1 hd2 ⊢
      rw [← Nat.add_assoc, unbiased_stateAtStep_succ, piOp_apply, piOp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd1, ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
      by_cases ho : o = ((unbiasedProcess N M hM β).markAtStep u ω (t + 2 + d)).2
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd ho h]; linarith [ih (by omega)]
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h ho]; linarith [ih (by omega)]
  have hK := hinv (K - (t + 2)) (by omega); rw [Nat.add_sub_cancel' htK] at hK; linarith

/-- Appendix Lemma 19: on the greedy event at step `firstRepeatStep`, the
state after the first actor repetition belongs to `⋃ o, stSet N M o`. -/
theorem appendix_lemma1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) {ω : JumpClockSpace (Fin N × Fin M)}
    (hω : ω ∈ greedyEvent hM β u (firstRepeatStep hM β u ω)) :
    ((unbiasedProcess N M hM β).stateAtStep u ω (firstRepeatStep hM β u ω + 1)).val ∈
      ⋃ o : Fin M, stSet N M o := by
  let P := unbiasedProcess N M hM β; let j := firstRepeatStep hM β u ω
  let v := P.stateAtStep u ω j; let A := fun k ↦ (P.markAtStep u ω k).1
  let O := fun k ↦ (P.markAtStep u ω k).2; let o : Fin M := O j
  have hj1 : 1 ≤ j := firstRepeatStep_ge_one hM β u ω
  have hjN : j ≤ N := firstRepeatStep_le hM β u ω
  obtain ⟨i₀, hi₀j, hi₀eq⟩ := exists_eq_markAtStep_firstRepeatStep hM β u ω
  have hgreedy : v.val (A j) o = maxEntry v.val := isGreedyPair_iff.mp (mem_greedyEvent_iff.mp hω)
  let m : ℝ := maxEntry v.val
  have hm0 : 0 ≤ m := maxEntry_nonneg (mem_unbiasedStateSpace_iff.mp v.mem).2.1
  refine Set.mem_iUnion.mpr ⟨o, mem_stSet_iff.mpr ⟨(P.stateAtStep u ω (j + 1)).mem, ?_⟩⟩
  rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
  · have hv0 : v.val = 0 := by
      ext b p; exact (Finset.sum_eq_zero_iff_of_nonpos fun q _ ↦
        (le_maxEntry v.val b q).trans_eq hm_zero.symm).mp
        ((mem_unbiasedStateSpace_iff.mp v.mem).2.2 b) p (mem_univ p)
    let b₀ : Fin N := ⟨if (A j).1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hb₀ : b₀ ≠ A j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [b₀] at hv; split_ifs at hv <;> omega
    refine ⟨0, 1, fun _ ↦ b₀, isStSetWitness_iff.mpr ⟨le_rfl, one_pos, le_rfl, by omega,
      fun x y _ ↦ Subsingleton.elim x y, fun _ ↦ ?_, fun b p hpo ↦ ?_⟩⟩
    · rw [unbiased_stateAtStep_succ, piOp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      change v.val b₀ o + 1 ≥ _; rw [hv0]; norm_num
    · rw [unbiased_stateAtStep_succ, piOp_apply]
      have hvb : v.val b p = 0 := congrFun (congrFun hv0 b) p
      have h1 := one_div_sub_le_one hM; have hpos := one_div_sub_pos hM
      by_cases hba : b = A j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpo, hvb]; linarith
  · have hi₀_lt : i₀ + 1 < j := by
      by_contra hge
      have hreset : v.val (A j) o = 0 := by
        dsimp [v, A]; rw [← hi₀eq, ← show i₀ + 1 = j by omega, unbiased_stateAtStep_succ,
          piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      linarith [hgreedy.symm.trans hreset]
    have hm_ge_one : 1 ≤ m := by
      have h1 :=
        markAtStep_injOn_lt_firstRepeatStep hM β u ω (j - 2) (j - 1) (by omega) (by omega)
      have hz : (P.stateAtStep u ω (j - 1)).val (A (j - 2)) (O (j - 1)) = 0 := by
        rw [show j - 1 = (j - 2) + 1 by omega, unbiased_stateAtStep_succ, piOp_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hstep : (P.stateAtStep u ω ((j - 1) + 1)).val (A (j - 2)) (O (j - 1)) = 1 := by
        rw [unbiased_stateAtStep_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hz]; norm_num
      have hst : v.val (A (j - 2)) (O (j - 1)) = 1 := by
        simpa [v, show (j - 1) + 1 = j by omega] using hstep
      exact hst.symm.trans_le (le_maxEntry v.val _ _)
    have hm_le : m ≤ (N : ℝ) - 1 := by
      have hreset : ∀ p : Fin M, (P.stateAtStep u ω (i₀ + 1)).val (A j) p = 0 := fun p ↦ by
        rw [unbiased_stateAtStep_succ, piOp_apply]; dsimp [A] at hi₀eq ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀eq.symm h]
      have hle := unbiased_entry_le_of_zero hM β u ω (i₀ + 1) (A j) hreset (j - (i₀ + 1)) o
      rw [Nat.add_sub_cancel' hi₀_lt.le] at hle
      have hsub : ((j - (i₀ + 1) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j - (i₀ + 1) ≤ N - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hsub
      exact (hgreedy.symm.trans_le (le_abs_self _)).trans (hle.trans hsub)
    let k : ℕ := Nat.floor m; let r : ℝ := m - (k : ℝ)
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hm_ge_one)
    have hkN : k ≤ N - 1 := Nat.floor_le_of_le
      (by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; exact hm_le)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hm0)
    have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one m)
    let L : ℕ := j - 1 - i₀; have hL1 : 1 ≤ L := by omega
    let g : ℕ → ℝ := fun s ↦ v.val (A (j - 1 - s)) o
    have hg0 : g 0 = 0 := by
      have h : (P.stateAtStep u ω ((j - 1) + 1)).val (A (j - 1)) o = 0 := by
        rw [unbiased_stateAtStep_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simpa [g, v, show (j - 1) + 1 = j by omega] using h
    have hgL : g L = m := by
      dsimp [g]; rw [show j - 1 - L = i₀ by omega]
      dsimp [A] at hi₀eq ⊢; rw [hi₀eq]; exact hgreedy
    have hg_step : ∀ s < L, g (s + 1) ≤ g s + 1 := fun s hs ↦ by
      dsimp [g]; rw [show j - 1 - s = (j - 1 - (s + 1)) + 1 by omega]
      exact entry_diff_of_unmarked hM β u ω o (by omega)
        (fun s' _ hs2 ↦ (markAtStep_injOn_lt_firstRepeatStep hM β u ω
          (j - 1 - (s + 1)) s' (by omega) hs2).symm)
        (fun s' _ hs2 ↦ (markAtStep_injOn_lt_firstRepeatStep hM β u ω
          (j - 1 - (s + 1) + 1) s' (by omega) hs2).symm)
    have hstep_choice : ∀ ℓ : Fin k, ∃ s : ℕ, s < L ∧
        (ℓ.1 : ℝ) + r ≤ g s ∧ g s < (ℓ.1 : ℝ) + 1 + r := fun ℓ ↦ by
      let T : ℝ := (ℓ.1 : ℝ) + r
      by_cases hT0 : T = 0
      · exact ⟨0, hL1, by rw [hg0]; linarith, by rw [hg0]; linarith⟩
      · have hTpos : 0 < T := lt_of_le_of_ne (by positivity) (Ne.symm hT0)
        have hlk : (ℓ.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast ℓ.2
        have hTL : T < g L := by rw [hgL, show m = (k : ℝ) + r by ring]; linarith
        have hex : ∃ s : ℕ, s ≤ L ∧ T ≤ g s := ⟨L, le_rfl, hTL.le⟩
        let s := Nat.find hex; have hs_spec := Nat.find_spec hex
        have hs0 : s ≠ 0 := fun h0 ↦ by
          have hs2 := hs_spec.2; change T ≤ g s at hs2; rw [h0, hg0] at hs2; linarith
        have hs_prev : g (s - 1) < T := by
          by_contra hge; exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hs0) Nat.one_pos)
            ⟨(Nat.sub_le s 1).trans hs_spec.1, not_lt.mp hge⟩
        have hs_step := hg_step (s - 1) (by omega)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)] at hs_step
        have hlt_top : g s < (ℓ.1 : ℝ) + 1 + r := by linarith
        have hs_lt : s < L := lt_of_le_of_ne hs_spec.1 fun heq ↦ by
          have h1 : g L < (ℓ.1 : ℝ) + 1 + r := heq ▸ hlt_top
          rw [hgL, show m = (k : ℝ) + r by ring] at h1; linarith
        exact ⟨s, hs_lt, hs_spec.2, hlt_top⟩
    choose s hs_lt hs_lo hs_hi using hstep_choice
    let a : Fin k → Fin N := fun ℓ ↦ A (j - 1 - s ℓ)
    refine ⟨r, k, a, isStSetWitness_iff.mpr
      ⟨hr0, hr1, hk1, hkN, ?_, fun ℓ ↦ ?_, fun b p hpo ↦ ?_⟩⟩
    · intro ℓ₁ ℓ₂ heq
      have hs_eq : s ℓ₁ = s ℓ₂ := by
        by_contra hne_s; have h1 := hs_lt ℓ₁; have h2 := hs_lt ℓ₂
        rcases lt_or_gt_of_ne (by omega : j - 1 - s ℓ₁ ≠ j - 1 - s ℓ₂) with hlt | hlt
        · exact markAtStep_injOn_lt_firstRepeatStep hM β u ω _ _ hlt (by omega) heq
        · exact markAtStep_injOn_lt_firstRepeatStep hM β u ω _ _ hlt (by omega) heq.symm
      by_contra hne_ℓ; rcases lt_or_gt_of_ne hne_ℓ with hlt | hlt
      · have := hs_hi ℓ₁; have := hs_lo ℓ₂; rw [hs_eq] at *; exact absurd
          (by exact_mod_cast hlt : (ℓ₁.1 : ℝ) + 1 ≤ (ℓ₂.1 : ℝ)) (by linarith)
      · have := hs_hi ℓ₂; have := hs_lo ℓ₁; rw [hs_eq] at *; exact absurd
          (by exact_mod_cast hlt : (ℓ₂.1 : ℝ) + 1 ≤ (ℓ₁.1 : ℝ)) (by linarith)
    · have hane : a ℓ ≠ A j := by
        dsimp [a, A] at hi₀eq ⊢; rw [← hi₀eq]
        exact (markAtStep_injOn_lt_firstRepeatStep hM β u ω i₀ (j - 1 - s ℓ)
          (by have := hs_lt ℓ; omega) (by omega)).symm
      rw [unbiased_stateAtStep_succ, piOp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hane, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have := hs_lo ℓ; dsimp [g, v, a] at this ⊢; linarith
    · rw [unbiased_stateAtStep_succ, piOp_apply]
      have h1 := one_div_sub_le_one hM; have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      by_cases hba : b = A j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_eq_right_iff.mpr fun h ↦ absurd h hpo]
        have hle : v.val b p ≤ m := le_maxEntry v.val b p
        have hm_eq : m = (k : ℝ) + r := by ring
        dsimp [v, m] at hle hm_eq; linarith

/-! ### Disproof of Appendix Lemma 20 -/

private noncomputable def markPathEvent {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) : Set (JumpClockSpace ι) :=
  {ω | ∀ j : Fin L.length, M.markAtStep u ω j.1 = L[j]}

private theorem measurableSet_markPathEvent {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) : MeasurableSet (markPathEvent M u L) := by
  let _ : MeasurableSpace ι := ⊤
  rw [show markPathEvent M u L =
      ⋂ j : Fin L.length, {ω | M.markAtStep u ω j.1 = L[j]} by ext ω; simp [markPathEvent]]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton _).preimage (M.measurable_markAtStep u j.1)

private theorem pos_measure_markPathEvent {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) :
    0 < markJumpClockMeasure ι (markPathEvent M u L) := by
  induction L generalizing u with
  | nil =>
    rw [show markPathEvent M u [] = Set.univ by ext ω; simp [markPathEvent], measure_univ]
    exact zero_lt_one
  | cons i₀ L' ih =>
    let F : Set (JumpClockSpace ι) := {ω | M.stepMark u (ω 0) = i₀}
    let B : Set (JumpClockSpace ι) := markPathEvent M (M.step i₀ u) L'
    have hF_pre : IsPrefixMeasurableSet 1 F := isPrefixMeasurableSet_iff.mpr
      ⟨(fun p : Fin 1 → ι → ℝ ↦ p 0) ⁻¹' {w | M.stepMark u w = i₀},
        (M.measurableSet_stepMark_eq u i₀).preimage (measurable_pi_apply 0), rfl⟩
    have hEq : markPathEvent M u (i₀ :: L') = F ∩ shiftJumpClock 1 ⁻¹' B := by
      ext ω
      simp only [markPathEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, F, B]
      refine ⟨fun h ↦ ?_, fun ⟨h0, htail⟩ j ↦ ?_⟩
      · have h0 : M.stepMark u (ω 0) = i₀ := by simpa using h ⟨0, by simp⟩
        refine ⟨h0, fun j ↦ ?_⟩
        have hst1 : M.stateAtStep u ω 1 = M.step i₀ u := by
          simp [MarkJumpProcess.stateAtStep_succ, h0]
        rw [← hst1, M.markAtStep_shiftJumpClock]; exact h ⟨j.1 + 1, by simp⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · simpa [MarkJumpProcess.markAtStep_apply] using h0
        · have hst1 : M.stateAtStep u ω 1 = M.step i₀ u := by
            simp [MarkJumpProcess.stateAtStep_succ, h0]
          have hk := htail k; rwa [← hst1, M.markAtStep_shiftJumpClock] at hk
    rw [hEq, markJumpClockMeasure_inter_preimage_shiftJumpClock hF_pre
      (measurableSet_markPathEvent M _ L')]
    have hF_pos : 0 < markJumpClockMeasure ι F := by
      rw [show F = (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark u w = i₀} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq u i₀),
        (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq,
        M.jumpClockStepMeasure_stepMark_eq u i₀, ENNReal.ofReal_pos]
      exact div_pos (M.rate_pos u i₀) (M.totalRate_pos u)
    exact ENNReal.mul_pos hF_pos.ne' (ih _).ne'

private theorem stateAtStep_of_mem_markPathEvent {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) {ω : JumpClockSpace ι}
    (hω : ω ∈ markPathEvent M u L) :
    ∀ k ≤ L.length, M.stateAtStep u ω k = (L.take k).foldl (fun s i ↦ M.step i s) u := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk; rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
      ih (by omega), hω ⟨k, hk⟩, List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl

private noncomputable def s0Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![5 / 3, -1 / 3, -2 / 3, -2 / 3], ![-4, 4 / 3, 4 / 3, 4 / 3]]
private noncomputable def s1Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1, -1 / 3, -1 / 3, -1 / 3], ![0, 0, 0, 0], ![-3, 1, 1, 1]]
private noncomputable def s2Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![2 / 3, 2 / 3, -2 / 3, -2 / 3], ![-1 / 3, 1, -1 / 3, -1 / 3], ![0, 0, 0, 0]]
private noncomputable def s3Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1 / 3, 5 / 3, -1, -1], ![0, 0, 0, 0], ![-1 / 3, 1, -1 / 3, -1 / 3]]
private noncomputable def s4Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![-1 / 3, 1, -1 / 3, -1 / 3], ![-2 / 3, 2, -2 / 3, -2 / 3]]
private noncomputable def s5Val : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![-1 / 3, 1, -1 / 3, -1 / 3], ![-2 / 3, 2, -2 / 3, -2 / 3], ![0, 0, 0, 0]]

private theorem appendixLemma2Counterexample_mem : s0Val ∈ unbiasedStateSpace 3 4 := by
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun a o ↦ ?_, ?_, fun a ↦ ?_⟩
  · have h53 : ((2 : ℤ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1) * ((-1 : ℤ) : ℝ) = 5 / 3 := by norm_num
    have hm1 : ((0 : ℤ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1) * ((-1 : ℤ) : ℝ) = -1 / 3 := by norm_num
    have hm2 : ((0 : ℤ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1) * ((-2 : ℤ) : ℝ) = -2 / 3 := by norm_num
    have h43 : ((1 : ℤ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1) * ((1 : ℤ) : ℝ) = 4 / 3 := by norm_num
    fin_cases a
    · fin_cases o <;> exact ⟨0, 0, by simp [s0Val]⟩
    · fin_cases o
      · exact ⟨2, -1, by rw [h53]; simp [s0Val]⟩
      · exact ⟨0, -1, by rw [hm1]; simp [s0Val]⟩
      · exact ⟨0, -2, by rw [hm2]; simp [s0Val]⟩
      · exact ⟨0, -2, by rw [hm2]; simp [s0Val]⟩
    · fin_cases o
      · exact ⟨-4, 0, by simp [s0Val]⟩
      all_goals exact ⟨1, 1, by rw [h43]; simp [s0Val]⟩
  · refine (minRowNorm_eq_zero_iff _).mpr ⟨0, fun o ↦ ?_⟩; fin_cases o <;> simp [s0Val]
  · fin_cases a <;> simp [s0Val, Fin.sum_univ_four] <;> norm_num

/-- Concrete `3 × 4` counterexample state in `S^0` refuting
Appendix Lemma 20. -/
noncomputable def appendixLemma2Counterexample : UnbiasedState 3 4 :=
  ⟨s0Val, appendixLemma2Counterexample_mem⟩

theorem appendix_lemma2_nonvacuous :
    appendixLemma2Counterexample.val ∈ stSet 3 4 0 ∧
      IsStSetWitness 0 appendixLemma2Counterexample.val (2 / 3) 1 (fun _ ↦ 1) := by
  have hw : IsStSetWitness 0 appendixLemma2Counterexample.val (2 / 3) 1 (fun _ ↦ 1) := by
    refine isStSetWitness_iff.mpr ⟨by norm_num, by norm_num, le_rfl, by norm_num,
      fun x y _ ↦ Subsingleton.elim x y, fun j ↦ ?_, fun b p hp ↦ ?_⟩
    · fin_cases j; simp [appendixLemma2Counterexample, s0Val]; norm_num
    · fin_cases b <;> fin_cases p <;> simp [appendixLemma2Counterexample, s0Val] at hp ⊢ <;>
        norm_num
  exact ⟨mem_stSet_iff.mpr ⟨appendixLemma2Counterexample.mem, ⟨2 / 3, 1, fun _ ↦ 1, hw⟩⟩, hw⟩

/-- Standard-axioms disproof of Appendix Lemma 20: starting from
`appendixLemma2Counterexample ∈ S^0` (`n(u) = 1`), the 5-step greedy event has strictly positive
probability of reaching `L^1 ⊂ C^1`, which is disjoint from `C^0`. -/
theorem appendix_lemma2_false (β : ℝ) (r : ℝ) (n : ℕ) (a : Fin n → Fin 3)
    (hw : IsStSetWitness 0 appendixLemma2Counterexample.val r n a) :
    0 < markJumpClockMeasure (Fin 3 × Fin 4)
      ((⋂ j < (4 - 1) * (n + 1) - 1,
          greedyEvent (by norm_num : 2 ≤ 4) β appendixLemma2Counterexample j) ∩
        {ω | ((unbiasedProcess 3 4 (by norm_num) β).stateAtStep appendixLemma2Counterexample ω
          ((4 - 1) * (n + 1) - 1)).val ∉ consensusSet 3 4 0}) := by
  have hn1 : n = 1 := by
    rcases isStSetWitness_iff.mp hw with ⟨_, _, hn1, hn2, _, ha_bound, _⟩
    by_contra hne; have hn_eq2 : n = 2 := by omega
    subst hn_eq2; have h2 := ha_bound 1; have ha1 := (a 1).2
    have hlt : appendixLemma2Counterexample.val (a 1) 0 < 2 := by
      rcases (by omega : (a 1).1 = 0 ∨ (a 1).1 = 1 ∨ (a 1).1 = 2) with h | h | h
      · rw [show a 1 = 0 from Fin.ext h]; simp [appendixLemma2Counterexample, s0Val]
      · rw [show a 1 = 1 from Fin.ext h]; simp [appendixLemma2Counterexample, s0Val]; norm_num
      · rw [show a 1 = 2 from Fin.ext h]; simp [appendixLemma2Counterexample, s0Val]; norm_num
    simp at h2; linarith
  subst hn1; norm_num only
  have hs01 : piOp (1 : Fin 3) (0 : Fin 4) s0Val = s1Val := by
    ext b p; rw [piOp_apply]; fin_cases b <;> fin_cases p <;> simp [s0Val, s1Val] <;> norm_num
  have hs12 : piOp (2 : Fin 3) (1 : Fin 4) s1Val = s2Val := by
    ext b p; rw [piOp_apply]; fin_cases b <;> fin_cases p <;> simp [s1Val, s2Val] <;> norm_num
  have hs23 : piOp (1 : Fin 3) (1 : Fin 4) s2Val = s3Val := by
    ext b p; rw [piOp_apply]; fin_cases b <;> fin_cases p <;> simp [s2Val, s3Val] <;> norm_num
  have hs34 : piOp (0 : Fin 3) (1 : Fin 4) s3Val = s4Val := by
    ext b p; rw [piOp_apply]; fin_cases b <;> fin_cases p <;> simp [s3Val, s4Val] <;> norm_num
  have hs45 : piOp (2 : Fin 3) (1 : Fin 4) s4Val = s5Val := by
    ext b p; rw [piOp_apply]; fin_cases b <;> fin_cases p <;> simp [s4Val, s5Val] <;> norm_num
  let L : List (Fin 3 × Fin 4) := [(1, 0), (2, 1), (1, 1), (0, 1), (2, 1)]
  let P := unbiasedProcess 3 4 (by norm_num : 2 ≤ 4) β
  let cx := appendixLemma2Counterexample
  have hsub : markPathEvent P cx L ⊆
      (⋂ j < 5, greedyEvent (by norm_num : 2 ≤ 4) β cx j) ∩
        {ω | (P.stateAtStep cx ω 5).val ∉ consensusSet 3 4 0} := by
    intro ω hω
    have hfold : ∀ (k : ℕ) (s : UnbiasedState 3 4) (l : List (Fin 3 × Fin 4)),
        ((l.take k).foldl (fun x i ↦ P.step i x) s).val =
          (l.take k).foldl (fun m i ↦ piOp i.1 i.2 m) s.val := fun k s l ↦ by
      induction l.take k generalizing s with
      | nil => rfl
      | cons hd tl ih =>
        rw [List.foldl_cons, List.foldl_cons, ih (P.step hd s),
          show (P.step hd s).val = piOp hd.1 hd.2 s.val by
            simp [P, unbiasedProcess_step, val_unbiasedStep]]
    have hstep_val : ∀ k ≤ 5, (P.stateAtStep cx ω k).val =
        (L.take k).foldl (fun m i ↦ piOp i.1 i.2 m) s0Val := fun k hk ↦
      (congrArg UnbiasedState.val (stateAtStep_of_mem_markPathEvent P cx L hω k hk)).trans
        (hfold k _ L)
    have hv5 : (P.stateAtStep cx ω 5).val = s5Val := by
      simpa [L, List.take, hs01, hs12, hs23, hs34, hs45] using hstep_val 5 le_rfl
    refine ⟨?_, ?_⟩
    · rw [Set.mem_iInter]; intro j; rw [Set.mem_iInter]; intro hj
      rw [mem_greedyEvent_iff, isGreedyPair_iff_forall_le, hω ⟨j, hj⟩]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
        rfl | rfl | rfl | rfl | rfl <;> intro x y
      · rw [show (P.stateAtStep cx ω 0).val = s0Val from hstep_val 0 (by omega)]
        fin_cases x <;> fin_cases y <;> simp [L, s0Val] <;> norm_num
      · rw [show (P.stateAtStep cx ω 1).val = s1Val by
          simpa [L, List.take, hs01] using hstep_val 1 (by omega)]
        fin_cases x <;> fin_cases y <;> simp [L, s1Val] <;> norm_num
      · rw [show (P.stateAtStep cx ω 2).val = s2Val by
          simpa [L, List.take, hs01, hs12] using hstep_val 2 (by omega)]
        fin_cases x <;> fin_cases y <;> simp [L, s2Val] <;> norm_num
      · rw [show (P.stateAtStep cx ω 3).val = s3Val by
          simpa [L, List.take, hs01, hs12, hs23] using hstep_val 3 (by omega)]
        fin_cases x <;> fin_cases y <;> simp [L, s3Val] <;> norm_num
      · rw [show (P.stateAtStep cx ω 4).val = s4Val by
          simpa [L, List.take, hs01, hs12, hs23, hs34] using hstep_val 4 (by omega)]
        fin_cases x <;> fin_cases y <;> simp [L, s4Val] <;> norm_num
    · have hladder : (P.stateAtStep cx ω 5).val ∈ ladderSet 3 4 1 := by
        refine mem_ladderSet_iff.mpr ⟨(P.stateAtStep cx ω 5).mem,
          ⟨Equiv.addRight (1 : Fin 3), fun x ↦ ?_⟩, fun x p hp ↦ ?_⟩
        · rw [hv5]; fin_cases x <;> simp [s5Val]
        · rw [hv5]; fin_cases x <;> fin_cases p <;> simp [s5Val] at hp ⊢ <;> norm_num
      exact Set.disjoint_right.mp (consensusSet_disjoint_otherConsensusSet 3 4 0)
        (mem_otherConsensusSet_iff.mpr ⟨1, by decide,
          ladderSet_subset_consensusSet (by norm_num) (by norm_num) 1 hladder⟩)
  exact (pos_measure_markPathEvent P cx L).trans_le (MeasureTheory.measure_mono hsub)

/-! ### Unbiased ladder convergence (`prop3`), geometric lower bound (`prop4`), and Bernoulli -/

/-- A greedy transition from any ladder state in `\mathcal{L}^o` remains in `\mathcal{L}^o`. -/
theorem unbiasedLadder_greedy_closed {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hu : u ∈ ladderSet N M o)
    {a : Fin N} {p : Fin M} (hg : IsGreedyPair u (a, p)) :
    piOp a p u ∈ ladderSet N M o := by
  rcases mem_ladderSet_iff.mp hu with ⟨huS, ⟨f, hf⟩, hother⟩
  have hMpos := m_sub_one_pos hM; have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let aMax : Fin N := f.symm ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩
  have hmax : maxEntry u = (N : ℝ) - 1 := by
    refine le_antisymm (maxEntry_le_iff.mpr fun b q ↦ ?_) ?_
    · by_cases hq : q = o
      · subst hq; rw [hf b, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
        exact_mod_cast Nat.le_pred_of_lt (f b).2
      · rw [hother b q hq, hf b]
        have hnp : -((f b : ℕ) : ℝ) / ((M : ℝ) - 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hMpos.le
        linarith
    · have haMax : u aMax o = (N : ℝ) - 1 := by
        rw [hf aMax, Equiv.apply_symm_apply, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      exact haMax ▸ le_maxEntry u aMax o
  have hpeq : p = o := by
    by_contra hne; have hv := (isGreedyPair_iff.mp hg).trans hmax; rw [hother a p hne, hf a] at hv
    have hnp : -((f a : ℕ) : ℝ) / ((M : ℝ) - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hMpos.le
    linarith
  subst hpeq
  have hfa : (f a).1 = N - 1 := (Nat.cast_injective (R := ℝ)) <| by
    have hv := (isGreedyPair_iff.mp hg).trans hmax
    rw [hf a] at hv; rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  refine mem_ladderSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM huS a p,
    ⟨f.trans (Equiv.addRight ⟨1, by omega⟩), fun b ↦ ?_⟩, fun b q hqp ↦ ?_⟩
  · simp only [Equiv.trans_apply, Equiv.coe_addRight, piOp_apply, ite_true]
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
    · subst hba; simp [piOp_apply]
    · simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
      rw [hother b q hqp]; field_simp [hMpos.ne']; ring

private theorem unbiased_offColMax_greedy_step {N M : ℕ} [NeZero N] [NeZero M]
    {v : Matrix (Fin N) (Fin M) ℝ} {o o' : Fin M} {a : Fin N} (hg : IsGreedyPair v (a, o')) :
    offColMax (piOp a o' v) o' ≤ max 0 (offColMax v o - 1 / ((M : ℝ) - 1)) := by
  refine (offColMax_le_iff (le_max_left _ _)).mpr fun b p hpo' ↦ ?_
  simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpo']
  split_ifs
  · exact le_max_left _ _
  · have hle : v b p ≤ offColMax v o := by
      by_cases hoo' : o' = o
      · exact le_offColMax v o (hoo' ▸ hpo')
      · exact (le_maxEntry v b p).trans ((isGreedyPair_iff.mp hg).symm.trans_le
          (le_offColMax v o hoo'))
    exact le_trans (by linarith) (le_max_right _ _)

private theorem unbiased_consensus_greedy_step {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ consensusSet N M o)
    {a : Fin N} {p : Fin M} (hg : IsGreedyPair v (a, p)) :
    p = o ∧ piOp a p v ∈ consensusSet N M o := by
  rcases mem_consensusSet_iff.mp hv with ⟨hvS, hvne, hpos, hneg⟩
  have hmax_pos : 0 < maxEntry v := by
    by_contra hle; push Not at hle; apply hvne; ext b q
    exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ (le_maxEntry v b r).trans hle).mp
      ((mem_unbiasedStateSpace_iff.mp hvS).2.2 b) q (mem_univ q)
  have hpo : p = o := by by_contra hne; linarith [isGreedyPair_iff.mp hg, hneg a p hne]
  refine ⟨hpo, ?_⟩; subst hpo
  have hv'ne : piOp a p v ≠ 0 := fun h0 ↦ by
    let b₀ : Fin N := ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hb₀ : b₀ ≠ a := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [b₀] at hv; split_ifs at hv <;> omega
    have he2 := congrArg (fun m ↦ m b₀ p) h0
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb₀, ite_true,
      Matrix.zero_apply] at he2; linarith [hpos b₀]
  refine mem_consensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hvS a p, hv'ne,
    fun b ↦ by simp only [piOp_apply]; split_ifs <;> linarith [hpos b], fun b q hqp ↦ ?_⟩
  have hpos_M := one_div_sub_pos hM
  simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  split_ifs <;> linarith [hneg b q hqp]

private theorem unbiased_consensus_to_ladder {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M))
    (k₀ : ℕ) (o : Fin M)
    (hk₀ : ((unbiasedProcess N M hM β).stateAtStep u ω k₀).val ∈ consensusSet N M o)
    (hω : ∀ j < N, ω ∈ greedyEvent hM β u (k₀ + j)) :
    ((unbiasedProcess N M hM β).stateAtStep u ω (k₀ + N)).val ∈ ladderSet N M o := by
  let P := unbiasedProcess N M hM β
  let S : ℕ → Matrix (Fin N) (Fin M) ℝ := fun k ↦ (P.stateAtStep u ω k).val
  let A : ℕ → Fin N := fun k ↦ (P.markAtStep u ω k).1
  let O : ℕ → Fin M := fun k ↦ (P.markAtStep u ω k).2
  have hS_succ (k) : S (k + 1) = piOp (A k) (O k) (S k) := unbiased_stateAtStep_succ hM β u ω k
  have hstep : ∀ t ≤ N, S (k₀ + t) ∈ consensusSet N M o ∧
      (∀ j < t, O (k₀ + j) = o) ∧ (∀ i j, i < j → j < t → A (k₀ + i) ≠ A (k₀ + j)) := by
    intro t; induction t with
    | zero => intro _; exact ⟨hk₀, fun j hj ↦ by omega, fun i j _ hj ↦ by omega⟩
    | succ t ih =>
      intro ht; obtain ⟨hcons, hop, hinj⟩ := ih (by omega)
      have hg := mem_greedyEvent_iff.mp (hω t (by omega))
      obtain ⟨ht_o, hcons'⟩ := unbiased_consensus_greedy_step hN hM hcons hg
      have hsucc : S (k₀ + (t + 1)) ∈ consensusSet N M o := by
        rw [← Nat.add_assoc, hS_succ]; exact hcons'
      refine ⟨hsucc, fun j hj ↦ ?_, fun i j hij hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        · exact hop j hlt
        · rw [heq_j]; exact ht_o
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
        · exact hinj i j hij hlt
        · rw [heq_j] at hij; rw [heq_j]; intro heq
          let S_seen : Finset (Fin N) := (Finset.range t).image fun m ↦ A (k₀ + m)
          have hcard : S_seen.card < Fintype.card (Fin N) := by
            rw [Fintype.card_fin]
            exact (Finset.card_image_le.trans (Finset.card_range t).le).trans_lt (by omega)
          obtain ⟨b, hb⟩ : ∃ b : Fin N, b ∉ S_seen := by
            by_contra hall; push Not at hall
            rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hcard
            exact lt_irrefl _ hcard
          have hb_ne : ∀ m < t, A (k₀ + m) ≠ b := fun m hm heqm ↦
            hb (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, heqm⟩)
          have hval_b : ∀ d ≤ t, S (k₀ + d) b o = S k₀ b o + (d : ℝ) := fun d ↦ by
            induction d with
            | zero => intro _; simp
            | succ d ihd =>
              intro hd; rw [← Nat.add_assoc, hS_succ, piOp_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h (hb_ne d (by omega)).symm,
                ite_eq_left_iff.mpr fun h ↦ absurd (hop d (by omega)).symm h, ihd (by omega)]
              push_cast; ring
          have hb_ge : (t : ℝ) ≤ S (k₀ + t) b o := by
            rw [hval_b t le_rfl]; linarith [(mem_consensusSet_iff.mp hk₀).2.2.1 b]
          have hreset : ∀ p : Fin M, S (k₀ + i + 1) (A (k₀ + t)) p = 0 := fun p ↦ by
            rw [hS_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]
          have hle_a := unbiased_entry_le_of_zero hM β u ω (k₀ + i + 1) (A (k₀ + t)) hreset
            (t - (i + 1)) (O (k₀ + t))
          rw [show k₀ + i + 1 + (t - (i + 1)) = k₀ + t by omega] at hle_a
          have ha_lt : S (k₀ + t) (A (k₀ + t)) (O (k₀ + t)) < (t : ℝ) :=
            (le_abs_self _).trans_lt (hle_a.trans_lt (by exact_mod_cast (by omega :
              t - (i + 1) < t)))
          have hmax := isGreedyPair_iff.mp hg
          linarith [le_maxEntry (S (k₀ + t)) b o]
  obtain ⟨hcons_N, hop_N, hinj_N⟩ := hstep N le_rfl
  let A_fin : Fin N → Fin N := fun j ↦ A (k₀ + j.1)
  have hinj_fin : Function.Injective A_fin := fun x y hxy ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    exacts [hinj_N x.1 y.1 hlt y.2 hxy, hinj_N y.1 x.1 hlt x.2 hxy.symm]
  let e : Fin N ≃ Fin N := Equiv.ofBijective A_fin
    ((Fintype.bijective_iff_injective_and_card A_fin).mpr ⟨hinj_fin, rfl⟩)
  have hcol : ∀ b : Fin N, ∀ d : ℕ, (e.symm b).1 + 1 + d ≤ N →
      S (k₀ + (e.symm b).1 + 1 + d) b o = (d : ℝ) ∧
      (∀ p : Fin M, p ≠ o → S (k₀ + (e.symm b).1 + 1 + d) b p = -(d : ℝ) / ((M : ℝ) - 1)) := by
    intro b d; induction d with
    | zero =>
      intro _; have hb_eq : A (k₀ + (e.symm b).1) = b := e.apply_symm_apply b
      have hz : ∀ q : Fin M, S (k₀ + (e.symm b).1 + 1) b q = 0 := fun q ↦ by
        rw [hS_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hb_eq.symm h]
      exact ⟨by simpa using hz o, fun p _ ↦ by simpa using hz p⟩
    | succ d ih =>
      intro hd; obtain ⟨ih_o, ih_p⟩ := ih (by omega)
      have hne_b : A (k₀ + ((e.symm b).1 + 1 + d)) ≠ b := fun heqm ↦ by
        have h1 : A_fin ⟨(e.symm b).1 + 1 + d, by omega⟩ = A_fin (e.symm b) :=
          heqm.trans (e.apply_symm_apply b).symm
        have hval := congrArg Fin.val (hinj_fin h1); dsimp at hval; omega
      have hop_d : O (k₀ + ((e.symm b).1 + 1 + d)) = o := hop_N ((e.symm b).1 + 1 + d) (by omega)
      refine ⟨?_, fun p hpo ↦ ?_⟩
      · rw [show k₀ + (e.symm b).1 + 1 + (d + 1) = (k₀ + ((e.symm b).1 + 1 + d)) + 1 by omega,
          hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd hop_d.symm h,
          show k₀ + ((e.symm b).1 + 1 + d) = k₀ + (e.symm b).1 + 1 + d by omega, ih_o]
        push_cast; ring
      · have hp' : p ≠ O (k₀ + ((e.symm b).1 + 1 + d)) := fun hc ↦ hpo (hc.trans hop_d)
        rw [show k₀ + (e.symm b).1 + 1 + (d + 1) = (k₀ + ((e.symm b).1 + 1 + d)) + 1 by omega,
          hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp',
          show k₀ + ((e.symm b).1 + 1 + d) = k₀ + (e.symm b).1 + 1 + d by omega, ih_p p hpo]
        have hMne := (m_sub_one_pos hM).ne'; push_cast; field_simp [hMne]; ring
  refine mem_ladderSet_iff.mpr ⟨(mem_consensusSet_iff.mp hcons_N).1,
    ⟨e.symm.trans Fin.revPerm, fun b ↦ ?_⟩, fun b p hpo ↦ ?_⟩
  · have hb := (hcol b (N - 1 - (e.symm b).1) (by omega)).1
    rw [show k₀ + (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = k₀ + N by omega] at hb
    change S (k₀ + N) b o = _; rw [hb]
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have hltN : (e.symm b).1 < N := (e.symm b).2; congr 1; omega
  · obtain ⟨hb_o, hb_p⟩ := hcol b (N - 1 - (e.symm b).1) (by omega)
    rw [show k₀ + (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = k₀ + N by omega] at hb_o hb_p
    change S (k₀ + N) b p = -S (k₀ + N) b o / ((M : ℝ) - 1); rw [hb_p p hpo, hb_o]

/-- Proposition 7: `(M + 1) * N` consecutive greedy steps from any `u ∈ S` land in
the total ladder set `L`. -/
theorem prop3 {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) {ω : JumpClockSpace (Fin N × Fin M)}
    (hω : ∀ j < (M + 1) * N, ω ∈ greedyEvent hM β u j) :
    ((unbiasedProcess N M hM β).stateAtStep u ω ((M + 1) * N)).val ∈ totalLadderSet N M := by
  let P := unbiasedProcess N M hM β
  let S : ℕ → Matrix (Fin N) (Fin M) ℝ := fun k ↦ (P.stateAtStep u ω k).val
  let A : ℕ → Fin N := fun k ↦ (P.markAtStep u ω k).1
  let O : ℕ → Fin M := fun k ↦ (P.markAtStep u ω k).2
  have hS_succ (k) : S (k + 1) = piOp (A k) (O k) (S k) := unbiased_stateAtStep_succ hM β u ω k
  have hmaxN : maxEntry (S N) ≤ (N : ℝ) - 1 / ((M : ℝ) - 1) :=
    prop2_maxEntry_le hM β u fun j hj ↦ hω j (hj.trans_le (Nat.le_mul_of_pos_left N (by omega)))
  have hMN_ge : N + 1 ≤ M * N := by have : 2 * N ≤ M * N := Nat.mul_le_mul_right N hM; omega
  have hMN_le : M * N ≤ (M + 1) * N := Nat.mul_le_mul_right N (by omega)
  have hdrop : ∀ d : ℕ, N + d ≤ M * N - 1 → offColMax (S (N + d)) (O (N + d - 1)) ≤
      max 0 ((N : ℝ) - 1 / ((M : ℝ) - 1) - (d : ℝ) / ((M : ℝ) - 1)) := by
    intro d; induction d with
    | zero =>
      intro _; have h0 : 0 ≤ maxEntry (S N) :=
        maxEntry_nonneg (mem_unbiasedStateSpace_iff.mp (P.stateAtStep u ω N).mem).2.1
      exact (offColMax_le_maxEntry h0 _).trans (hmaxN.trans (by simp))
    | succ d ih =>
      intro hd
      have hstep := unbiased_offColMax_greedy_step (o := O (N + d - 1))
        (mem_greedyEvent_iff.mp (hω (N + d) (by omega)))
      rw [← Nat.add_assoc, hS_succ]; simp only [Nat.add_sub_cancel]
      have hih := ih (by omega); have hpos := one_div_sub_pos hM
      refine hstep.trans (max_le (le_max_left _ _) ?_)
      rcases max_cases (0 : ℝ) ((N : ℝ) - 1 / ((M : ℝ) - 1) - (d : ℝ) / ((M : ℝ) - 1)) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hih; exact le_trans (by linarith) (le_max_left _ _)
      · rw [hm] at hih; refine le_trans ?_ (le_max_right _ _)
        push_cast; ring_nf at hih ⊢; linarith
  have hMN1 := hdrop (M * N - 1 - N) (by omega)
  rw [Nat.add_sub_cancel' (by omega : N ≤ M * N - 1)] at hMN1
  have hMne := (m_sub_one_pos hM).ne'
  have hzero_rhs : (N : ℝ) - 1 / ((M : ℝ) - 1) -
      ((M * N - 1 - N : ℕ) : ℝ) / ((M : ℝ) - 1) = 0 := by
    have hnat : M * N - 1 - N = (M - 1) * N - 1 := by
      rw [Nat.sub_right_comm, Nat.sub_mul, Nat.one_mul]
    have hMN_pos : 1 ≤ (M - 1) * N :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne N)))
    rw [hnat, Nat.cast_sub hMN_pos, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast; field_simp [hMne]; ring
  rw [hzero_rhs, max_self] at hMN1
  have h_off0 : offColMax (S (M * N - 1)) (O (M * N - 2)) = 0 :=
    le_antisymm (by simpa [show M * N - 1 - 1 = M * N - 2 by omega] using hMN1)
      (offColMax_nonneg _ _)
  let o_prev : Fin M := O (M * N - 2)
  have hcons_MN : ∃ o : Fin M, S (M * N) ∈ consensusSet N M o := by
    have hprevS := (P.stateAtStep u ω (M * N - 1)).mem
    by_cases h0 : S (M * N - 1) = 0
    · let o_next := O (M * N - 1); let a_next := A (M * N - 1)
      refine ⟨o_next, ?_⟩
      rw [show M * N = (M * N - 1) + 1 by omega, hS_succ]
      let b₀ : Fin N := ⟨if a_next.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hb₀ : b₀ ≠ a_next := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [b₀] at hv; split_ifs at hv <;> omega
      refine mem_consensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hprevS _ _, ?_, fun b ↦ ?_,
        fun b q hq ↦ ?_⟩
      · intro hzero; have he := congrArg (fun m ↦ m b₀ o_next) hzero
        rw [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb₀,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0] at he; norm_num at he
      · rw [piOp_apply, h0]; by_cases hba : b = a_next
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Matrix.zero_apply]; norm_num
      · have hpos := one_div_sub_pos hM
        rw [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hq, h0]
        by_cases hba : b = a_next
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba, Matrix.zero_apply]; linarith
    · have hcons_prev : S (M * N - 1) ∈ consensusSet N M o_prev := by
        refine mem_consensusSet_iff.mpr ⟨hprevS, h0, fun b ↦ ?_, fun b q hq ↦ ?_⟩
        · have hneg : ∀ q ≠ o_prev, S (M * N - 1) b q ≤ 0 := fun q hq ↦
            (le_offColMax _ o_prev hq).trans_eq h_off0
          have hsum := (mem_unbiasedStateSpace_iff.mp hprevS).2.2 b
          have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ S (M * N - 1) b q)
            (mem_univ o_prev)
          have hsum_neg : ∑ q ∈ Finset.univ.erase o_prev, S (M * N - 1) b q ≤ 0 :=
            Finset.sum_nonpos fun q hq ↦ hneg q (Finset.ne_of_mem_erase hq)
          linarith
        · exact (le_offColMax _ o_prev hq).trans_eq h_off0
      have hg := mem_greedyEvent_iff.mp (hω (M * N - 1) (by omega))
      refine ⟨o_prev, ?_⟩
      rw [show M * N = (M * N - 1) + 1 by omega, hS_succ]
      exact (unbiased_consensus_greedy_step hN hM hcons_prev hg).2
  obtain ⟨o, ho⟩ := hcons_MN
  refine mem_totalLadderSet_iff.mpr ⟨o, ?_⟩
  rw [show (M + 1) * N = M * N + N by ring]
  exact unbiased_consensus_to_ladder hN hM β u ω (M * N) o ho fun j hj ↦
    hω (M * N + j) (by rw [show (M + 1) * N = M * N + N by ring]; omega)

/-- Proposition 8: for `0 ≤ β` and any `m : ℕ`, the probability that the first `m`
steps are greedy is at least `(zetaBeta N M β) ^ m`. -/
theorem prop4 {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (u : UnbiasedState N M) (m : ℕ) :
    ENNReal.ofReal (zetaBeta N M β ^ m) ≤
      markJumpClockMeasure (Fin N × Fin M) (⋂ j ∈ Finset.range m, greedyEvent hM β u j) := by
  let P := unbiasedProcess N M hM β
  rw [show (⋂ j ∈ Finset.range m, greedyEvent hM β u j) =
      {ω | ∀ j < m, IsGreedyPair (P.stateAtStep u ω j).val (P.markAtStep u ω j)} by
    ext ω; simp [P]]
  refine MarkJumpProcess.markJumpClockMeasure_stepPred_geom P Set.univ
    (fun s i ↦ IsGreedyPair s.val i) (zetaBeta_pos N M β).le
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun s _ ↦ ?_) (Set.mem_univ u) m
  obtain ⟨a₀, o₀, hao₀⟩ := exists_eq_maxEntry s.val
  have hMsub := m_sub_one_pos hM
  have hstep_le : ∀ i : Fin N × Fin M, ¬ IsGreedyPair s.val i →
      P.rate s i ≤ Real.exp (-β / ((M : ℝ) - 1)) * P.rate s (a₀, o₀) := by
    intro ⟨b, q⟩ hnot
    have hlt : s.val b q < maxEntry s.val :=
      lt_of_le_of_ne (le_maxEntry s.val b q) (fun h ↦ hnot (isGreedyPair_iff.mpr h))
    obtain ⟨z₁, hz₁⟩ := unbiasedStateSpace_entry_eq_div hM s.mem b q
    obtain ⟨z₂, hz₂⟩ := unbiasedStateSpace_entry_eq_div hM s.mem a₀ o₀
    have hz_lt : z₁ < z₂ := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hMsub).mp (hz₁ ▸ hz₂ ▸ hao₀ ▸ hlt)
    have hz_le : (z₁ : ℝ) ≤ (z₂ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hz_lt
    have hval_le : s.val b q ≤ s.val a₀ o₀ - 1 / ((M : ℝ) - 1) := by
      rw [hz₁, hz₂, div_sub_div_same, div_le_div_iff_of_pos_right hMsub]; exact hz_le
    simp only [P, unbiasedProcess_rate, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hval_le hβ
    linarith [show -β / ((M : ℝ) - 1) + β * s.val a₀ o₀ =
      β * (s.val a₀ o₀ - 1 / ((M : ℝ) - 1)) by ring]
  have hprob := stepProb_ge_of_witness P s (fun i ↦ IsGreedyPair s.val i) (a₀, o₀)
    (isGreedyPair_iff.mpr hao₀) (Real.exp_pos _).le hstep_le
  have hzeta : zetaBeta N M β =
      1 / (1 + (Fintype.card (Fin N × Fin M) : ℝ) * Real.exp (-β / ((M : ℝ) - 1))) := by
    rw [zetaBeta_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hne : Real.exp (β / ((M : ℝ) - 1)) ≠ 0 := (Real.exp_pos _).ne'
    rw [show Real.exp (-β / ((M : ℝ) - 1)) = (Real.exp (β / ((M : ℝ) - 1)))⁻¹ by
      rw [← Real.exp_neg, neg_div]]
    push_cast; field_simp [hne]
  rwa [← hzeta] at hprob

/-- As `β → +∞`, `zetaBeta N M β → 1`. -/
theorem zetaBeta_tendsto_one {N M : ℕ} (hM : 2 ≤ M) :
    Filter.Tendsto (zetaBeta N M) Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (β / ((M : ℝ) - 1)))
      Filter.atTop Filter.atTop := Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.atTop_div_const (m_sub_one_pos hM) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun β : ℝ ↦ 1 + ((M : ℝ) * (N : ℝ)) / Real.exp (β / ((M : ℝ) - 1)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hexp)
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr fun β ↦ ?_; dsimp; rw [zetaBeta_def]
  have hne : Real.exp (β / ((M : ℝ) - 1)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hne]

/-- Remark 4: Bernoulli lower bound for `(zetaBeta N M β) ^ m`. -/
theorem remark_bernoulli {N M : ℕ} (hM : 2 ≤ M) (β : ℝ) (m : ℕ) :
    1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) ≤ zetaBeta N M β ^ m := by
  let x : ℝ := (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1))
  have hx0 : 0 ≤ x := by positivity
  have hzeta : zetaBeta N M β = 1 / (1 + x) := by
    rw [zetaBeta_def]; have hne : Real.exp (β / ((M : ℝ) - 1)) ≠ 0 := (Real.exp_pos _).ne'
    dsimp [x]
    rw [show Real.exp (-β / ((M : ℝ) - 1)) = (Real.exp (β / ((M : ℝ) - 1)))⁻¹ by
      rw [← Real.exp_neg, neg_div]]
    field_simp [hne]
  rw [hzeta]; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h1x : 1 - x ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
        simpa [sub_eq_add_neg, mul_comm] using one_add_mul_le_pow (a := -x) (by linarith) m
      calc 1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) =
            1 - (m : ℝ) * x := by dsimp [x]; ring
        _ ≤ (1 - x) ^ m := hbern
        _ ≤ (1 / (1 + x)) ^ m := pow_le_pow_left₀ (by linarith) h1x m
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmx : 1 ≤ (m : ℝ) * x := by nlinarith
      have hpow0 : 0 ≤ (1 / (1 + x)) ^ m := by positivity
      have hle0 : 1 - (m : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) ≤ 0 := by
        dsimp [x] at *; linarith [show (m : ℝ) * (M : ℝ) * (N : ℝ) *
          Real.exp (-β / ((M : ℝ) - 1)) = (m : ℝ) * ((M : ℝ) * (N : ℝ) *
          Real.exp (-β / ((M : ℝ) - 1))) by ring]
      linarith

end Papers.arxiv_2607_19651
