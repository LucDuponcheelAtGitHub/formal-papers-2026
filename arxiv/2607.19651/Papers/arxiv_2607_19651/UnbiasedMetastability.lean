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

public import Papers.arxiv_2607_19651.UnbiasedExitBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metastability Without Communication Bias (`theo3lemm2`, `theo3coro2`, `Theorem 3`)

This module completes Section 5.3 and Appendix B of Penafiel and
Laxa (`arXiv:2607.19651v1`) for the unbiased social network process:
- `theo3lemm2` (Lemma 14): excursion-based exponential survival lower bound on
  `\mathcal{L}^o` and short-time exit-probability upper bound on `\mathcal{C}^o`.
- `theo3coro2` (Corollary 15): exponential lower bound on the calibrated scale
  `c_\beta`.
- `theorem_3` (Theorem 3): metastability and uniform exponential exit-time
  convergence on `\mathcal{C}^o` as `\beta \to +\infty`.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private theorem m_sub_one_pos_um {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem unbiased_stateAtStep_succ_um {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ((unbiasedProcess N M hM β).stateAtStep u ω (k + 1)).val =
      piOp ((unbiasedProcess N M hM β).markAtStep u ω k).1
        ((unbiasedProcess N M hM β).markAtStep u ω k).2
        ((unbiasedProcess N M hM β).stateAtStep u ω k).val := by
  rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
    unbiasedProcess_step, val_unbiasedStep]

private theorem unbiased_entry_le_of_zero_um {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) (b : Fin N)
    (hz : ∀ p : Fin M, ((unbiasedProcess N M hM β).stateAtStep u ω k).val b p = 0) :
    ∀ t : ℕ, ∀ p : Fin M,
      |((unbiasedProcess N M hM β).stateAtStep u ω (k + t)).val b p| ≤ (t : ℝ) := by
  intro t; induction t with
  | zero => intro p; simp [hz p]
  | succ t ih =>
    intro p; rw [← Nat.add_assoc, unbiased_stateAtStep_succ_um]
    have hpos := m_sub_one_pos_um hM
    have h1 : 1 / ((M : ℝ) - 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [show (2 : ℝ) ≤ M from by exact_mod_cast hM]) hpos.le
    have h0 : 0 < 1 / ((M : ℝ) - 1) := div_pos zero_lt_one hpos
    simp only [piOp_apply]; split_ifs
    · simpa using (Nat.cast_nonneg (t + 1) : (0 : ℝ) ≤ (t + 1 : ℕ))
    all_goals have := abs_le.mp (ih p); push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Extended consensus set excursion lemmas (`theo3lemm2`, `theo3coro2`, `Theorem 3`) -/

private theorem hatLadderSet_subset_extendedConsensusSet {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) (o : Fin M) :
    hatLadderSet N M o ⊆ extendedConsensusSet N M o := by
  intro u hu; rcases mem_hatLadderSet_iff.mp hu with ⟨huS, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
  have hMsub := m_sub_one_pos_um hM
  obtain ⟨a₁, ha₁⟩ := exists_ne_fin hN a₀
  have ha₁_pos : 1 ≤ u a₁ o := by
    obtain ⟨k, hk1⟩ := hk a₁
    have hk_ne : k ≠ 0 := fun hk0 ↦ ha₁ (hinj (by dsimp; rw [hk1, hk0, Nat.cast_zero, ha₀]))
    rw [hk1]; exact_mod_cast Nat.pos_of_ne_zero hk_ne
  refine mem_extendedConsensusSet_iff.mpr ⟨huS, ⟨a₁, ha₁_pos⟩,
    fun b ↦ by obtain ⟨k, hkb⟩ := hk b; rw [hkb]; positivity, ⟨a₀, ha₀⟩, fun b p hpo ↦ ?_⟩
  obtain ⟨k, hkb⟩ := hk b; rw [hother b p hpo, hkb]
  linarith only [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hMsub.le]

private theorem extendedConsensusSet_disjoint_otherConsensusSet (N M : ℕ) [NeZero N] [NeZero M]
    (o : Fin M) : Disjoint (extendedConsensusSet N M o) (otherConsensusSet N M o) := by
  rw [Set.disjoint_left]; intro u huext huother
  rcases mem_extendedConsensusSet_iff.mp huext with ⟨_, ⟨b, _⟩, _, _, _⟩
  rcases mem_otherConsensusSet_iff.mp huother with ⟨p, hpo, hup⟩
  linarith [(mem_consensusSet_iff.mp hup).2.2.2 b o hpo.symm]

private theorem hatLadder_stay_step {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hu : u ∈ hatLadderSet N M o) (a : Fin N) :
    piOp a o u ∈ hatLadderSet N M o := by
  rcases mem_hatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  have hMsub := m_sub_one_pos_um hM
  refine mem_hatLadderSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM huS a o, fun b ↦ ?_,
    fun b₁ b₂ heq ↦ ?_, ⟨a, by simp [piOp_apply]⟩, fun b p hpo ↦ ?_⟩
  · by_cases hba : b = a
    · exact ⟨0, by simp [piOp_apply, hba]⟩
    · obtain ⟨k, hkb⟩ := hk b; exact ⟨k + 1, by simp [piOp_apply, hba, hkb]⟩
  · simp only [piOp_apply] at heq; by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · exact h1.trans h2.symm
    · simp only [h1, ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h h2] at heq
      obtain ⟨k, hk2⟩ := hk b₂; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · simp only [h2, ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h h1] at heq
      obtain ⟨k, hk1⟩ := hk b₁; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_true] at heq
      exact hinj (by dsimp only; linarith)
  · by_cases hba : b = a
    · simp [piOp_apply, hba]
    · simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpo]
      rw [hother b p hpo]; field_simp [hMsub.ne']; ring

private theorem extendedConsensus_step_of_hatLadder {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {u : Matrix (Fin N) (Fin M) ℝ} {o p : Fin M}
    (hu : u ∈ hatLadderSet N M o) {a₀ : Fin N} (ha₀ : u a₀ o = 0) (hp : p ≠ o) :
    piOp a₀ p u ∈ extendedConsensusSet N M o := by
  rcases mem_hatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  have hMsub := m_sub_one_pos_um hM
  have h1_le : 1 / ((M : ℝ) - 1) ≤ 1 := div_le_one_of_le₀
    (by linarith [show (2 : ℝ) ≤ M from by exact_mod_cast hM]) hMsub.le
  have hpos_div : 0 < 1 / ((M : ℝ) - 1) := div_pos zero_lt_one hMsub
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
  refine mem_extendedConsensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM huS a₀ p,
    ⟨b₁, ?_⟩, fun b ↦ ?_, ⟨a₀, by simp [piOp_apply]⟩, fun b q hqo ↦ ?_⟩
  · simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb₁_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp.symm]; linarith
  · by_cases hba : b = a₀
    · simp [piOp_apply, hba]
    · have := hge1 b hba; simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp.symm]; linarith
  · by_cases hba : b = a₀
    · simp [piOp_apply, hba]
    · have := hge1 b hba
      have hneg_q : u b q ≤ -(1 / ((M : ℝ) - 1)) := by
        rw [hother b q hqo, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by linarith) hMsub.le
      simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba]; split_ifs <;> linarith

private theorem extendedConsensus_greedy_step {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M}
    (hv : v ∈ extendedConsensusSet N M o) {a : Fin N} {p : Fin M} (hg : IsGreedyPair v (a, p)) :
    p = o ∧ piOp a p v ∈ extendedConsensusSet N M o := by
  rcases mem_extendedConsensusSet_iff.mp hv with ⟨hvS, ⟨b₁, hb₁⟩, hnonneg, _, hlt1⟩
  have hmax1 : 1 ≤ maxEntry v := hb₁.trans (le_maxEntry v b₁ o)
  have hpo : p = o := by by_contra hne; linarith [isGreedyPair_iff.mp hg, hlt1 a p hne]
  refine ⟨hpo, ?_⟩; subst hpo; obtain ⟨b', hb'⟩ := exists_ne_fin hN a
  have hpos_M := div_pos zero_lt_one (m_sub_one_pos_um hM)
  refine mem_extendedConsensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hvS a p,
    ⟨b', (by simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb', ite_true]
             linarith [hnonneg b'])⟩,
    fun b ↦ by simp only [piOp_apply]; split_ifs <;> linarith [hnonneg b],
    ⟨a, by simp [piOp_apply]⟩, fun b q hqp ↦ by
      simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
      split_ifs <;> linarith [hlt1 b q hqp]⟩

private theorem consensus_greedy_step {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ consensusSet N M o)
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
    obtain ⟨b₀, hb₀⟩ := exists_ne_fin hN a
    have he2 := congrArg (fun m ↦ m b₀ p) h0
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb₀, ite_true,
      Matrix.zero_apply] at he2; linarith [hpos b₀]
  have hpos_M : 0 < 1 / ((M : ℝ) - 1) := div_pos zero_lt_one (m_sub_one_pos_um hM)
  refine mem_consensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hvS a p, hv'ne,
    fun b ↦ by simp only [piOp_apply]; split_ifs <;> linarith [hpos b], fun b q hqp ↦ ?_⟩
  simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  split_ifs <;> linarith [hneg b q hqp]

private theorem unbiased_basin_to_ladder_greedy {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (o : Fin M)
    (U : Set (Matrix (Fin N) (Fin M) ℝ))
    (hU_S : ∀ v ∈ U, v ∈ unbiasedStateSpace N M) (hU_nn : ∀ v ∈ U, ∀ b : Fin N, 0 ≤ v b o)
    (hU_step : ∀ v ∈ U, ∀ a : Fin N, ∀ p : Fin M,
      IsGreedyPair v (a, p) → p = o ∧ piOp a p v ∈ U)
    (hu : u.val ∈ U) (hω : ∀ j < N, ω ∈ greedyEvent hM β u j) :
    (∀ j < N, ((unbiasedProcess N M hM β).stateAtStep u ω j).val ∈ U) ∧
      ((unbiasedProcess N M hM β).stateAtStep u ω N).val ∈ ladderSet N M o := by
  let P := unbiasedProcess N M hM β
  let S : ℕ → Matrix (Fin N) (Fin M) ℝ := fun k ↦ (P.stateAtStep u ω k).val
  let A : ℕ → Fin N := fun k ↦ (P.markAtStep u ω k).1
  let O : ℕ → Fin M := fun k ↦ (P.markAtStep u ω k).2
  have hS_succ (k) : S (k + 1) = piOp (A k) (O k) (S k) := unbiased_stateAtStep_succ_um hM β u ω k
  have hstep : ∀ t ≤ N, S t ∈ U ∧ (∀ j < t, O j = o) ∧ (∀ i j, i < j → j < t → A i ≠ A j) := by
    intro t; induction t with
    | zero => exact fun _ ↦ ⟨by dsimp [S]; rw [P.stateAtStep_zero]; exact hu,
        fun _ hj ↦ by omega, fun _ _ _ hj ↦ by omega⟩
    | succ t ih =>
      intro ht; obtain ⟨hU, hop, hinj⟩ := ih (by omega)
      obtain ⟨ht_o, hU'⟩ := hU_step (S t) hU (A t) (O t)
        (mem_greedyEvent_iff.mp (hω t (by omega)))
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
              intro hd; rw [hS_succ, piOp_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h (hb_ne d (by omega)).symm,
                ite_eq_left_iff.mpr fun h ↦ absurd (hop d (by omega)).symm h, ihd (by omega)]
              push_cast; ring
          have hb_ge : (t : ℝ) ≤ S t b o := by
            rw [hval_b t le_rfl]
            linarith [hU_nn (S 0) (by dsimp [S]; rw [P.stateAtStep_zero]; exact hu) b]
          have hreset : ∀ p : Fin M, S (i + 1) (A t) p = 0 := fun p ↦ by
            rw [hS_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]
          have hle_a :=
            unbiased_entry_le_of_zero_um hM β u ω (i + 1) (A t) hreset (t - (i + 1)) (O t)
          rw [show i + 1 + (t - (i + 1)) = t by omega] at hle_a
          have ha_lt : S t (A t) (O t) < (t : ℝ) := (le_abs_self _).trans_lt
            (hle_a.trans_lt (by exact_mod_cast (by omega : t - (i + 1) < t)))
          have hmax := isGreedyPair_iff.mp (mem_greedyEvent_iff.mp (hω t (by omega)))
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
        S ((e.symm b).1 + 1 + d) b p = -(d : ℝ) / ((M : ℝ) - 1) := fun b d ↦ by
    induction d with
    | zero =>
      intro _; have hb_eq : A (e.symm b).1 = b := e.apply_symm_apply b
      have hz : ∀ q : Fin M, S ((e.symm b).1 + 1) b q = 0 := fun q ↦ by
        rw [hS_succ, piOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hb_eq.symm h]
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
          hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd hop_d.symm h, ih_o]; push_cast; ring
      · have hp' : p ≠ O ((e.symm b).1 + 1 + d) := fun hc ↦ hpo (hc.trans hop_d)
        rw [show (e.symm b).1 + 1 + (d + 1) = ((e.symm b).1 + 1 + d) + 1 by omega,
          hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp', ih_p p hpo]
        have hMne := (m_sub_one_pos_um hM).ne'; push_cast; field_simp [hMne]; ring
  refine mem_ladderSet_iff.mpr ⟨hU_S (S N) hU_N,
    ⟨e.symm.trans Fin.revPerm, fun b ↦ ?_⟩, fun b p hpo ↦ ?_⟩
  · have hb := (hcol b (N - 1 - (e.symm b).1) (by omega)).1
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb
    change S N b o = _; rw [hb]; simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have hltN : (e.symm b).1 < N := (e.symm b).2; congr 1; omega
  · obtain ⟨hb_o, hb_p⟩ := hcol b (N - 1 - (e.symm b).1) (by omega)
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb_o hb_p
    change S N b p = -S N b o / ((M : ℝ) - 1); rw [hb_p p hpo, hb_o]

/-- Lemma 14: exponential lower bound on survival out of `\mathcal{L}^o` and
short-time exit probability upper bound from `\mathcal{C}^o` for the unbiased process. -/
theorem theo3lemm2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (o : Fin M) :
    (∀ l : UnbiasedState N M, l.val ∈ ladderSet N M o →
      Real.exp (-2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-β / ((M : ℝ) - 1))) ≤
        (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime l
            (unbiasedSet (otherConsensusSet N M o)) ω}) ∧
    (∀ u : UnbiasedState N M, u.val ∈ consensusSet N M o →
      (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | (unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal t} ≤
        ((N : ℝ) ^ 2 * (M : ℝ) + 2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3) *
          Real.exp (-β / ((M : ℝ) - 1))) := by
  let P := unbiasedProcess N M hM β; let L := unbiasedSet (hatLadderSet N M o)
  let A := unbiasedSet (extendedConsensusSet N M o)
  let θ := unbiasedSet (otherConsensusSet N M o)
  have hN2 : 2 ≤ N := by omega
  have hMsub := m_sub_one_pos_um hM
  let isStay : UnbiasedState N M → Fin N × Fin M → Prop := fun _ i ↦ i.2 = o
  let isBad : UnbiasedState N M → Fin N × Fin M → Prop := fun s i ↦ s.val i.1 i.2 < 0
  let Λ_bad : ℝ := (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1))
  let Λ_exc : ℝ := (M : ℝ)
  let ε : ℝ := min 1 ((M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-β / ((M : ℝ) - 1)))
  let R_exc : UnbiasedState N M → Set (JumpClockSpace (Fin N × Fin M)) := fun s' ↦
    ⋂ j ∈ Finset.range N, greedyEvent hM β s' j
  have hbas_ext : ∀ {s₁ : UnbiasedState N M} (_ : s₁ ∈ L) {i : Fin N × Fin M}
      (_ : ¬ isStay s₁ i) (_ : ¬ isBad s₁ i) {ω}, ω ∈ R_exc (P.step i s₁) →
      (∀ j < N, (P.stateAtStep (P.step i s₁) ω j).val ∈ extendedConsensusSet N M o) ∧
        (P.stateAtStep (P.step i s₁) ω N).val ∈ ladderSet N M o := by
    intro s₁ hs₁ i hi1 hi2 ω hω
    rcases mem_hatLadderSet_iff.mp (mem_unbiasedSet_iff.mp hs₁) with ⟨_, hk, _, _, hother⟩
    have ha0 : s₁.val i.1 o = 0 := by
      by_contra hne; obtain ⟨k, hk_i⟩ := hk i.1
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne (by rw [hk_i, hk0]; simp)
      apply hi2; dsimp only [isBad]; rw [hother i.1 i.2 hi1, hk_i]
      exact div_neg_of_neg_of_pos
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]) hMsub
    exact unbiased_basin_to_ladder_greedy hM β (P.step i s₁) _ o
      (extendedConsensusSet N M o) (fun _ h ↦ (mem_extendedConsensusSet_iff.mp h).1)
      (fun _ h ↦ (mem_extendedConsensusSet_iff.mp h).2.2.1)
      (fun _ hv a q hg ↦ extendedConsensus_greedy_step hN2 hM hv hg)
      (by rw [unbiasedProcess_step, val_unbiasedStep]
          exact (extendedConsensus_step_of_hatLadder
            hN hM (mem_unbiasedSet_iff.mp hs₁) ha0 hi1))
      (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
  have hpart1_hat : ∀ s ∈ L,
      ENNReal.ofReal (Real.exp (-(Λ_bad + ε * Λ_exc) * t)) ≤
        markJumpClockMeasure (Fin N × Fin M) {ω | ENNReal.ofReal t < P.hittingTime s θ ω} := by
    intro s hs
    refine P.markJumpClockMeasure_hittingTime_gt_of_excursion_avoid L A θ
      (fun _ hs' ↦ mem_unbiasedSet_iff.mpr
        (hatLadderSet_subset_extendedConsensusSet hN2 hM o (mem_unbiasedSet_iff.mp hs')))
      (Set.disjoint_left.mpr fun _ hsA hsθ ↦
        (extendedConsensusSet_disjoint_otherConsensusSet N M o).notMem_of_mem_left
          (mem_unbiasedSet_iff.mp hsA) (mem_unbiasedSet_iff.mp hsθ))
      isStay isBad
      (fun s₁ hs₁ i hi ↦ by
        simp only [isStay] at hi
        rw [mem_unbiasedSet_iff, unbiasedProcess_step, val_unbiasedStep, hi]
        exact hatLadder_stay_step hM (mem_unbiasedSet_iff.mp hs₁) i.1)
      (by positivity) (by positivity)
      (fun s₁ hs₁ ↦ by
        rcases mem_hatLadderSet_iff.mp (mem_unbiasedSet_iff.mp hs₁) with ⟨_, hk, _, _, hother⟩
        refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-β / ((M : ℝ) - 1)))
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
          have hle : s₁.val a q ≤ -1 / ((M : ℝ) - 1) := by
            rw [hother a q hqo, hka]; exact div_le_div_of_nonneg_right
              (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]) hMsub.le
          simp only [P, unbiasedProcess_rate]; exact Real.exp_le_exp.mpr
            (by nlinarith only [hβ, hle, (show -β / ((M : ℝ) - 1) =
              β * (-1 / ((M : ℝ) - 1)) by ring)])
        · exact Real.exp_nonneg _)
      (fun s₁ hs₁ ↦ by
        rcases mem_hatLadderSet_iff.mp (mem_unbiasedSet_iff.mp hs₁) with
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
            exact div_neg_of_neg_of_pos
              (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]) hMsub
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ a₀),
          Finset.sum_eq_zero fun a ha ↦ hzero a (Finset.ne_of_mem_erase ha), add_zero]
        refine (Finset.sum_le_sum fun q _ ↦ show _ ≤ (1 : ℝ) from ?_).trans_eq
          (by simp only [Λ_exc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one])
        split_ifs with hcond
        · have hval0 : s₁.val a₀ q = 0 := by rw [hother a₀ q hcond.1, ha₀]; simp
          simp [P, unbiasedProcess_rate, hval0]
        · exact zero_le_one)
      (le_min zero_le_one (by positivity)) (min_le_left _ _) R_exc
      (fun _ _ _ _ _ ↦ isPrefixMeasurableSet_biInter _ fun j hj ↦ by
        rw [greedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred _ j
          (fun s' idx ↦ IsGreedyPair s'.val idx)).mono_le (Finset.mem_range.mp hj))
      (fun s₁ _ i _ _ ↦ by
        refine (ENNReal.ofReal_le_ofReal ?_).trans (prop4 hM hβ (P.step i s₁) N)
        by_cases h1 : 1 ≤ (M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-β / ((M : ℝ) - 1))
        · rw [min_eq_left h1, sub_self]; exact pow_nonneg (zetaBeta_pos N M β).le N
        · rw [min_eq_right (le_of_not_ge h1)]
          exact (le_of_eq (by ring)).trans (remark_bernoulli (N := N) hM β N))
      (fun s₁ hs₁ i hi1 hi2 ω hω j hj ↦
        mem_unbiasedSet_iff.mpr ((hbas_ext hs₁ hi1 hi2 hω).1 j hj))
      (fun s₁ hs₁ i hi1 hi2 ω hω ↦
        mem_unbiasedSet_iff.mpr (ladderSet_subset_hatLadderSet N M o (hbas_ext hs₁ hi1 hi2 hω).2))
      (fun s₁ _ ↦ unbiased_ae_explosionTime_eq_top hM β s₁) hs ht
  have hC_le : Λ_bad + ε * Λ_exc ≤
      2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)) := by
    have hε_le : ε ≤ (M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-β / ((M : ℝ) - 1)) := min_le_right _ _
    calc Λ_bad + ε * Λ_exc
        ≤ ((M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ) ^ 2) * Real.exp (-β / ((M : ℝ) - 1)) := by
          nlinarith only [hε_le, show (0 : ℝ) ≤ Λ_exc by positivity]
      _ ≤ 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)) := by
          gcongr; exact mn_add_mn_sq_le (by omega)
  have hpart1_enn : ∀ l : UnbiasedState N M, l.val ∈ ladderSet N M o →
      ENNReal.ofReal (Real.exp (-2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-β / ((M : ℝ) - 1)))) ≤
        markJumpClockMeasure (Fin N × Fin M) {ω | ENNReal.ofReal t < P.hittingTime l θ ω} := by
    intro l hl
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hpart1_hat l (mem_unbiasedSet_iff.mpr (ladderSet_subset_hatLadderSet N M o hl)))
    rw [show -2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)) =
      -(2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1))) * t by ring]
    nlinarith only [hC_le, ht]
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hreal := ENNReal.toReal_mono (measure_ne_top _ _) (hpart1_enn l hl)
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  · let F_u := ⋂ j ∈ Finset.range N, greedyEvent hM β u j
    have hFu_pre : IsPrefixMeasurableSet N F_u := isPrefixMeasurableSet_biInter _ fun j hj ↦ by
      rw [greedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred u j
        (fun s' idx ↦ IsGreedyPair s'.val idx)).mono_le (Finset.mem_range.mp hj)
    let δ : ℝ := (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-β / ((M : ℝ) - 1))
    let C : ℝ := 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1))
    have hFu_prob : ENNReal.ofReal (1 - δ) ≤ markJumpClockMeasure (Fin N × Fin M) F_u := by
      rw [show 1 - δ = 1 - (N : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) by
        dsimp [δ]; ring]
      exact (ENNReal.ofReal_le_ofReal (remark_bernoulli (N := N) hM β N)).trans (prop4 hM hβ u N)
    have hbas := fun ω (hω : ω ∈ F_u) ↦
      unbiased_basin_to_ladder_greedy hM β u ω o (consensusSet N M o)
        (fun _ h ↦ (mem_consensusSet_iff.mp h).1) (fun _ h ↦ (mem_consensusSet_iff.mp h).2.2.1)
        (fun _ hv a q hg ↦ consensus_greedy_step hN2 hM hv hg)
        hu (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
    have hle_enn := P.markJumpClockMeasure_hittingTime_le_of_prefix_excursion u θ
      (unbiasedSet (ladderSet N M o)) hFu_pre
      (fun ω hω j hj hmem ↦ (consensusSet_disjoint_otherConsensusSet N M o).notMem_of_mem_left
        ((hbas ω hω).1 j hj) (mem_unbiasedSet_iff.mp hmem))
      (fun ω hω ↦ mem_unbiasedSet_iff.mpr (hbas ω hω).2)
      (δ := δ) (C := C) (t := t) (by positivity) (by positivity) ht hFu_prob fun l hl ↦ by
        rw [show -C * t = -2 * t * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
          Real.exp (-β / ((M : ℝ) - 1)) by dsimp [C]; ring]
        exact hpart1_enn l (mem_unbiasedSet_iff.mp hl)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal.trans_eq (by dsimp [δ, C]; ring)

/-- Corollary 15: exponential lower bound on the calibrated scale `c_β`. -/
theorem theo3coro2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 2 : ℝ) * (N : ℝ) ^ (-3 : ℤ) * ((M : ℝ) + 1) ^ (-3 : ℤ) *
        Real.exp (β / ((M : ℝ) - 1)) ≤
      cBeta N M (by omega) hM β := by
  have hc_pos := cBeta_pos (by omega : 2 ≤ N) hM β
  have hl0 : (canonLadder (N := N) hM 0).val ∈ ladderSet N M 0 :=
    mem_unbiasedSet_iff.mp (canonLadder_mem_ladderSet hM 0)
  have hlow := (theo3lemm2 hN hM hβ hc_pos.le 0).1 (canonLadder hM 0) hl0
  rw [cBeta_spec_all (by omega) hM hβ 0 hl0, Real.exp_le_exp] at hlow
  have hdiv := (div_le_iff₀ (by positivity :
      0 < 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)))).mpr
    (by linarith only [hlow] : 1 ≤ cBeta N M (by omega) hM β *
      (2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1))))
  refine le_trans (le_of_eq ?_) hdiv
  rw [zpow_neg, zpow_neg, show -β / ((M : ℝ) - 1) = -(β / ((M : ℝ) - 1)) by ring, Real.exp_neg]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
    show (M : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos _).ne']

/-- Theorem 3: metastability and uniform exponential exit-time convergence on
`\mathcal{C}^o` for the unbiased social-pressure model as `β → +∞`. -/
theorem theorem_3 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ∃ β₀ C₁ C₂ : ℝ, 0 < β₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ C₂ < 1 / 2 ∧
      ∀ {β : ℝ}, β₀ ≤ β → ∀ o : Fin M, ∀ u : UnbiasedState N M,
        u.val ∈ consensusSet N M o →
        Integrable (fun ω ↦ ((unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal)
          (markJumpClockMeasure (Fin N × Fin M)) ∧
        0 < (∫ ω, ((unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal
          ∂markJumpClockMeasure (Fin N × Fin M)) ∧
        (⨆ t : {t : ℝ // 0 ≤ t},
          |(markJumpClockMeasure (Fin N × Fin M)).real
            {ω | t.1 < ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
              (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω').toReal
                ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t.1)| ≤
          C₁ * β ^ 3 * Real.exp (-C₂ * β)) ∧
        (∀ v : UnbiasedState N M, v.val ∈ consensusSet N M o →
          |(∫ ω, ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
            (∫ ω, ((unbiasedProcess N M hM β).hittingTime v
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal
              ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤
            C₁ * β ^ 3 * Real.exp (-C₂ * β)) := by
  have hN2 : 2 ≤ N := by omega
  let C : ℝ := 8 * Real.exp (-1) * ((M : ℝ) + 1) ^ 4 * (N : ℝ) ^ 3
  let δ : ℝ := 1 / (((M : ℝ) + 1) * (N : ℝ))
  let K : ℝ := 8 * Real.exp (-1) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 4
  let θ_rate : ℝ := 1 / (2 * ((M : ℝ) - 1))
  have hMsub := m_sub_one_pos_um hM
  obtain ⟨β₁, hβ₁, hK_ev⟩ := prop_evamonm hN2 hM (C := C) (δ := δ) (by positivity) (by positivity)
  obtain ⟨K', hK', heva⟩ := hK_ev (K := K) (θ_rate := θ_rate) (by positivity) (by positivity)
  let A₁ : ℝ := 2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3
  let A₂ : ℝ := ((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2
  let β₀ : ℝ := max β₁ (max (Real.log (4 * A₁) * ((M : ℝ) - 1))
    (Real.log (4 * A₂) * (((M : ℝ) + 1) * (N : ℝ))))
  let C₂ : ℝ := min (min (δ / 3) (1 / 2)) θ_rate
  have hβ₀_ge1 : 1 ≤ β₀ := hβ₁.trans (le_max_left _ _)
  have hC₂_lt : C₂ < 1 / 2 := (min_le_left _ _).trans_lt <| (min_le_left _ _).trans_lt <| by
    have hM3 : (3 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ M + 1)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [δ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith only [hM3, hN3]
  refine ⟨β₀, K', C₂, by linarith only [hβ₀_ge1], hK',
    lt_min (lt_min (by positivity) (by norm_num)) (by positivity), hC₂_lt, fun {β} hβ o u hu ↦ ?_⟩
  have hβ0 : 0 ≤ β := by linarith only [hβ₀_ge1, hβ]
  let ε₁ : ℝ := A₁ * Real.exp (-β / ((M : ℝ) - 1))
  let ε₂ : ℝ := A₂ * Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ)))
  have hexp_inv : ∀ {a d : ℝ}, 0 < a → 0 < d → Real.log (4 * a) * d ≤ β →
      a * Real.exp (-β / d) ≤ 1 / 4 := fun {a d} ha hd hlog ↦ by
    have hexp : Real.exp (-β / d) ≤ (4 * a)⁻¹ := by
      rw [neg_div, Real.exp_neg, ← Real.exp_log (by positivity : 0 < 4 * a)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ((le_div_iff₀ hd).mpr hlog))
    exact (mul_le_mul_of_nonneg_left hexp ha.le).trans_eq (by field_simp [ha.ne'])
  have hε₁_le : ε₁ ≤ 1 / 4 :=
    hexp_inv (by positivity) hMsub (((le_max_left _ _).trans (le_max_right _ _)).trans hβ)
  have hε₂_le : ε₂ ≤ 1 / 4 := hexp_inv (by positivity) (by positivity)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hβ)
  have h1 : ∀ l : UnbiasedState N M, l.val ∈ ladderSet N M o →
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | (unbiasedProcess N M hM β).hittingTime l
          (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal 1} ≤ ε₁ := fun l hl ↦ by
    have hsurv := (theo3lemm2 hN hM hβ0 zero_le_one o).1 l hl
    rw [mul_one, show -2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
      Real.exp (-β / ((M : ℝ) - 1)) = -ε₁ by dsimp [ε₁, A₁]; ring] at hsurv
    rw [show {ω : JumpClockSpace (Fin N × Fin M) |
        (unbiasedProcess N M hM β).hittingTime l
          (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal 1} =
        {ω | ENNReal.ofReal 1 < (unbiasedProcess N M hM β).hittingTime l
          (unbiasedSet (otherConsensusSet N M o)) ω}ᶜ by ext ω; simp,
      Measure.real, measure_compl (measurableSet_lt measurable_const
        ((unbiasedProcess N M hM β).measurable_hittingTime l _)) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    dsimp only [Measure.real] at hsurv; linarith only [hsurv, Real.add_one_le_exp (-ε₁)]
  have h2 : ∀ v : UnbiasedState N M,
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (2 * β) < (unbiasedProcess N M hM β).hittingTime v
          (unbiasedSet (ladderSet N M o) ∪ unbiasedSet (otherConsensusSet N M o)) ω} ≤ ε₂ := by
    intro v
    have hsub : unbiasedSet (totalLadderSet N M) ⊆
        unbiasedSet (ladderSet N M o) ∪ unbiasedSet (otherConsensusSet N M o) := fun x hx ↦ by
      rcases mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hx) with ⟨p, hp⟩
      by_cases hpo : p = o
      · exact Or.inl (mem_unbiasedSet_iff.mpr (hpo ▸ hp))
      · exact Or.inr (mem_unbiasedSet_iff.mpr
          (mem_otherConsensusSet_iff.mpr ⟨p, hpo, ladderSet_subset_consensusSet hN2 hM p hp⟩))
    exact (measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω (hittingTime_mono_set _ v hsub ω))
      (measure_ne_top _ _)).trans (theo3lemm1 hN2 hM hβ0 v)
  have hexp_one_lt3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [one_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hsup_bd : β * Real.exp (-β / (2 * ((M : ℝ) - 1))) ≤
      2 * ((M : ℝ) - 1) * Real.exp (-1) := exp_mul_neg_div_le (by positivity) β
  have hθ_le_δ : δ ≤ θ_rate := div_le_div_of_nonneg_left zero_le_one (by positivity) <| by
    nlinarith only [show (3 : ℝ) ≤ N from by exact_mod_cast hN,
      show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
  have hsplit : Real.exp (-β / ((M : ℝ) - 1)) =
      Real.exp (-β / (2 * ((M : ℝ) - 1))) * Real.exp (-β / (2 * ((M : ℝ) - 1))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hMsub.ne']; ring
  have hθ_eq : Real.exp (-β / (2 * ((M : ℝ) - 1))) = Real.exp (-θ_rate * β) := by
    dsimp [θ_rate]; congr 1; ring
  have h3 : max (2 * β / cBeta N M hN2 hM β) ε₂ ≤ C * Real.exp (-δ * β) := by
    refine max_le ?_ ?_
    · have hratio : 2 * β / cBeta N M hN2 hM β ≤
          4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * (β * Real.exp (-β / ((M : ℝ) - 1))) := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (theo3coro2 hN hM hβ0)).trans_eq ?_
        rw [zpow_neg, zpow_neg, show -β / ((M : ℝ) - 1) = -(β / ((M : ℝ) - 1)) by ring,
          Real.exp_neg]
        field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
          show (M : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos _).ne']; ring
      have hhalf : β * Real.exp (-β / ((M : ℝ) - 1)) ≤
          2 * ((M : ℝ) - 1) * Real.exp (-1) * Real.exp (-δ * β) := by
        rw [hsplit, ← mul_assoc]
        refine mul_le_mul hsup_bd (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        rw [show -β / (2 * ((M : ℝ) - 1)) = -θ_rate * β by dsimp [θ_rate]; ring]
        nlinarith only [hθ_le_δ, hβ0]
      have hM_le : (M : ℝ) - 1 ≤ (M : ℝ) + 1 := by linarith
      calc 2 * β / cBeta N M hN2 hM β
          ≤ 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
              (2 * ((M : ℝ) - 1) * Real.exp (-1) * Real.exp (-δ * β)) :=
            hratio.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
        _ ≤ 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
              (2 * ((M : ℝ) + 1) * Real.exp (-1) * Real.exp (-δ * β)) := by gcongr
        _ = C * Real.exp (-δ * β) := by dsimp [C]; ring
    · have hA2_le : A₂ ≤ C := by
        have hM1 : (3 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ M + 1)
        have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hMN27 : (27 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 * (N : ℝ) := by
          nlinarith only [show (9 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 by nlinarith only [hM1], hN3]
        dsimp [A₂, C]; rw [show 8 * Real.exp (-1) * ((M : ℝ) + 1) ^ 4 * (N : ℝ) ^ 3 =
          (8 * Real.exp (-1) * (((M : ℝ) + 1) ^ 2 * (N : ℝ))) *
            (((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2) by ring]
        exact le_mul_of_one_le_left (by positivity) (by nlinarith only [hMN27, hexp_one_lt3])
      dsimp only [ε₂]; rw [show -β / (((M : ℝ) + 1) * (N : ℝ)) = -δ * β by dsimp [δ]; ring]
      exact mul_le_mul_of_nonneg_right hA2_le (Real.exp_nonneg _)
  have h4 : ∀ v : UnbiasedState N M, v.val ∈ consensusSet N M o →
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | (unbiasedProcess N M hM β).hittingTime v
          (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal (2 * β)} ≤
        K * Real.exp (-θ_rate * β) := fun v hv ↦ by
    have hlow := (theo3lemm2 hN hM hβ0 (t := 2 * β) (by positivity) o).2 v hv
    have hexp_1 : Real.exp (-θ_rate * β) ≤ 1 := hθ_eq ▸ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ0) (by positivity))
    have hterm1 : (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) ≤
        (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-θ_rate * β) := by
      rw [hsplit, hθ_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) hexp_1)
        (by positivity)
    have hterm2 : 2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
        Real.exp (-β / ((M : ℝ) - 1)) ≤
        8 * Real.exp (-1) * ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 *
          Real.exp (-θ_rate * β) := by
      have hbd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsup_bd
        (Real.exp_nonneg (-θ_rate * β))) (by positivity : 0 ≤ 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3)
      rw [show 4 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 *
        (β * Real.exp (-β / (2 * ((M : ℝ) - 1))) * Real.exp (-θ_rate * β)) =
        2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)) by
          rw [hsplit, hθ_eq]; ring] at hbd
      exact hbd.trans_eq (by ring)
    have hcoeff_sum : (N : ℝ) ^ 2 * (M : ℝ) +
        8 * Real.exp (-1) * ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 ≤ K := by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hM1 : (M : ℝ) ≤ ((M : ℝ) + 1) ^ 3 := by
        nlinarith only [hM2, show (M : ℝ) ≤ ((M : ℝ) + 1) ^ 2 by nlinarith only [hM2],
          show (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 by nlinarith only [hM2]]
      have h0 : (N : ℝ) ^ 2 * (M : ℝ) ≤ ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by
        nlinarith only [hM1, show (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 by nlinarith only [hN3]]
      have hgap : (N : ℝ) ^ 2 * (M : ℝ) ≤
          8 * Real.exp (-1) * 2 * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by
        have h16 : (1 : ℝ) ≤ 8 * Real.exp (-1) * 2 := by linarith only [hexp_one_lt3]
        calc (N : ℝ) ^ 2 * (M : ℝ)
            ≤ 1 * (((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3) := by linarith only [h0]
          _ ≤ (8 * Real.exp (-1) * 2) * (((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = 8 * Real.exp (-1) * 2 * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by ring
      dsimp [K]; linarith only [hgap, show 8 * Real.exp (-1) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 4 -
        8 * Real.exp (-1) * ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 =
        8 * Real.exp (-1) * 2 * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 by ring]
    have hadd : ((N : ℝ) ^ 2 * (M : ℝ) + 2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3) *
        Real.exp (-β / ((M : ℝ) - 1)) ≤
        ((N : ℝ) ^ 2 * (M : ℝ) +
          8 * Real.exp (-1) * ((M : ℝ) - 1) * ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3) *
            Real.exp (-θ_rate * β) := by
      linarith only [hterm1, hterm2, show ((N : ℝ) ^ 2 * (M : ℝ) +
        2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3) * Real.exp (-β / ((M : ℝ) - 1)) =
        (N : ℝ) ^ 2 * (M : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) +
          2 * (2 * β) * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 * Real.exp (-β / ((M : ℝ) - 1)) by ring]
    exact hlow.trans (hadd.trans (mul_le_mul_of_nonneg_right hcoeff_sum (Real.exp_nonneg _)))
  exact heva (le_trans (le_max_left _ _) hβ) o zero_lt_one (by linarith only [hβ₀_ge1, hβ])
    (by positivity) (by positivity) (by linarith only [hε₁_le, hε₂_le]) h1 h2 h3 h4 u hu

end Papers.arxiv_2607_19651
