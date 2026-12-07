module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Majority-Vote Time Synchronization (Section 5.1, Algorithm 1)

This module formalizes Algorithm 1 (`alg:three-majority-vote`, `main.tex:435–452`) from
*FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871v1`), adapted from
Byrenheid et al. (2020) for decentralized clock synchronization in MANETs.

Each device `u` holds a nonempty finite set `N_u` of known direct neighbors with clock values
`t : ι → ℝ` and tolerance `ε : ℝ`. In one vote:
1. Draw three neighbors `i, j, k ←^R N_u` uniformly and independently.
2. If `|t i - t j| < ε ∨ |t i - t k| < ε`, adopt `t i`.
3. Else if `|t j - t k| < ε`, adopt `t j`.
4. Else adopt a uniform random choice from `{t i, t j, t k}`.
5. Clear the neighbor cache `N_u ← ∅`.

## Main definitions

* `Papers.arxiv_2603_12871.threeMajorityStep`: single-triple vote distribution given `(i, j, k)`.
* `Papers.arxiv_2603_12871.threeMajorityVote`: full randomized transition returning
  `(newClock, clearedNeighbors)`.

## Main results

* `Papers.arxiv_2603_12871.threeMajorityVote_clears_neighbors`: after every vote, the neighbor
  set is `∅` with probability `1`.
* `Papers.arxiv_2603_12871.mem_support_threeMajorityVote_clock`: every supported output clock
  belongs to `{t x | x ∈ N_u}`.
* `Papers.arxiv_2603_12871.threeMajorityVote_unanimous`: if all neighbors share the same clock
  `c` (with `0 < ε`), `threeMajorityVote` outputs `(c, ∅)` with probability `1`.
* `Papers.arxiv_2603_12871.threeMajorityVote_twoOpinion_prob`: in a two-clock network where a
  subset `S ⊆ N_u` holds clock `c₁` and `N_u \ S` holds clock `c₂` with `|c₁ - c₂| ≥ ε > 0`, the
  probability of adopting `c₁` equals `3 p^2 - 2 p^3` where `p = |S| / |N_u|`.
* `Papers.arxiv_2603_12871.threeMajority_strict_amplification`: for `1 / 2 < p < 1`,
  `p < 3 p^2 - 2 p^3`, establishing strict majority amplification in each synchronization round.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib.Probability
open scoped BigOperators ENNReal

/-- Single-triple decision rule of Algorithm 1 (`main.tex:438–444`): given clocks `a, b, c` and
tolerance `ε`, return `a` if `|a - b| < ε ∨ |a - c| < ε`, else `b` if `|b - c| < ε`, else pick
uniformly among `{a, b, c}` (by sampling a uniform index in `Fin 3`). -/
noncomputable def threeMajorityStep (ε a b c : ℝ) : PMF ℝ :=
  if |a - b| < ε ∨ |a - c| < ε then
    PMF.pure a
  else if |b - c| < ε then
    PMF.pure b
  else
    (PMF.uniformOfFintype (Fin 3)).map fun idx =>
      match idx with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c

/-- **Algorithm 1 (`alg:three-majority-vote`, `main.tex:435–452`)**:
draw `i, j, k ←^R N_u` uniformly from the nonempty neighbor set `N_u`, update the local clock
via `threeMajorityStep`, and reset the neighbor cache to `∅`. -/
noncomputable def threeMajorityVote {ι : Type*} (N_u : Finset ι) (hN : N_u.Nonempty)
    (t : ι → ℝ) (ε : ℝ) : PMF (ℝ × Finset ι) :=
  (PMF.uniformOfFinset N_u hN).bind fun i =>
    (PMF.uniformOfFinset N_u hN).bind fun j =>
      (PMF.uniformOfFinset N_u hN).bind fun k =>
        (threeMajorityStep ε (t i) (t j) (t k)).map fun tNew => (tNew, (∅ : Finset ι))

/-! ### Core Properties of Algorithm 1 -/

/-- Every outcome in the support of `threeMajorityVote` clears the neighbor set to `∅`
(`main.tex:445`). -/
theorem threeMajorityVote_clears_neighbors {ι : Type*} (N_u : Finset ι) (hN : N_u.Nonempty)
    (t : ι → ℝ) (ε : ℝ) {clock : ℝ} {nbrs : Finset ι}
    (hmem : (clock, nbrs) ∈ (threeMajorityVote N_u hN t ε).support) :
    nbrs = ∅ := by
  simp only [threeMajorityVote, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hmem
  exact (Prod.mk.inj heq).2.symm

/-- Every clock value in the support of `threeMajorityStep ε a b c` belongs to `{a, b, c}`. -/
theorem mem_support_threeMajorityStep {ε a b c x : ℝ}
    (hx : x ∈ (threeMajorityStep ε a b c).support) :
    x = a ∨ x = b ∨ x = c := by
  simp only [threeMajorityStep] at hx
  split_ifs at hx
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    exact Or.inl hx
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    exact Or.inr (Or.inl hx)
  · simp only [PMF.mem_support_map_iff] at hx
    obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := hx
    interval_cases idx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Every supported output clock of `threeMajorityVote` equals some neighbor's clock `t x`
for `x ∈ N_u`. -/
theorem mem_support_threeMajorityVote_clock {ι : Type*} (N_u : Finset ι) (hN : N_u.Nonempty)
    (t : ι → ℝ) (ε : ℝ) {clock : ℝ} {nbrs : Finset ι}
    (hmem : (clock, nbrs) ∈ (threeMajorityVote N_u hN t ε).support) :
    ∃ x ∈ N_u, clock = t x := by
  simp only [threeMajorityVote, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFinset_iff] at hmem
  obtain ⟨i, hi, j, hj, k, hk, tNew, htNew, heq⟩ := hmem
  have hcl : clock = tNew := (Prod.mk.inj heq).1.symm
  subst hcl
  rcases mem_support_threeMajorityStep htNew with rfl | rfl | rfl
  · exact ⟨i, hi, rfl⟩
  · exact ⟨j, hj, rfl⟩
  · exact ⟨k, hk, rfl⟩

/-- **Unanimous Consensus Preservation**: if every neighbor in `N_u` already has clock `c` and
`0 < ε`, then `threeMajorityVote` preserves clock `c` with probability `1` (and clears `N_u`). -/
theorem threeMajorityVote_unanimous {ι : Type*} (N_u : Finset ι) (hN : N_u.Nonempty)
    (t : ι → ℝ) (ε c : ℝ) (hε : 0 < ε) (hall : ∀ x ∈ N_u, t x = c) :
    threeMajorityVote N_u hN t ε = PMF.pure (c, ∅) := by
  have hstep : ∀ i ∈ N_u, ∀ j ∈ N_u, ∀ k ∈ N_u,
      (threeMajorityStep ε (t i) (t j) (t k)).map (fun tNew => (tNew, (∅ : Finset ι))) =
      PMF.pure (c, ∅) := by
    intro i hi j hj k hk
    rw [hall i hi, hall j hj, hall k hk]
    simp only [threeMajorityStep, sub_self, abs_zero, hε, or_self, ↓reduceIte, PMF.pure_map]
  ext p
  simp only [threeMajorityVote, PMF.bind_apply]
  have hsum :
      (∑' i, (PMF.uniformOfFinset N_u hN) i *
        ∑' j, (PMF.uniformOfFinset N_u hN) j *
          ∑' k, (PMF.uniformOfFinset N_u hN) k *
            ((threeMajorityStep ε (t i) (t j) (t k)).map (fun tNew => (tNew, (∅ : Finset ι)))) p) =
      (∑' i, (PMF.uniformOfFinset N_u hN) i *
        ∑' j, (PMF.uniformOfFinset N_u hN) j *
          ∑' k, (PMF.uniformOfFinset N_u hN) k * (PMF.pure (c, (∅ : Finset ι))) p) := by
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ N_u
    · congr 1
      refine tsum_congr fun j => ?_
      by_cases hj : j ∈ N_u
      · congr 1
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ N_u
        · rw [hstep i hi j hj k hk]
        · simp [PMF.uniformOfFinset_apply, hk]
      · simp [PMF.uniformOfFinset_apply, hj]
    · simp [PMF.uniformOfFinset_apply, hi]
  rw [hsum]
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Exact Two-Opinion Majority-Amplification Formula -/

private theorem threeMajorityStep_twoOpinion_apply {ε c₁ c₂ a b c : ℝ}
    (hε : 0 < ε) (hsep : ε ≤ |c₁ - c₂|)
    (ha : a = c₁ ∨ a = c₂) (hb : b = c₁ ∨ b = c₂) (hc : c = c₁ ∨ c = c₂) :
    threeMajorityStep ε a b c c₁ =
      if (a = c₁ ∧ b = c₁) ∨ (a = c₁ ∧ c = c₁) ∨ (b = c₁ ∧ c = c₁) then 1 else 0 := by
  have hne : c₁ ≠ c₂ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  have hsep' : ε ≤ |c₂ - c₁| := by rwa [abs_sub_comm]
  have hnot12 : ¬ |c₁ - c₂| < ε := not_lt.mpr hsep
  have hnot21 : ¬ |c₂ - c₁| < ε := not_lt.mpr hsep'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [threeMajorityStep, sub_self, abs_zero, hε, hnot12, hnot21, or_self, or_true,
      or_false, ↓reduceIte, PMF.pure_apply, hne, hne.symm, and_self, and_false, and_true]

/-- **Exact Two-Opinion Adoption Probability for Algorithm 1**:
suppose `S ⊆ N_u` holds clock `c₁`, `N_u \ S` holds clock `c₂`, and `|c₁ - c₂| ≥ ε > 0`.
Then the probability that `threeMajorityVote` adopts `(c₁, ∅)` is
`(|S|^3 + 3 * |S|^2 * |N_u \ S|) / |N_u|^3 = 3 p^2 - 2 p^3` where `p = |S| / |N_u|`. -/
theorem threeMajorityVote_twoOpinion_prob {ι : Type*} [DecidableEq ι]
    (N_u S : Finset ι) (hN : N_u.Nonempty) (hS : S ⊆ N_u)
    (t : ι → ℝ) (ε c₁ c₂ : ℝ) (hε : 0 < ε) (hsep : ε ≤ |c₁ - c₂|)
    (htS : ∀ x ∈ S, t x = c₁) (htRest : ∀ x ∈ N_u \ S, t x = c₂) :
    (threeMajorityVote N_u hN t ε (c₁, ∅)).toReal =
      3 * ((S.card : ℝ) / N_u.card) ^ 2 - 2 * ((S.card : ℝ) / N_u.card) ^ 3 := by
  have hne : c₁ ≠ c₂ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  have hNpos : (0 : ℝ) < N_u.card := Nat.cast_pos.mpr hN.card_pos
  have hNne : (N_u.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN.card_pos)
  have hNtop : (N_u.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N_u.card
  -- Evaluate the triple sum directly over `N_u`.
  have hval :
      threeMajorityVote N_u hN t ε (c₁, ∅) =
      ((N_u.card : ℝ≥0∞)⁻¹) ^ 3 *
        ∑ i ∈ N_u, ∑ j ∈ N_u, ∑ k ∈ N_u,
          (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ≥0∞) else 0) := by
    have hmap : ∀ (p : PMF ℝ), (p.map fun tNew => (tNew, (∅ : Finset ι))) (c₁, ∅) = p c₁ := by
      intro p
      simp only [PMF.map_apply, Prod.mk.injEq, and_true]
      rw [tsum_eq_single c₁]
      · simp
      · intro x hx
        simp [hx.symm]
    simp only [threeMajorityVote, PMF.bind_apply, hmap]
    rw [tsum_eq_sum (s := N_u) (fun i hi => by simp [PMF.uniformOfFinset_apply, hi])]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [tsum_eq_sum (s := N_u) (fun j hj => by simp [PMF.uniformOfFinset_apply, hj])]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tsum_eq_sum (s := N_u) (fun k hk => by simp [PMF.uniformOfFinset_apply, hk])]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hti : t i = c₁ ∨ t i = c₂ :=
      if h : i ∈ S then Or.inl (htS i h) else Or.inr (htRest i (Finset.mem_sdiff.mpr ⟨hi, h⟩))
    have htj : t j = c₁ ∨ t j = c₂ :=
      if h : j ∈ S then Or.inl (htS j h) else Or.inr (htRest j (Finset.mem_sdiff.mpr ⟨hj, h⟩))
    have htk : t k = c₁ ∨ t k = c₂ :=
      if h : k ∈ S then Or.inl (htS k h) else Or.inr (htRest k (Finset.mem_sdiff.mpr ⟨hk, h⟩))
    have hi_iff : t i = c₁ ↔ i ∈ S :=
      ⟨fun h => by_contra fun hns => hne (h.symm.trans (htRest i (Finset.mem_sdiff.mpr ⟨hi, hns⟩))),
        htS i⟩
    have hj_iff : t j = c₁ ↔ j ∈ S :=
      ⟨fun h => by_contra fun hns => hne (h.symm.trans (htRest j (Finset.mem_sdiff.mpr ⟨hj, hns⟩))),
        htS j⟩
    have hk_iff : t k = c₁ ↔ k ∈ S :=
      ⟨fun h => by_contra fun hns => hne (h.symm.trans (htRest k (Finset.mem_sdiff.mpr ⟨hk, hns⟩))),
        htS k⟩
    rw [threeMajorityStep_twoOpinion_apply hε hsep hti htj htk]
    simp only [hi_iff, hj_iff, hk_iff, PMF.uniformOfFinset_apply, hi, hj, hk, ↓reduceIte]
    ring
  -- Count the winning triples combinatorially: `|S|^3 + 3 * |S|^2 * (|N_u| - |S|)`.
  have hcount :
      (∑ i ∈ N_u, ∑ j ∈ N_u, ∑ k ∈ N_u,
        (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ) else 0)) =
      3 * (S.card : ℝ) ^ 2 * N_u.card - 2 * (S.card : ℝ) ^ 3 := by
    have hinner : ∀ i ∈ N_u, ∀ j ∈ N_u,
        (∑ k ∈ N_u,
          (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ) else 0)) =
        if i ∈ S ∧ j ∈ S then (N_u.card : ℝ)
        else if i ∈ S ∨ j ∈ S then (S.card : ℝ)
        else 0 := by
      intro i _ j _
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp only [hi, hj, and_false, false_and, false_or, or_false, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
        simp
      · simp only [hi, hj, false_and, false_or, true_and, or_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
        simp
      · simp [hi, hj]
    have hmid : ∀ i ∈ N_u,
        (∑ j ∈ N_u, ∑ k ∈ N_u,
          (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ) else 0)) =
        if i ∈ S then (S.card : ℝ) * N_u.card + (N_u.card - S.card : ℝ) * S.card
        else (S.card : ℝ) * S.card := by
      intro i hi
      rw [Finset.sum_congr rfl fun j hj => hinner i hi j hj]
      by_cases hiS : i ∈ S
      · simp only [hiS, true_and, true_or, ↓reduceIte]
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hcomp : (N_u.filter (fun j => j ∉ S)).card = N_u.card - S.card := by
          rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hS]
        rw [hcomp, Nat.cast_sub (Finset.card_le_card hS)]
      · simp only [hiS, false_and, false_or, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
          Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i hi => hmid i hi]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcomp : (N_u.filter (fun i => i ∉ S)).card = N_u.card - S.card := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hS]
    rw [hcomp, Nat.cast_sub (Finset.card_le_card hS)]
    ring
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsumReal :
      (∑ i ∈ N_u, ∑ j ∈ N_u, ∑ k ∈ N_u,
        (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ≥0∞) else 0)).toReal =
      ∑ i ∈ N_u, ∑ j ∈ N_u, ∑ k ∈ N_u,
        (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ S ∧ k ∈ S) ∨ (j ∈ S ∧ k ∈ S) then (1 : ℝ) else 0) := by
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ =>
      ENNReal.sum_ne_top.mpr fun k _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_sum (fun j _ =>
      ENNReal.sum_ne_top.mpr fun k _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_sum (fun k _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsumReal, hcount]
  have hNneR : (N_u.card : ℝ) ≠ 0 := ne_of_gt hNpos
  field_simp [hNneR]

/-- **Strict Majority Amplification**: whenever a strict majority `p ∈ (1/2, 1)` shares a clock
value, one three-majority vote strictly increases the probability of adopting it:
`p < 3 p^2 - 2 p^3`. -/
theorem threeMajority_strict_amplification {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    p < 3 * p ^ 2 - 2 * p ^ 3 := by
  have hdiff : 3 * p ^ 2 - 2 * p ^ 3 - p = p * (1 - p) * (2 * p - 1) := by ring
  have hpos : 0 < p * (1 - p) * (2 * p - 1) := by
    have h1 : 0 < p := by linarith
    have h2 : 0 < 1 - p := by linarith
    have h3 : 0 < 2 * p - 1 := by linarith
    exact mul_pos (mul_pos h1 h2) h3
  linarith

end Papers.arxiv_2603_12871
