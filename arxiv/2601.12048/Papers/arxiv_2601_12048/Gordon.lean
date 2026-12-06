module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.PartitionShifts

/-!
# Boundary and Shift Lemmas for Afsharijoo's Companion Class $\mathcal{C}_{r,i}(n)$

This module proves the shift-by-one boundary identity $c_{r,1}(m,n) = c_{r,r}(m, n - m)$ and
vanishing $c_{r,i}(m,n) = 0$ for $m > n$ for Afsharijoo's fixed-length partition counts
$c_{r,i}(m,n)$.

## Main declarations

* `Papers.arxiv_2601_12048.c_card_zero_zero`: $c_{0,0}(m,n) = 0$ for $m > 0$ or $n > 0$.
* `Papers.arxiv_2601_12048.c_card_eq_zero_of_lt`: $c_{r,i}(m,n) = 0$ for $n < m$.
* `Papers.arxiv_2601_12048.c_card_one_eq_c_card_self`: $c_{r,1}(m,n) = c_{r,r}(m, n - m)$.
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset

/-! ### 1. Boundary and shift lemmas for `c_{r,i}(m,n)` -/

theorem c_card_zero_zero {m n : ℕ} (hpos : 0 < m ∨ 0 < n) : c_card 0 0 m n = 0 := by
  rw [c_card_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rw [isAfsharijooC_iff, Nat.sub_self] at hp
  have hlen := congrArg List.length hp.1
  rw [peelAfsharijooSteps_zero_zero, length_ascParts, List.length_nil] at hlen
  have hsum := p.parts_sum
  rw [Multiset.card_eq_zero.mp hlen, Multiset.sum_zero] at hsum
  subst hsum
  simp at hp
  omega

theorem c_card_eq_zero_of_lt {r i m n : ℕ} (hmn : n < m) : c_card r i m n = 0 := by
  rw [c_card_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := card_le_of_partition p
  omega

private theorem drop_map_add_one (k : ℕ) (l : List ℕ) :
    (l.map (· + 1)).drop k = (l.drop k).map (· + 1) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x xs => simp only [List.map_cons, List.drop_succ_cons, ih]

private theorem peelAfsharijoo_one_map_add_one {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) :
    peelAfsharijoo 1 (l.map (· + 1)) = (peelAfsharijoo 0 l).map (· + 1) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hx : 1 ≤ x := hpos x List.mem_cons_self
    simp only [List.map_cons, peelAfsharijoo_cons, Nat.add_sub_cancel, Nat.sub_zero]
    exact drop_map_add_one x (x :: xs)

private theorem peelAfsharijooSteps_zero_map_add_one (k : ℕ) {l : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    peelAfsharijooSteps 0 k (l.map (· + 1)) = (peelAfsharijooSteps k 0 l).map (· + 1) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [peelAfsharijooSteps_zero_succ, peelAfsharijooSteps_succ_left,
      peelAfsharijoo_one_map_add_one hpos]
    refine ih fun x hx ↦ ?_
    cases l with
    | nil => simp at hx
    | cons a as =>
      rw [peelAfsharijoo_cons] at hx
      exact hpos x (List.mem_of_mem_drop hx)

private theorem peelAfsharijooSteps_zero_one_cons (k : ℕ) (xs : List ℕ) :
    peelAfsharijooSteps 0 k (1 :: xs) = 1 :: xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Boundary recurrence $c_{r,1}(m,n) = c_{r,r}(m, n - m)$ for $m \le n$. -/
theorem c_card_one_eq_c_card_self {r m n : ℕ} (hmn : m ≤ n) :
    c_card r 1 m n = c_card r r m (n - m) := by
  rw [c_card_def, c_card_def]
  have htwo : ∀ p : n.Partition, isAfsharijooC r 1 p → ∀ x ∈ p.parts, 2 ≤ x := by
    intro p hC x hx
    have hpos := p.parts_pos hx
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    have hasc_mem : 1 ∈ ascParts p := mem_ascParts_iff.mpr hx
    cases hasc : ascParts p with
    | nil => rw [hasc] at hasc_mem; simp at hasc_mem
    | cons a as =>
      have ha1 : a = 1 := by
        have hpair := List.pairwise_cons.mp (hasc ▸ pairwise_le_ascParts p)
        have ha_pos : 1 ≤ a := pos_of_mem_ascParts (hasc ▸ List.mem_cons_self)
        rcases List.mem_cons.mp (hasc ▸ hasc_mem) with h1 | hmem'
        · exact h1.symm
        · have := hpair.1 1 hmem'; omega
      subst ha1
      rw [isAfsharijooC_iff, Nat.sub_self, hasc, peelAfsharijooSteps_zero_one_cons] at hC
      simp at hC
  refine Finset.card_bij
    (fun p hp ↦
      have hp' := (Finset.mem_filter.mp hp).2
      partitionOfEq (subOneFromAll p (htwo p hp'.1)) (by simp [hp'.2]))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parts_partitionOfEq] at hp ⊢
    rcases hp with ⟨hC, hm⟩
    obtain ⟨q, hq_def⟩ : ∃ q, subOneFromAll p (htwo p hC) = q := ⟨_, rfl⟩
    rw [hq_def]
    have hq_parts : (addOneToAll q).parts = p.parts := hq_def ▸ addOneToAll_subOneFromAll p _
    have hq_card : q.parts.card = m := by
      have := congrArg Multiset.card hq_parts
      rw [card_addOneToAll] at this
      omega
    have hq_asc : ascParts p = (ascParts q).map (· + 1) := by
      rw [ascParts_def, ← ascParts_addOneToAll q, ascParts_def]
      exact congrArg (fun s : Multiset ℕ ↦ s.sort (· ≤ ·)) hq_parts.symm
    refine ⟨?_, hq_card⟩
    rw [isAfsharijooC_iff, Nat.sub_self] at hC ⊢
    rw [hq_asc, peelAfsharijooSteps_zero_map_add_one (r - 1)
      (fun x hx ↦ pos_of_mem_ascParts hx), List.map_eq_nil_iff] at hC
    exact hC
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hp₁_parts : p₁.parts = (addOneToAll (subOneFromAll p₁ (htwo p₁ h1.1))).parts :=
      (addOneToAll_subOneFromAll p₁ (htwo p₁ h1.1)).symm
    have hp₂_parts : p₂.parts = (addOneToAll (subOneFromAll p₂ (htwo p₂ h2.1))).parts :=
      (addOneToAll_subOneFromAll p₂ (htwo p₂ h2.1)).symm
    ext1
    rw [hp₁_parts, hp₂_parts]
    have hsub : (subOneFromAll p₁ (htwo p₁ h1.1)).parts =
        (subOneFromAll p₂ (htwo p₂ h2.1)).parts :=
      congrArg Nat.Partition.parts heq
    rw [parts_addOneToAll, parts_addOneToAll, hsub]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hCq, hqm⟩
    have hsum_eq : (n - m) + q.parts.card = n :=
      calc
        (n - m) + q.parts.card = (n - m) + m := by rw [hqm]
        _ = n := Nat.sub_add_cancel hmn
    let p : n.Partition := partitionOfEq (addOneToAll q) hsum_eq
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, isAfsharijooC_iff,
        parts_partitionOfEq, ascParts_partitionOfEq]
      refine ⟨?_, by simp [hqm]⟩
      rw [isAfsharijooC_iff, Nat.sub_self] at hCq
      rw [ascParts_addOneToAll, peelAfsharijooSteps_zero_map_add_one (r - 1)
        (fun x hx ↦ pos_of_mem_ascParts hx), hCq, List.map_nil]
    · ext1
      dsimp only [p]
      rw [parts_partitionOfEq, parts_subOneFromAll, parts_partitionOfEq, parts_addOneToAll,
        Multiset.map_map]
      exact (Multiset.map_congr rfl fun _ _ ↦ rfl).trans (Multiset.map_id q.parts)

end Papers.arxiv_2601_12048
