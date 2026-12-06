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

public import Papers.arxiv_2601_12048.Basic

/-!
# Partition Shift Bijections and Andrews–Gordon Recurrence for $b_{r,i}(m,n)$

This module establishes the fundamental part-shift operations on integer partitions (`addOneToAll`,
`subOneFromAll`, `prependOnesAndAddOne`, `dropOnesAndSubOne`) and proves the bivariate
Andrews–Gordon fixed-length recurrence for Gordon's partition counts $b_{r,i}(m,n)$.

## Main declarations

* `Papers.arxiv_2601_12048.partitionOfEq`: cast a partition along an equality of sizes.
* `Papers.arxiv_2601_12048.addOneToAll`, `Papers.arxiv_2601_12048.subOneFromAll`,
  `Papers.arxiv_2601_12048.prependOnesAndAddOne`, `Papers.arxiv_2601_12048.dropOnesAndSubOne`:
  bijective part-increment and $1$-insertion/removal operations on `Nat.Partition`.
* `Papers.arxiv_2601_12048.b_card_zero_left`, `Papers.arxiv_2601_12048.b_card_eq_zero_of_lt`,
  `Papers.arxiv_2601_12048.b_card_one_eq_b_card_self`,
  `Papers.arxiv_2601_12048.b_card_succ_eq_add`: Andrews–Gordon fixed-length recurrence for
  $b_{r,i}(m,n)$.
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset

/-! ### 1. Partition size transport and cardinality bound -/

/-- Transport a partition `p : m.Partition` along an equality `h : m = n`. -/
def partitionOfEq {m n : ℕ} (p : m.Partition) (h : m = n) : n.Partition where
  parts := p.parts
  parts_pos := p.parts_pos
  parts_sum := h ▸ p.parts_sum

@[simp]
theorem parts_partitionOfEq {m n : ℕ} (p : m.Partition) (h : m = n) :
    (partitionOfEq p h).parts = p.parts := rfl

@[simp]
theorem descParts_partitionOfEq {m n : ℕ} (p : m.Partition) (h : m = n) :
    descParts (partitionOfEq p h) = descParts p := rfl

@[simp]
theorem ascParts_partitionOfEq {m n : ℕ} (p : m.Partition) (h : m = n) :
    ascParts (partitionOfEq p h) = ascParts p := rfl

private theorem card_le_sum_of_pos (s : Multiset ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha := hpos a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    omega

theorem card_le_of_partition {n : ℕ} (p : n.Partition) : p.parts.card ≤ n :=
  (card_le_sum_of_pos p.parts fun _ hx ↦ p.parts_pos hx).trans p.parts_sum.le

/-! ### 2. Partition shift operations (`± 1` and `1`-insertion/deletion) -/

/-- Add `1` to every part of a partition `p : n.Partition`, yielding a partition of
`n + p.parts.card` with all parts `≥ 2`. -/
def addOneToAll {n : ℕ} (p : n.Partition) : (n + p.parts.card).Partition where
  parts := p.parts.map (· + 1)
  parts_pos := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
    omega
  parts_sum := by
    change (p.parts.map fun x ↦ x + 1).sum = n + p.parts.card
    rw [Multiset.sum_map_add]
    simp [p.parts_sum]

@[simp]
theorem parts_addOneToAll {n : ℕ} (p : n.Partition) :
    (addOneToAll p).parts = p.parts.map (· + 1) := rfl

theorem card_addOneToAll {n : ℕ} (p : n.Partition) :
    (addOneToAll p).parts.card = p.parts.card := by
  simp

theorem two_le_of_mem_addOneToAll {n : ℕ} (p : n.Partition) {x : ℕ}
    (hx : x ∈ (addOneToAll p).parts) : 2 ≤ x := by
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
  have := p.parts_pos hy
  omega

theorem count_one_addOneToAll {n : ℕ} (p : n.Partition) :
    (addOneToAll p).parts.count 1 = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have := two_le_of_mem_addOneToAll p hmem
  omega

theorem count_succ_addOneToAll {n : ℕ} (p : n.Partition) (k : ℕ) :
    (addOneToAll p).parts.count (k + 1) = p.parts.count k := by
  rw [parts_addOneToAll]
  exact Multiset.count_map_eq_count' (· + 1) p.parts (fun _ _ h ↦ by dsimp at h; omega) k

private theorem eq_of_perm_of_pairwise {r : ℕ → ℕ → Prop} (anti : ∀ a b, r a b → r b a → a = b)
    {l₁ l₂ : List ℕ} (hperm : l₁.Perm l₂) (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hperm.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd hperm.symm.nil_eq (by simp)
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := hperm.mem_iff.mp List.mem_cons_self
      have hb_mem : b ∈ a :: as := hperm.symm.mem_iff.mp List.mem_cons_self
      have heq_ab : a = b := by
        rcases List.mem_cons.mp hb_mem with hba_eq | hbs
        · exact hba_eq.symm
        · rcases List.mem_cons.mp ha_mem with hab_eq | has
          · exact hab_eq
          · exact anti a b ((List.pairwise_cons.mp h₁).1 b hbs) ((List.pairwise_cons.mp h₂).1 a has)
      subst heq_ab
      congr 1
      exact ih ((List.perm_cons a).mp hperm) (List.pairwise_cons.mp h₁).2
        (List.pairwise_cons.mp h₂).2

private theorem count_map_succ_list (l : List ℕ) (k : ℕ) :
    (l.map (· + 1)).count (k + 1) = l.count k := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : a = k <;> simp [h]

theorem descParts_addOneToAll {n : ℕ} (p : n.Partition) :
    descParts (addOneToAll p) = (descParts p).map (· + 1) := by
  refine eq_of_perm_of_pairwise (r := (· ≥ ·)) (fun _ _ h1 h2 ↦ Nat.le_antisymm h2 h1) ?_
    (pairwise_ge_descParts _)
    ((pairwise_ge_descParts p).map (· + 1) fun _ _ h ↦ Nat.add_le_add_right h 1)
  rw [List.perm_iff_count]
  intro a
  rw [count_descParts]
  cases a with
  | zero =>
    have h0 : (addOneToAll p).parts.count 0 = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      have := (addOneToAll p).parts_pos hmem
      omega
    rw [h0, eq_comm, List.count_eq_zero]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
    omega
  | succ k =>
    rw [count_succ_addOneToAll, ← count_descParts, count_map_succ_list]

theorem ascParts_addOneToAll {n : ℕ} (p : n.Partition) :
    ascParts (addOneToAll p) = (ascParts p).map (· + 1) := by
  rw [← descParts_reverse, ← descParts_reverse, descParts_addOneToAll, List.map_reverse]

/-- Subtract `1` from every part of a partition `p : n.Partition` whose parts are all `≥ 2`. -/
def subOneFromAll {n : ℕ} (p : n.Partition) (h2 : ∀ x ∈ p.parts, 2 ≤ x) :
    (n - p.parts.card).Partition where
  parts := p.parts.map (· - 1)
  parts_pos := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := h2 y hy
    omega
  parts_sum := by
    have hsum : (p.parts.map (· - 1)).sum + p.parts.card = p.parts.sum := by
      have hmap : p.parts.map (fun x ↦ (x - 1) + 1) = p.parts := by
        calc
          p.parts.map (fun x ↦ (x - 1) + 1) = p.parts.map id :=
            Multiset.map_congr rfl fun x hx ↦ by have := h2 x hx; dsimp; omega
          _ = p.parts := Multiset.map_id p.parts
      have hadd : (p.parts.map fun x ↦ (x - 1) + 1).sum =
          (p.parts.map (· - 1)).sum + (p.parts.map fun _ ↦ 1).sum :=
        Multiset.sum_map_add
      rw [hmap] at hadd
      simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at hadd
      exact hadd.symm
    rw [p.parts_sum] at hsum
    omega

@[simp]
theorem parts_subOneFromAll {n : ℕ} (p : n.Partition) (h2 : ∀ x ∈ p.parts, 2 ≤ x) :
    (subOneFromAll p h2).parts = p.parts.map (· - 1) := rfl

theorem addOneToAll_subOneFromAll {n : ℕ} (p : n.Partition) (h2 : ∀ x ∈ p.parts, 2 ≤ x) :
    (addOneToAll (subOneFromAll p h2)).parts = p.parts := by
  simp only [parts_addOneToAll, parts_subOneFromAll, Multiset.map_map]
  exact (Multiset.map_congr rfl fun x hx ↦ by have := h2 x hx; dsimp; omega).trans
    (Multiset.map_id p.parts)

theorem subOneFromAll_addOneToAll {n : ℕ} (p : n.Partition) :
    (subOneFromAll (addOneToAll p)
      (fun _ hx ↦ two_le_of_mem_addOneToAll p hx)).parts = p.parts := by
  simp only [addOneToAll, subOneFromAll, Multiset.map_map]
  exact (Multiset.map_congr rfl fun _ _ ↦ rfl).trans (Multiset.map_id p.parts)

/-- Prepend `s` copies of `1` to `addOneToAll q`, yielding a partition of
`k + q.parts.card + s` with `q.parts.card + s` parts and `count 1 = s`. -/
def prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    (k + q.parts.card + s).Partition where
  parts := Multiset.replicate s 1 + (addOneToAll q).parts
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · rw [Multiset.mem_replicate] at h1; omega
    · exact (addOneToAll q).parts_pos h2
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, (addOneToAll q).parts_sum]
    omega

@[simp]
theorem card_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    (prependOnesAndAddOne s q).parts.card = q.parts.card + s := by
  simp [prependOnesAndAddOne, add_comm]

@[simp]
theorem count_one_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    (prependOnesAndAddOne s q).parts.count 1 = s := by
  change (Multiset.replicate s 1 + (addOneToAll q).parts).count 1 = s
  rw [Multiset.count_add, Multiset.count_replicate_self, count_one_addOneToAll, add_zero]

@[simp]
theorem count_add_two_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) (j : ℕ) :
    (prependOnesAndAddOne s q).parts.count (j + 2) = q.parts.count (j + 1) := by
  change (Multiset.replicate s 1 + (addOneToAll q).parts).count (j + 2) = q.parts.count (j + 1)
  rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right_iff.mpr (by omega), zero_add,
    count_succ_addOneToAll]

theorem ascParts_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    ascParts (prependOnesAndAddOne s q) = List.replicate s 1 ++ (ascParts q).map (· + 1) := by
  refine eq_of_perm_of_pairwise (r := (· ≤ ·)) (fun _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) ?_
    (pairwise_le_ascParts _) ?_
  · rw [List.perm_iff_count]
    intro a
    rw [count_ascParts, List.count_append, List.count_replicate]
    cases a with
    | zero =>
      have h0 : (prependOnesAndAddOne s q).parts.count 0 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have := (prependOnesAndAddOne s q).parts_pos hmem
        omega
      rw [h0, eq_comm, Nat.add_eq_zero_iff]
      refine ⟨by simp, List.count_eq_zero.mpr ?_⟩
      intro hmem; rcases List.mem_map.mp hmem with ⟨y, _, hy⟩; omega
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte,
          ← count_ascParts, count_map_succ_list]
        have h0 : (ascParts q).count 0 = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have := pos_of_mem_ascParts hmem
          omega
        simp [h0]
      | succ j' =>
        rw [count_add_two_prependOnesAndAddOne, ← count_ascParts, count_map_succ_list]
        have hne : (1 == j' + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hne]
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      (pairwise_le_ascParts q).map (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1), ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha
    rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
    omega

theorem descParts_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    descParts (prependOnesAndAddOne s q) = (descParts q).map (· + 1) ++ List.replicate s 1 := by
  have h := congrArg List.reverse (ascParts_prependOnesAndAddOne s q)
  rw [← descParts_reverse, List.reverse_reverse, List.reverse_append, List.reverse_replicate,
    ← descParts_reverse, List.map_reverse, List.reverse_reverse] at h
  exact h

/-- Remove all `1`s from `p : n.Partition` and subtract `1` from each remaining part. -/
def dropOnesAndSubOne {n : ℕ} (p : n.Partition) :
    (n - p.parts.card).Partition where
  parts := (p.parts.filter (· ≠ 1)).map (· - 1)
  parts_pos := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    obtain ⟨hyp, hy1⟩ := Multiset.mem_filter.mp hy
    have := p.parts_pos hyp
    omega
  parts_sum := by
    have hdecomp : p.parts = Multiset.replicate (p.parts.count 1) 1 + p.parts.filter (· ≠ 1) := by
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases ha : a = 1
      · subst ha; simp
      · simp [ha, eq_comm]
    have hcard : p.parts.card = p.parts.count 1 + (p.parts.filter (· ≠ 1)).card := by
      conv_lhs => rw [hdecomp]
      rw [Multiset.card_add, Multiset.card_replicate]
    have hsum1 : p.parts.sum = p.parts.count 1 + (p.parts.filter (· ≠ 1)).sum := by
      conv_lhs => rw [hdecomp]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsum2 : ((p.parts.filter (· ≠ 1)).map (· - 1)).sum + (p.parts.filter (· ≠ 1)).card =
        (p.parts.filter (· ≠ 1)).sum := by
      have hmap : (p.parts.filter (· ≠ 1)).map (fun x ↦ (x - 1) + 1) =
          p.parts.filter (· ≠ 1) := by
        calc
          (p.parts.filter (· ≠ 1)).map (fun x ↦ (x - 1) + 1) =
              (p.parts.filter (· ≠ 1)).map id := by
            refine Multiset.map_congr rfl fun x hx ↦ ?_
            obtain ⟨hxp, hx1⟩ := Multiset.mem_filter.mp hx
            have := p.parts_pos hxp
            dsimp; omega
          _ = p.parts.filter (· ≠ 1) := Multiset.map_id _
      have hadd : ((p.parts.filter (· ≠ 1)).map fun x ↦ (x - 1) + 1).sum =
          ((p.parts.filter (· ≠ 1)).map (· - 1)).sum +
            ((p.parts.filter (· ≠ 1)).map fun _ ↦ 1).sum :=
        Multiset.sum_map_add
      rw [hmap] at hadd
      simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at hadd
      exact hadd.symm
    rw [p.parts_sum] at hsum1
    omega

theorem dropOnesAndSubOne_prependOnesAndAddOne (s : ℕ) {k : ℕ} (q : k.Partition) :
    (dropOnesAndSubOne (prependOnesAndAddOne s q)).parts = q.parts := by
  simp only [dropOnesAndSubOne, prependOnesAndAddOne, Multiset.filter_add, Multiset.map_add]
  have h1 : (Multiset.replicate s 1).filter (· ≠ 1) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    omega
  have h2 : (addOneToAll q).parts.filter (· ≠ 1) = (addOneToAll q).parts := by
    rw [Multiset.filter_eq_self]
    intro a ha
    have := two_le_of_mem_addOneToAll q ha
    omega
  rw [h1, h2, Multiset.map_zero, zero_add]
  exact subOneFromAll_addOneToAll q

theorem prependOnesAndAddOne_dropOnesAndSubOne {n : ℕ} (p : n.Partition) :
    (prependOnesAndAddOne (p.parts.count 1) (dropOnesAndSubOne p)).parts = p.parts := by
  simp only [prependOnesAndAddOne, dropOnesAndSubOne, addOneToAll, Multiset.map_map]
  have hmap : ((p.parts.filter (· ≠ 1)).map ((· + 1) ∘ (· - 1))) = p.parts.filter (· ≠ 1) := by
    calc
      (p.parts.filter (· ≠ 1)).map ((· + 1) ∘ (· - 1)) =
          (p.parts.filter (· ≠ 1)).map id := by
        refine Multiset.map_congr rfl fun x hx ↦ ?_
        obtain ⟨hxp, hx1⟩ := Multiset.mem_filter.mp hx
        have := p.parts_pos hxp
        dsimp; omega
      _ = p.parts.filter (· ≠ 1) := Multiset.map_id _
  rw [hmap]
  ext a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases ha : a = 1
  · subst ha; simp
  · simp [ha, eq_comm]

/-! ### 3. Andrews–Gordon fixed-length recurrence for `b_{r,i}(m,n)` -/

theorem b_card_zero_left (r m n : ℕ) : b_card r 0 m n = 0 := by
  simp [b_card_def, isGordonB_iff, isGordonList_iff]

theorem b_card_eq_zero_of_lt {r i m n : ℕ} (hmn : n < m) : b_card r i m n = 0 := by
  rw [b_card_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := card_le_of_partition p
  omega

theorem b_card_eq_of_lt_pred {r i m n : ℕ} (hmi : m < i - 1) :
    b_card r i m n = b_card r (i - 1) m n := by
  rw [b_card_def, b_card_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, isGordonList_iff,
    count_descParts]
  constructor
  · rintro ⟨⟨_, hlist⟩, hm⟩
    have hc : p.parts.count 1 ≤ m := hm ▸ Multiset.count_le_card 1 p.parts
    exact ⟨⟨by omega, hlist⟩, hm⟩
  · rintro ⟨⟨hc, hlist⟩, hm⟩
    exact ⟨⟨by omega, hlist⟩, hm⟩

private theorem count_succ_add_count_le_length (l : List ℕ) (v : ℕ) :
    l.count (v + 1) + l.count v ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    by_cases h1 : a = v + 1
    · subst h1
      have hne : (v + 1 == v) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hne]; omega
    · by_cases h2 : a = v
      · subst h2
        have hne : (a == a + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hne]; omega
      · have hne1 : (a == v + 1) = false := beq_eq_false_iff_ne.mpr h1
        have hne2 : (a == v) = false := beq_eq_false_iff_ne.mpr h2
        simp [hne1, hne2]; omega

private theorem count_succ_add_count_le_of_isGordonList {r v : ℕ} (hr : 2 ≤ r) {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·))
    (hgap : ∀ j (hj : j + (r - 1) < l.length), l[j + (r - 1)] + 2 ≤ l[j]) :
    l.count (v + 1) + l.count v ≤ r - 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have has_sort : as.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    have has_gap : ∀ j (hj : j + (r - 1) < as.length), as[j + (r - 1)] + 2 ≤ as[j] := by
      intro j hj
      have hj' : (j + 1) + (r - 1) < (a :: as).length := by simp; omega
      have hidx : (j + 1) + (r - 1) = (j + (r - 1)) + 1 := by omega
      have h := hgap (j + 1) hj'
      simp only [hidx, List.getElem_cons_succ] at h
      exact h
    have ih_res := ih has_sort has_gap
    rw [List.count_cons, List.count_cons]
    by_cases ha_mem : a = v + 1 ∨ a = v
    · have ha_le : a ≤ v + 1 := by omega
      have hsum_step : (as.count (v + 1) + if (a == v + 1) = true then 1 else 0) +
          (as.count v + if (a == v) = true then 1 else 0) ≤
          as.count (v + 1) + as.count v + 1 := by
        by_cases h1 : a = v + 1
        · simp [h1]; omega
        · have h2 : a = v := by omega
          simp [h2]; omega
      by_contra hgt
      have has_len : r - 1 ≤ as.length := by
        have hsub := count_succ_add_count_le_length as v
        omega
      have hg0 := hgap 0 (by simp; omega)
      simp only [Nat.zero_add, List.getElem_cons_zero] at hg0
      have hr2_lt : r - 2 < as.length := by omega
      have has_r2 : as[r - 2]'hr2_lt + 2 ≤ a := by
        have hidx : r - 1 = (r - 2) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ] at hg0
        exact hg0
      have hcnt_drop : ∀ w, v ≤ w → (as.drop (r - 2)).count w = 0 := by
        intro w hw
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        rw [List.length_drop] at hidx_lt
        rw [List.getElem_drop] at hidx_eq
        rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
        · simp only [Nat.add_zero] at hidx_eq; omega
        · have hle := List.pairwise_iff_getElem.mp has_sort (r - 2) (r - 2 + idx)
            hr2_lt (by omega) (by omega)
          omega
      have hsp1 := congrArg (List.count (v + 1)) (List.take_append_drop (r - 2) as)
      have hsp2 := congrArg (List.count v) (List.take_append_drop (r - 2) as)
      rw [List.count_append, hcnt_drop (v + 1) (by omega), add_zero] at hsp1
      rw [List.count_append, hcnt_drop v le_rfl, add_zero] at hsp2
      have htk_sum : (as.take (r - 2)).count (v + 1) + (as.take (r - 2)).count v ≤ r - 2 := by
        have h1 := count_succ_add_count_le_length (as.take (r - 2)) v
        have h2 : (as.take (r - 2)).length ≤ r - 2 := List.length_take_le _ _
        omega
      omega
    · have hne1 : (a == v + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hne2 : (a == v) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hne1, hne2, ih_res]

/-- Boundary recurrence $b_{r,1}(m,n) = b_{r,r}(m, n - m)$ for $r \ge 2$ and $m \le n$. -/
theorem b_card_one_eq_b_card_self {r m n : ℕ} (hr : 2 ≤ r) (hmn : m ≤ n) :
    b_card r 1 m n = b_card r r m (n - m) := by
  rw [b_card_def, b_card_def]
  have htwo : ∀ p : n.Partition, isGordonB r 1 p → ∀ x ∈ p.parts, 2 ≤ x := by
    intro p hB x hx
    have hpos := p.parts_pos hx
    have hc1 : p.parts.count 1 = 0 := by
      have := (isGordonB_iff.mp hB).1
      rw [count_descParts] at this
      omega
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    exact absurd (Multiset.count_pos.mpr hx) (by omega)
  refine Finset.card_bij
    (fun p hp ↦
      have hp' := (Finset.mem_filter.mp hp).2
      partitionOfEq (subOneFromAll p (htwo p hp'.1)) (by simp [hp'.2]))
    ?_ ?_ ?_
  · intro p hp
    have hB := (Finset.mem_filter.mp hp).2.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, parts_partitionOfEq,
      descParts_partitionOfEq] at hp ⊢
    rcases hp with ⟨⟨_, hlist⟩, hm⟩
    obtain ⟨q, hq_def⟩ : ∃ q, subOneFromAll p (htwo p hB) = q := ⟨_, rfl⟩
    rw [hq_def]
    have hq_parts : (addOneToAll q).parts = p.parts := hq_def ▸ addOneToAll_subOneFromAll p _
    have hq_card : q.parts.card = m := by
      have := congrArg Multiset.card hq_parts
      rw [card_addOneToAll] at this
      omega
    have hq_desc : descParts p = (descParts q).map (· + 1) := by
      rw [descParts_def, ← descParts_addOneToAll q, descParts_def]
      exact congrArg (fun s : Multiset ℕ ↦ s.sort (· ≥ ·)) hq_parts.symm
    refine ⟨⟨?_, ?_⟩, hq_card⟩
    · have hq1 : q.parts.count 1 = p.parts.count 2 := by
        have := congrArg (Multiset.count 2) hq_parts
        rw [count_succ_addOneToAll] at this
        exact this
      have hp21_le : (descParts p).count 2 + (descParts p).count 1 ≤ r - 1 :=
        count_succ_add_count_le_of_isGordonList hr (pairwise_ge_descParts p) hlist
      rw [count_descParts, hq1, ← count_descParts]
      omega
    · rw [hq_desc] at hlist
      intro j hj
      have hj' : j + (r - 1) < ((descParts q).map (· + 1)).length := by simpa using hj
      have h2 := hlist j hj'
      simp only [List.getElem_map] at h2
      omega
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
    rcases hq with ⟨hBq, hqm⟩
    have hsum_eq : (n - m) + q.parts.card = n :=
      calc
        (n - m) + q.parts.card = (n - m) + m := by rw [hqm]
        _ = n := Nat.sub_add_cancel hmn
    let p : n.Partition := partitionOfEq (addOneToAll q) hsum_eq
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, isGordonB_iff,
        parts_partitionOfEq, descParts_partitionOfEq]
      rw [isGordonB_iff] at hBq
      rcases hBq with ⟨_, hlist⟩
      have hcnt : (addOneToAll q).parts.count 1 = 0 := count_one_addOneToAll q
      refine ⟨⟨by rw [count_descParts]; omega, ?_⟩, by simp [hqm]⟩
      rw [descParts_addOneToAll]
      intro j hj
      have hj' : j + (r - 1) < (descParts q).length := by simpa using hj
      have h2 := hlist j hj'
      simp only [List.getElem_map]
      omega
    · ext1
      simp only [p, parts_partitionOfEq, subOneFromAll, addOneToAll, Multiset.map_map]
      exact (Multiset.map_congr rfl fun _ _ ↦ rfl).trans (Multiset.map_id q.parts)

/-- Main bivariate Andrews–Gordon recurrence:
$b_{r,i}(m,n) = b_{r,i-1}(m,n) + b_{r,r-i+1}(m - (i - 1), n - m)$ for $2 \le i \le r$,
$i - 1 \le m$, and $m \le n$. -/
theorem b_card_succ_eq_add {r i m n : ℕ} (hr : 2 ≤ r) (hi2 : 2 ≤ i) (hir : i ≤ r)
    (him : i - 1 ≤ m) (hmn : m ≤ n) :
    b_card r i m n = b_card r (i - 1) m n + b_card r (r - i + 1) (m - (i - 1)) (n - m) := by
  have hsplit : b_card r i m n =
      #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 ≤ i - 2} +
      #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1} := by
    rw [b_card_def]
    have heq : (Finset.univ.filter fun p : n.Partition ↦ isGordonB r i p ∧ p.parts.card = m) =
        (Finset.univ.filter fun p : n.Partition ↦
          isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 ≤ i - 2) ∪
        (Finset.univ.filter fun p : n.Partition ↦
          isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hB, hm⟩
        have hc1 := (isGordonB_iff.mp hB).1
        rw [count_descParts] at hc1
        by_cases heq1 : p.parts.count 1 = i - 1
        · exact Or.inr ⟨hB, hm, heq1⟩
        · exact Or.inl ⟨hB, hm, by omega⟩
      · rintro (⟨hB, hm, _⟩ | ⟨hB, hm, _⟩) <;> exact ⟨hB, hm⟩
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hterm1 :
      #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 ≤ i - 2} =
        b_card r (i - 1) m n := by
    rw [b_card_def]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, isGordonList_iff,
      count_descParts]
    constructor
    · rintro ⟨⟨_, hlist⟩, hm, hc⟩
      exact ⟨⟨by omega, hlist⟩, hm⟩
    · rintro ⟨⟨hc, hlist⟩, hm⟩
      exact ⟨⟨by omega, hlist⟩, hm, by omega⟩
  rw [hsplit, hterm1]
  congr 1
  rw [b_card_def]
  refine Finset.card_bij
    (fun p hp ↦
      have hm := (Finset.mem_filter.mp hp).2.2.1
      partitionOfEq (dropOnesAndSubOne p) (by simp [hm]))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, parts_partitionOfEq,
      descParts_partitionOfEq] at hp ⊢
    rcases hp with ⟨⟨_, hlist⟩, hm, hc1⟩
    obtain ⟨q, hq_def⟩ : ∃ q, dropOnesAndSubOne p = q := ⟨_, rfl⟩
    rw [hq_def]
    have hp_parts : (prependOnesAndAddOne (i - 1) q).parts = p.parts := by
      rw [← hq_def, ← hc1]; exact prependOnesAndAddOne_dropOnesAndSubOne p
    have hq_card : q.parts.card = m - (i - 1) := by
      have := congrArg Multiset.card hp_parts
      rw [card_prependOnesAndAddOne] at this
      omega
    have hp_desc : descParts p = (descParts q).map (· + 1) ++ List.replicate (i - 1) 1 := by
      rw [← descParts_prependOnesAndAddOne]
      simp [descParts_def, hp_parts]
    refine ⟨⟨?_, ?_⟩, hq_card⟩
    · have hq1 : q.parts.count 1 = p.parts.count 2 := by
        have := congrArg (Multiset.count 2) hp_parts
        rw [count_add_two_prependOnesAndAddOne (i - 1) q 0] at this
        exact this
      have hp21_le : (descParts p).count 2 + (descParts p).count 1 ≤ r - 1 :=
        count_succ_add_count_le_of_isGordonList hr (pairwise_ge_descParts p) hlist
      rw [← count_descParts] at hc1
      rw [count_descParts, hq1, ← count_descParts]
      omega
    · rw [hp_desc] at hlist
      intro j hj
      have hj' : j + (r - 1) <
          ((descParts q).map (· + 1) ++ List.replicate (i - 1) 1).length := by
        simp only [List.length_append, List.length_map, List.length_replicate,
          length_descParts] at hj ⊢
        omega
      have hgap := hlist j hj'
      have hj_lt : j < ((descParts q).map (· + 1)).length := by
        simp only [List.length_map, length_descParts] at hj ⊢; omega
      have hjr_lt : j + (r - 1) < ((descParts q).map (· + 1)).length := by
        simp only [List.length_map, length_descParts] at hj ⊢; omega
      rw [List.getElem_append_left hj_lt, List.getElem_append_left hjr_lt,
        List.getElem_map, List.getElem_map] at hgap
      omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hc1 := (Finset.mem_filter.mp hp₁).2.2.2
    have hc2 := (Finset.mem_filter.mp hp₂).2.2.2
    have hp₁_parts : p₁.parts = (prependOnesAndAddOne (i - 1) (dropOnesAndSubOne p₁)).parts := by
      rw [← hc1]; exact (prependOnesAndAddOne_dropOnesAndSubOne p₁).symm
    have hp₂_parts : p₂.parts = (prependOnesAndAddOne (i - 1) (dropOnesAndSubOne p₂)).parts := by
      rw [← hc2]; exact (prependOnesAndAddOne_dropOnesAndSubOne p₂).symm
    ext1
    rw [hp₁_parts, hp₂_parts]
    have hsub : (dropOnesAndSubOne p₁).parts = (dropOnesAndSubOne p₂).parts :=
      congrArg Nat.Partition.parts heq
    simp [prependOnesAndAddOne, addOneToAll, hsub]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hBq, hqm⟩
    have hqm' : q.parts.card + (i - 1) = m := by omega
    have hsum_eq : (n - m) + q.parts.card + (i - 1) = n :=
      calc
        (n - m) + q.parts.card + (i - 1) = (n - m) + (q.parts.card + (i - 1)) := by ring
        _ = (n - m) + m := by rw [hqm']
        _ = n := Nat.sub_add_cancel hmn
    let p : n.Partition := partitionOfEq (prependOnesAndAddOne (i - 1) q) hsum_eq
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, isGordonB_iff,
        parts_partitionOfEq, descParts_partitionOfEq]
      rw [isGordonB_iff] at hBq
      rcases hBq with ⟨hq1, hlist⟩
      refine ⟨⟨by rw [count_descParts, count_one_prependOnesAndAddOne]; omega, ?_⟩,
        by simp [hqm'], count_one_prependOnesAndAddOne (i - 1) q⟩
      rw [descParts_prependOnesAndAddOne]
      intro j hj
      have hj_len : j + (r - 1) < q.parts.card + (i - 1) := by
        simpa [length_descParts] using hj
      by_cases hjr_in : j + (r - 1) < q.parts.card
      · have hjr_q : j + (r - 1) < (descParts q).length := by rw [length_descParts]; exact hjr_in
        have hj_lt : j < ((descParts q).map (· + 1)).length := by
          simp only [List.length_map, length_descParts]; omega
        have hjr_lt : j + (r - 1) < ((descParts q).map (· + 1)).length := by
          simp only [List.length_map, length_descParts]; omega
        rw [List.getElem_append_left hj_lt, List.getElem_append_left hjr_lt,
          List.getElem_map, List.getElem_map]
        have := hlist j hjr_q
        omega
      · have hjr_ge : ((descParts q).map (· + 1)).length ≤ j + (r - 1) := by
          simp only [List.length_map, length_descParts]; omega
        rw [List.getElem_append_right hjr_ge, List.getElem_replicate]
        by_cases hj_in : j < q.parts.card
        · have hj_lt : j < ((descParts q).map (· + 1)).length := by
            simp only [List.length_map, length_descParts]; omega
          rw [List.getElem_append_left hj_lt, List.getElem_map]
          have hq_j_lt : j < (descParts q).length := by rw [length_descParts]; exact hj_in
          have hpos := pos_of_mem_descParts (List.getElem_mem hq_j_lt)
          by_cases hq_eq1 : (descParts q)[j]'hq_j_lt = 1
          · have hcnt1_ge : q.parts.card - j ≤ (descParts q).count 1 := by
              have hpair := List.pairwise_iff_getElem.mp (pairwise_ge_descParts q)
              have hdrop_eq : (descParts q).drop j = List.replicate (q.parts.card - j) 1 := by
                refine List.ext_getElem (by simp [length_descParts]) fun t ht1 ht2 ↦ ?_
                rw [List.getElem_drop, List.getElem_replicate]
                have htj : j + t < (descParts q).length := by
                  rw [List.length_drop, length_descParts] at ht1
                  rw [length_descParts]
                  omega
                rcases Nat.eq_zero_or_pos t with rfl | ht_pos
                · simp [hq_eq1]
                · have h1 := hpair j (j + t) hq_j_lt htj (by omega)
                  have h2 := pos_of_mem_descParts
                    (List.getElem_mem (l := descParts q) (n := j + t) htj)
                  omega
              have hsplit := congrArg (List.count 1) (List.take_append_drop j (descParts q))
              rw [List.count_append, hdrop_eq, List.count_replicate_self] at hsplit
              omega
            rw [count_descParts] at hcnt1_ge
            rw [count_descParts] at hq1
            have hcard_le : q.parts.card ≤ j + (r - i) := by omega
            omega
          · omega
        · have hj_ge : ((descParts q).map (· + 1)).length ≤ j := by
            simp only [List.length_map, length_descParts]; omega
          rw [List.getElem_append_right hj_ge, List.getElem_replicate]
          omega
    · ext1
      rw [parts_partitionOfEq]
      exact dropOnesAndSubOne_prependOnesAndAddOne (i - 1) q

end Papers.arxiv_2601_12048
