module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Colored Knapsack Problem: Core Definitions and Running Example

This module formalizes the foundational definitions of the Colored Knapsack Problem
($\mathrm{ColKP}$) from Section 1 of Ciccarelli and Furini (`arXiv:2609.17713v1`), together with the
alternating-color ordering equivalence, uniqueness of critical colors, optimal value
characterization, and the 5-item, 2-color running example.

## Main declarations

- `ColoredKnapsack`: an instance of the Colored Knapsack Problem with $n$ items, $m$ colors,
  positive integer capacity $b$, positive integer weights $w_i$, integer profits $p_i$, and
  item colors $\kappa_i$.
- `ColoredKnapsack.totalWeight`, `ColoredKnapsack.totalProfit`, `ColoredKnapsack.colorClass`,
  `ColoredKnapsack.colorCount`, `ColoredKnapsack.maxColorCount`.
- `ColoredKnapsack.IsDominantColor`, `ColoredKnapsack.IsColorFeasible`,
  `ColoredKnapsack.IsFeasible`, `ColoredKnapsack.IsCriticalColor`.
- `ColoredKnapsack.isColorFeasible_iff_forall_colorCount`,
  `ColoredKnapsack.isColorFeasible_iff_exists_alternating_list`,
  `ColoredKnapsack.IsCriticalColor.unique`.
- `ColoredKnapsack.opt`, `ColoredKnapsack.IsOptimal`, `ColoredKnapsack.exists_isOptimal`,
  `ColoredKnapsack.pMax`, `ColoredKnapsack.withProfit`.
- `runningExample`: the 5-item, 2-color instance of Example 1.1 with $\mathrm{OPT} = 17$.

## Source correspondence

- Section 1 (`manuscript.tex`, lines 99–256): core problem definitions and notation.
- Eq. (1.1)–(1.2) (`manuscript.tex`, lines 122–134):
  `ColoredKnapsack.isColorFeasible_iff_forall_colorCount` and
  `ColoredKnapsack.isColorFeasible_iff_exists_alternating_list`.
- Eq. (1.3) (`manuscript.tex`, lines 136–142): `ColoredKnapsack.opt`,
  `ColoredKnapsack.IsOptimal`, and `ColoredKnapsack.IsCriticalColor.unique`.
- Example 1.1 (`manuscript.tex`, lines 145–249): `runningExample`,
  `runningExample_kp_not_colorFeasible`, and `runningExample_isOptimal_star`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

/-- An instance of the Colored Knapsack Problem ($\mathrm{ColKP}$) with $n$ items and $m$ colors:
each item $i \in \{0, \dots, n - 1\}$ has positive integer weight $w_i > 0$, integer profit
$p_i \in \mathbb{Z}$, and color $\kappa_i \in \{0, \dots, m - 1\}$, subject to positive integer
knapsack capacity $b > 0$. -/
@[ext]
structure ColoredKnapsack (n m : ℕ) where
  /-- Knapsack capacity $b \in \mathbb{Z}_{>0}$. -/
  capacity : ℤ
  /-- Item weights $w_i \in \mathbb{Z}_{>0}$. -/
  weight : Fin n → ℤ
  /-- Item profits $p_i \in \mathbb{Z}$. -/
  profit : Fin n → ℤ
  /-- Item color assignment $\kappa_i \in \{0, \dots, m - 1\}$. -/
  color : Fin n → Fin m
  /-- Positivity of knapsack capacity $b > 0$. -/
  capacity_pos : 0 < capacity
  /-- Positivity of every item weight $w_i > 0$. -/
  weight_pos : ∀ i : Fin n, 0 < weight i

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Replace the profit vector of a `ColoredKnapsack` instance while preserving capacity, weights,
and colors. -/
@[expose] def withProfit (p' : Fin n → ℤ) : ColoredKnapsack n m where
  capacity := I.capacity
  weight := I.weight
  profit := p'
  color := I.color
  capacity_pos := I.capacity_pos
  weight_pos := I.weight_pos

@[simp]
theorem withProfit_capacity (p' : Fin n → ℤ) : (I.withProfit p').capacity = I.capacity := rfl

@[simp]
theorem withProfit_weight (p' : Fin n → ℤ) : (I.withProfit p').weight = I.weight := rfl

@[simp]
theorem withProfit_profit (p' : Fin n → ℤ) : (I.withProfit p').profit = p' := rfl

@[simp]
theorem withProfit_color (p' : Fin n → ℤ) : (I.withProfit p').color = I.color := rfl

/-- Total weight $w(S) = \sum_{i \in S} w_i$ of a subset $S$ of items. -/
@[expose] def totalWeight (S : Finset (Fin n)) : ℤ :=
  ∑ i ∈ S, I.weight i

theorem totalWeight_def (S : Finset (Fin n)) :
    I.totalWeight S = ∑ i ∈ S, I.weight i := rfl

@[simp]
theorem totalWeight_empty : I.totalWeight ∅ = 0 := by
  simp [totalWeight]

@[simp]
theorem totalWeight_singleton (i : Fin n) : I.totalWeight {i} = I.weight i := by
  simp [totalWeight]

theorem totalWeight_nonneg (S : Finset (Fin n)) : 0 ≤ I.totalWeight S := by
  unfold totalWeight
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (I.weight_pos i)

theorem totalWeight_mono {S T : Finset (Fin n)} (hST : S ⊆ T) :
    I.totalWeight S ≤ I.totalWeight T := by
  unfold totalWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ le_of_lt (I.weight_pos i)

theorem totalWeight_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.totalWeight (insert i S) = I.weight i + I.totalWeight S := by
  simp [totalWeight, Finset.sum_insert hi]

theorem totalWeight_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.totalWeight (S.erase i) = I.totalWeight S - I.weight i := by
  have h := I.totalWeight_insert (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

/-- Total profit $p(S) = \sum_{i \in S} p_i$ of a subset $S$ of items. -/
@[expose] def totalProfit (S : Finset (Fin n)) : ℤ :=
  ∑ i ∈ S, I.profit i

theorem totalProfit_def (S : Finset (Fin n)) :
    I.totalProfit S = ∑ i ∈ S, I.profit i := rfl

@[simp]
theorem totalProfit_empty : I.totalProfit ∅ = 0 := by
  simp [totalProfit]

@[simp]
theorem totalProfit_singleton (i : Fin n) : I.totalProfit {i} = I.profit i := by
  simp [totalProfit]

@[simp]
theorem withProfit_totalWeight (p' : Fin n → ℤ) (S : Finset (Fin n)) :
    (I.withProfit p').totalWeight S = I.totalWeight S := rfl

theorem withProfit_totalProfit (p' : Fin n → ℤ) (S : Finset (Fin n)) :
    (I.withProfit p').totalProfit S = ∑ i ∈ S, p' i := rfl

theorem totalProfit_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.totalProfit (insert i S) = I.profit i + I.totalProfit S := by
  simp [totalProfit, Finset.sum_insert hi]

theorem totalProfit_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.totalProfit (S.erase i) = I.totalProfit S - I.profit i := by
  have h := I.totalProfit_insert (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

/-- Color class $\mathcal{I}_c = \{i \in \mathcal{I} : \kappa_i = c\}$ of all items of color $c$. -/
@[expose] def colorClass (c : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ I.color i = c

theorem mem_colorClass_iff {c : Fin m} {i : Fin n} :
    i ∈ I.colorClass c ↔ I.color i = c := by
  simp [colorClass]

/-- Number $k_c(S) = |S \cap \mathcal{I}_c|$ of items of color $c$ in $S$. -/
@[expose] def colorCount (S : Finset (Fin n)) (c : Fin m) : ℕ :=
  (S ∩ I.colorClass c).card

theorem colorCount_def (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c = (S ∩ I.colorClass c).card := rfl

theorem colorCount_eq_card_filter (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c = (S.filter fun i ↦ I.color i = c).card := by
  apply congrArg Finset.card
  ext i
  simp [colorClass]

@[simp]
theorem colorCount_empty (c : Fin m) : I.colorCount ∅ c = 0 := by
  simp [colorCount]

theorem colorCount_le_card (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c ≤ S.card :=
  Finset.card_le_card Finset.inter_subset_left

theorem card_sdiff_colorClass (S : Finset (Fin n)) (c : Fin m) :
    (S \ I.colorClass c).card + I.colorCount S c = S.card := by
  simp [colorCount, Finset.card_sdiff_add_card_inter]

theorem sum_colorCount (S : Finset (Fin n)) :
    ∑ c : Fin m, I.colorCount S c = S.card := by
  simp_rw [colorCount_eq_card_filter]
  rw [← Finset.card_biUnion]
  · apply congrArg Finset.card
    ext i
    simp
  · intro c₁ _ c₂ _ hne
    change Disjoint (S.filter fun i ↦ I.color i = c₁) (S.filter fun i ↦ I.color i = c₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

theorem colorCount_insert_of_eq {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.colorCount (insert i S) (I.color i) = I.colorCount S (I.color i) + 1 := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_insert]
  simp [hi]

theorem colorCount_insert_of_ne {S : Finset (Fin n)} {i : Fin n} {c : Fin m}
    (hc : I.color i ≠ c) :
    I.colorCount (insert i S) c = I.colorCount S c := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_insert]
  simp [hc]

theorem colorCount_erase_of_eq {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.colorCount (S.erase i) (I.color i) + 1 = I.colorCount S (I.color i) := by
  have h := I.colorCount_insert_of_eq (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  exact h.symm

theorem colorCount_erase_of_ne {S : Finset (Fin n)} {i : Fin n} {c : Fin m}
    (hc : I.color i ≠ c) :
    I.colorCount (S.erase i) c = I.colorCount S c := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_erase]
  have hi : i ∉ S.filter fun j ↦ I.color j = c := by simp [hc]
  rw [Finset.erase_eq_of_notMem hi]

/-- Maximum color multiplicity $d(S) = \max \{k_c(S) : c \in \mathcal{C}\}$ in $S$. -/
@[expose] def maxColorCount (S : Finset (Fin n)) : ℕ :=
  Finset.univ.sup fun c ↦ I.colorCount S c

theorem maxColorCount_def (S : Finset (Fin n)) :
    I.maxColorCount S = Finset.univ.sup fun c ↦ I.colorCount S c := rfl

@[simp]
theorem maxColorCount_empty : I.maxColorCount ∅ = 0 := by
  simp [maxColorCount]

theorem colorCount_le_maxColorCount (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c ≤ I.maxColorCount S :=
  Finset.le_sup (Finset.mem_univ c)

theorem maxColorCount_le_iff {S : Finset (Fin n)} {k : ℕ} :
    I.maxColorCount S ≤ k ↔ ∀ c : Fin m, I.colorCount S c ≤ k := by
  simp [maxColorCount]

theorem exists_colorCount_eq_maxColorCount_of_nonempty {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ c : Fin m, I.colorCount S c = I.maxColorCount S := by
  obtain ⟨i, _⟩ := hS
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨I.color i, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hm
    (fun c ↦ I.colorCount S c)
  exact ⟨c, hc.symm⟩

/-- A color $c \in \mathcal{C}$ is *dominant* in $S$ if $k_c(S) = d(S)$. -/
@[expose] def IsDominantColor (S : Finset (Fin n)) (c : Fin m) : Prop :=
  I.colorCount S c = I.maxColorCount S

theorem isDominantColor_iff {S : Finset (Fin n)} {c : Fin m} :
    I.IsDominantColor S c ↔ I.colorCount S c = I.maxColorCount S := Iff.rfl

theorem exists_isDominantColor {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ c : Fin m, I.IsDominantColor S c :=
  I.exists_colorCount_eq_maxColorCount_of_nonempty hS

theorem two_mul_maxColorCount_le_iff {S : Finset (Fin n)} {k : ℕ} :
    2 * I.maxColorCount S ≤ k ↔ ∀ c : Fin m, 2 * I.colorCount S c ≤ k := by
  constructor
  · intro h c
    have hc := I.colorCount_le_maxColorCount S c
    omega
  · intro h
    rcases eq_empty_or_nonempty S with rfl | hS
    · simp
    · obtain ⟨c, hc⟩ := I.exists_isDominantColor hS
      rw [← hc]
      exact h c

/-- A subset $S \subseteq \mathcal{I}$ is *color-feasible* if $2 d(S) \le |S| + 1$. -/
@[expose] def IsColorFeasible (S : Finset (Fin n)) : Prop :=
  2 * I.maxColorCount S ≤ S.card + 1

instance instDecidableIsColorFeasible (S : Finset (Fin n)) :
    Decidable (I.IsColorFeasible S) :=
  Nat.decLe _ _

theorem isColorFeasible_iff {S : Finset (Fin n)} :
    I.IsColorFeasible S ↔ 2 * I.maxColorCount S ≤ S.card + 1 := Iff.rfl

/-- Equivalence between $2 d(S) \le |S| + 1$ and $k_c(S) \le |S \setminus \mathcal{I}_c| + 1$
for every color $c \in \mathcal{C}$. -/
theorem isColorFeasible_iff_forall_colorCount (S : Finset (Fin n)) :
    I.IsColorFeasible S ↔ ∀ c : Fin m, I.colorCount S c ≤ (S \ I.colorClass c).card + 1 := by
  rw [isColorFeasible_iff]
  constructor
  · intro h c
    have hc : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
    have hsplit := I.card_sdiff_colorClass S c
    omega
  · intro h
    rcases eq_empty_or_nonempty S with rfl | hS
    · simp
    · obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor hS
      have hc := h c
      have hsplit := I.card_sdiff_colorClass S c
      rw [← hc_dom]
      omega

/-- A list of items has no two consecutive items of the same color. -/
@[expose] def IsAlternatingList (L : List (Fin n)) : Prop :=
  L.IsChain fun i j ↦ I.color i ≠ I.color j

theorem isAlternatingList_iff {L : List (Fin n)} :
    I.IsAlternatingList L ↔ L.IsChain fun i j ↦ I.color i ≠ I.color j := Iff.rfl

private theorem count_color_le_of_isAlternatingList :
    ∀ (L : List (Fin n)) (c : Fin m), I.IsAlternatingList L →
      2 * (L.filter fun i ↦ decide (I.color i = c)).length ≤ L.length + 1
  | [], _, _ => by simp
  | [a], c, _ => by
      by_cases ha : I.color a = c <;> simp [ha]
  | a :: b :: rest, c, hchain => by
      rw [IsAlternatingList] at hchain
      have hpair := List.isChain_cons_cons.mp hchain
      have hab : I.color a ≠ I.color b := hpair.1
      have htail : I.IsAlternatingList (b :: rest) := hpair.2
      have hrest : I.IsAlternatingList rest := List.isChain_of_isChain_cons htail
      have ih := count_color_le_of_isAlternatingList rest c hrest
      by_cases ha : I.color a = c
      · have hb : I.color b ≠ c := fun h ↦ hab (ha.trans h.symm)
        simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega
      · by_cases hb : I.color b = c
        · simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          omega
        · simp only [List.filter_cons, ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega

private theorem colorCount_add_le_card {S : Finset (Fin n)} {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂) :
    I.colorCount S c₁ + I.colorCount S c₂ ≤ S.card := by
  have hsum := I.sum_colorCount S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)] at hsum
  have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ c₂⟩
  rw [← Finset.add_sum_erase _ _ hc₂_mem] at hsum
  omega

private theorem exists_alternating_list_aux :
    ∀ (k : ℕ) (S : Finset (Fin n)) (prev : Option (Fin m)),
      S.card = k →
      2 * I.maxColorCount S ≤ S.card + 1 →
      (∀ c₀, prev = some c₀ → 2 * I.colorCount S c₀ ≤ S.card) →
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = S ∧ I.IsAlternatingList L ∧
        ∀ c₀, prev = some c₀ → ∀ x ∈ L.head?, I.color x ≠ c₀ := by
  intro k
  induction k with
  | zero =>
    intro S _ hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], List.nodup_nil, by simp, List.isChain_nil, fun _ _ _ h ↦ by simp at h⟩
  | succ k ih =>
    intro S prev hcard hfeas hprev
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hchoice : ∃ c₁ : Fin m, (∀ c₀, prev = some c₀ → c₁ ≠ c₀) ∧
        0 < I.colorCount S c₁ ∧
        ∀ c' : Fin m, (∀ c₀, prev = some c₀ → c' ≠ c₀) →
          I.colorCount S c' ≤ I.colorCount S c₁ := by
      rcases prev with _ | c₀
      · obtain ⟨c₁, hc₁⟩ := I.exists_isDominantColor hS_ne
        have hpos : 0 < I.colorCount S c₁ := by
          by_contra h0
          have hall : ∀ c : Fin m, I.colorCount S c = 0 := by
            intro c
            have hle := I.colorCount_le_maxColorCount S c
            rw [← hc₁] at hle
            omega
          have hsum := I.sum_colorCount S
          simp [hall, hcard] at hsum
        refine ⟨c₁, (fun _ h ↦ nomatch h), hpos, fun c' _ ↦ ?_⟩
        rw [hc₁]
        exact I.colorCount_le_maxColorCount S c'
      · have hc₀_le : 2 * I.colorCount S c₀ ≤ k + 1 := by
          simpa [hcard] using hprev c₀ rfl
        have hrem : (S \ I.colorClass c₀).Nonempty := by
          rw [← Finset.card_pos]
          have hsplit := I.card_sdiff_colorClass S c₀
          omega
        obtain ⟨y, hy⟩ := hrem
        have hy_ne : I.color y ≠ c₀ := by
          simpa [colorClass] using (Finset.mem_sdiff.mp hy).2
        let C' := Finset.univ.filter fun c : Fin m ↦ c ≠ c₀
        have hC'_ne : C'.Nonempty :=
          ⟨I.color y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩⟩
        obtain ⟨c₁, hc₁_mem, hc₁_max⟩ :=
          Finset.exists_mem_eq_sup C' hC'_ne (fun c ↦ I.colorCount S c)
        have hc₁_ne : c₁ ≠ c₀ := (Finset.mem_filter.mp hc₁_mem).2
        have hle_y : I.colorCount S (I.color y) ≤ I.colorCount S c₁ := by
          rw [← hc₁_max]
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩)
        have hy_pos : 0 < I.colorCount S (I.color y) := by
          rw [colorCount_eq_card_filter, Finset.card_pos]
          exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, rfl⟩⟩
        refine ⟨c₁, fun _ heq ↦ Option.some.inj heq ▸ hc₁_ne, by omega, ?_⟩
        intro c' hc'
        have hc'_ne : c' ≠ c₀ := hc' c₀ rfl
        rw [← hc₁_max]
        exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_ne⟩)
    obtain ⟨c₁, hc₁_prev, hc₁_pos, hc₁_max⟩ := hchoice
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hc₁_pos
    have hxS : x ∈ S := (Finset.mem_inter.mp hx_mem).1
    have hxc : I.color x = c₁ := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hx_mem).2
    let S' := S.erase x
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    have hc₁_drop : I.colorCount S' c₁ + 1 = I.colorCount S c₁ := by
      simpa [S', hxc] using I.colorCount_erase_of_eq hxS
    have hfeas' : 2 * I.maxColorCount S' ≤ S'.card + 1 := by
      rcases eq_empty_or_nonempty S' with hS'_empty | hS'_ne
      · simp [hS'_empty]
      · obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor hS'_ne
        rw [← hc_dom]
        by_cases hcc₁ : c = c₁
        · subst hcc₁
          have hle : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
          omega
        · have hc_eq : I.colorCount S' c = I.colorCount S c := by
            simpa [S'] using I.colorCount_erase_of_ne (S := S) (i := x) (c := c)
              (by rw [hxc]; exact Ne.symm hcc₁)
          have hpair := I.colorCount_add_le_card (S := S) hcc₁
          rcases prev with _ | c₀
          · have hle : I.colorCount S c ≤ I.colorCount S c₁ :=
              hc₁_max c (fun _ h ↦ nomatch h)
            omega
          · by_cases hcc₀ : c = c₀
            · subst hcc₀
              have hc₀_le : 2 * I.colorCount S c ≤ k + 1 := by
                simpa [hcard] using hprev c rfl
              omega
            · have hle : I.colorCount S c ≤ I.colorCount S c₁ :=
                hc₁_max c (fun _ heq ↦ Option.some.inj heq ▸ hcc₀)
              omega
    have hprev' : ∀ c₀, some c₁ = some c₀ → 2 * I.colorCount S' c₀ ≤ S'.card := by
      intro c₀ heq
      have hc₀_eq : c₁ = c₀ := Option.some.inj heq
      subst hc₀_eq
      have hle : I.colorCount S c₁ ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c₁
      omega
    obtain ⟨L', hL'_nodup, hL'_fin, hL'_alt, hL'_head⟩ :=
      ih S' (some c₁) hS'_card hfeas' hprev'
    have hx_not_L' : x ∉ L' := by
      rw [← List.mem_toFinset, hL'_fin]
      simp [S']
    refine ⟨x :: L', List.nodup_cons.mpr ⟨hx_not_L', hL'_nodup⟩, ?_, ?_, ?_⟩
    · rw [List.toFinset_cons, hL'_fin, Finset.insert_erase hxS]
    · rw [IsAlternatingList, List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, hL'_alt⟩
      have hne : I.color y ≠ c₁ := hL'_head c₁ rfl y hy
      rw [hxc]
      exact Ne.symm hne
    · intro c₀ hsome y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [hxc]
      exact hc₁_prev c₀ hsome

/-- Equivalence between $2 d(S) \le |S| + 1$ and the existence of an ordering of $S$ in which no
two consecutive items share the same color (Borges et al., 2024). -/
theorem isColorFeasible_iff_exists_alternating_list (S : Finset (Fin n)) :
    I.IsColorFeasible S ↔
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = S ∧ I.IsAlternatingList L := by
  constructor
  · intro hfeas
    obtain ⟨L, hnodup, hfin, halt, _⟩ :=
      I.exists_alternating_list_aux S.card S none rfl hfeas (fun _ h ↦ by cases h)
    exact ⟨L, hnodup, hfin, halt⟩
  · rintro ⟨L, hnodup, rfl, halt⟩
    rw [isColorFeasible_iff_forall_colorCount]
    intro c
    have hchain := I.count_color_le_of_isAlternatingList L c halt
    have hcard_all : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
    have hfilt_eq : L.toFinset.filter (fun i ↦ I.color i = c) =
        (L.filter fun i ↦ decide (I.color i = c)).toFinset := by
      ext x
      simp
    have hcard_c : I.colorCount L.toFinset c =
        (L.filter fun i ↦ decide (I.color i = c)).length := by
      rw [colorCount_eq_card_filter, hfilt_eq]
      exact List.toFinset_card_of_nodup (hnodup.filter _)
    have hsplit := I.card_sdiff_colorClass L.toFinset c
    omega

/-- A subset $S \subseteq \mathcal{I}$ is *feasible* for $\mathrm{ColKP}$ if $w(S) \le b$ and
$2 d(S) \le |S| + 1$. -/
@[expose] def IsFeasible (S : Finset (Fin n)) : Prop :=
  I.totalWeight S ≤ I.capacity ∧ I.IsColorFeasible S

instance instDecidableIsFeasible (S : Finset (Fin n)) : Decidable (I.IsFeasible S) :=
  instDecidableAnd

theorem isFeasible_iff {S : Finset (Fin n)} :
    I.IsFeasible S ↔ I.totalWeight S ≤ I.capacity ∧ I.IsColorFeasible S := Iff.rfl

/-- A dominant color $c$ is *critical* for $S$ if $k_c(S) = |S \setminus \mathcal{I}_c| + 1$. -/
@[expose] def IsCriticalColor (S : Finset (Fin n)) (c : Fin m) : Prop :=
  I.IsDominantColor S c ∧ I.colorCount S c = (S \ I.colorClass c).card + 1

theorem isCriticalColor_iff {S : Finset (Fin n)} {c : Fin m} :
    I.IsCriticalColor S c ↔
      I.IsDominantColor S c ∧ I.colorCount S c = (S \ I.colorClass c).card + 1 := Iff.rfl

theorem IsCriticalColor.two_mul_colorCount_eq {S : Finset (Fin n)} {c : Fin m}
    (hc : I.IsCriticalColor S c) : 2 * I.colorCount S c = S.card + 1 := by
  have hsplit := I.card_sdiff_colorClass S c
  have heq := hc.2
  omega

/-- At most one color can be critical for a given subset $S$. -/
theorem IsCriticalColor.unique {S : Finset (Fin n)} {c₁ c₂ : Fin m}
    (h₁ : I.IsCriticalColor S c₁) (h₂ : I.IsCriticalColor S c₂) : c₁ = c₂ := by
  by_contra hne
  have h1 := h₁.two_mul_colorCount_eq
  have h2 := h₂.two_mul_colorCount_eq
  have hsum := I.sum_colorCount S
  have hpair : I.colorCount S c₁ + I.colorCount S c₂ ≤ ∑ c : Fin m, I.colorCount S c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
    have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ c₂⟩
    rw [← Finset.add_sum_erase _ _ hc₂_mem]
    omega
  omega

/-- The non-empty finite collection of feasible $\mathrm{ColKP}$ subsets. -/
@[expose] def feasibleSubsets : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter I.IsFeasible

theorem mem_feasibleSubsets_iff {S : Finset (Fin n)} :
    S ∈ I.feasibleSubsets ↔ I.IsFeasible S := by
  simp [feasibleSubsets]

theorem empty_mem_feasibleSubsets : ∅ ∈ I.feasibleSubsets := by
  rw [mem_feasibleSubsets_iff]
  refine ⟨?_, ?_⟩
  · simp [le_of_lt I.capacity_pos]
  · simp [IsColorFeasible]

theorem feasibleSubsets_nonempty : I.feasibleSubsets.Nonempty :=
  ⟨∅, I.empty_mem_feasibleSubsets⟩

/-- Optimal objective value $\mathrm{OPT} = \max \{p(S) : S \subseteq \mathcal{I},\; w(S) \le b,\;
2 d(S) \le |S| + 1\}$. -/
@[expose] def opt : ℤ :=
  (I.feasibleSubsets.image I.totalProfit).max' (I.feasibleSubsets_nonempty.image _)

theorem totalProfit_le_opt {S : Finset (Fin n)} (hS : I.IsFeasible S) :
    I.totalProfit S ≤ I.opt :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (I.mem_feasibleSubsets_iff.mpr hS))

/-- A subset $S \subseteq \mathcal{I}$ is *optimal* if it is feasible and achieves
$p(S) = \mathrm{OPT}$. -/
@[expose] def IsOptimal (S : Finset (Fin n)) : Prop :=
  I.IsFeasible S ∧ I.totalProfit S = I.opt

theorem isOptimal_iff {S : Finset (Fin n)} :
    I.IsOptimal S ↔ I.IsFeasible S ∧ I.totalProfit S = I.opt := Iff.rfl

theorem exists_isOptimal : ∃ S : Finset (Fin n), I.IsOptimal S := by
  have hmem := (I.feasibleSubsets.image I.totalProfit).max'_mem
    (I.feasibleSubsets_nonempty.image _)
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨S, I.mem_feasibleSubsets_iff.mp hS_mem, hS_eq⟩

/-- Largest item profit $p_{\max} = \max \{p_i : i \in \mathcal{I}\}$ when $n \ge 1$. -/
@[expose] def pMax [NeZero n] : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty I.profit

theorem profit_le_pMax [NeZero n] (i : Fin n) : I.profit i ≤ I.pMax :=
  Finset.le_sup' I.profit (Finset.mem_univ i)

theorem exists_profit_eq_pMax [NeZero n] : ∃ i : Fin n, I.profit i = I.pMax := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty I.profit
  exact ⟨i, hi.symm⟩

/-! ### Item Reindexing and Sorting by Color -/

/-- Reindex the items of a `ColoredKnapsack` instance along a permutation `σ : Fin n ≃ Fin n`. -/
@[expose] def permute (σ : Fin n ≃ Fin n) : ColoredKnapsack n m where
  capacity := I.capacity
  weight := I.weight ∘ σ
  profit := I.profit ∘ σ
  color := I.color ∘ σ
  capacity_pos := I.capacity_pos
  weight_pos := fun i ↦ I.weight_pos (σ i)

@[simp]
theorem permute_capacity (σ : Fin n ≃ Fin n) : (I.permute σ).capacity = I.capacity := rfl

@[simp]
theorem permute_weight (σ : Fin n ≃ Fin n) (i : Fin n) :
    (I.permute σ).weight i = I.weight (σ i) := rfl

@[simp]
theorem permute_profit (σ : Fin n ≃ Fin n) (i : Fin n) :
    (I.permute σ).profit i = I.profit (σ i) := rfl

@[simp]
theorem permute_color (σ : Fin n ≃ Fin n) (i : Fin n) :
    (I.permute σ).color i = I.color (σ i) := rfl

theorem permute_totalWeight (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    (I.permute σ).totalWeight S = I.totalWeight (S.image σ) := by
  simp only [totalWeight, permute_weight]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]

theorem permute_totalProfit (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    (I.permute σ).totalProfit S = I.totalProfit (S.image σ) := by
  simp only [totalProfit, permute_profit]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]

theorem permute_colorCount (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) (c : Fin m) :
    (I.permute σ).colorCount S c = I.colorCount (S.image σ) c := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter]
  have himg : (S.filter fun i ↦ (I.permute σ).color i = c).image σ =
      (S.image σ).filter fun j ↦ I.color j = c := by
    ext j
    simp_rw [Finset.mem_image, Finset.mem_filter, Finset.mem_image, permute_color]
    constructor
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hc⟩
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩
      exact ⟨a, ⟨ha, hc⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ σ.injective]

theorem permute_maxColorCount (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    (I.permute σ).maxColorCount S = I.maxColorCount (S.image σ) := by
  simp only [maxColorCount_def, permute_colorCount]

theorem permute_isColorFeasible_iff (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    (I.permute σ).IsColorFeasible S ↔ I.IsColorFeasible (S.image σ) := by
  simp only [isColorFeasible_iff, permute_maxColorCount,
    Finset.card_image_of_injective S σ.injective]

theorem permute_isFeasible_iff (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    (I.permute σ).IsFeasible S ↔ I.IsFeasible (S.image σ) := by
  simp only [isFeasible_iff, permute_totalWeight, permute_capacity,
    permute_isColorFeasible_iff]

theorem permute_opt (σ : Fin n ≃ Fin n) : (I.permute σ).opt = I.opt := by
  apply le_antisymm
  · obtain ⟨S, hS_feas, hS_opt⟩ := (I.permute σ).exists_isOptimal
    rw [← hS_opt, I.permute_totalProfit σ S]
    exact I.totalProfit_le_opt ((I.permute_isFeasible_iff σ S).mp hS_feas)
  · obtain ⟨T, hT_feas, hT_opt⟩ := I.exists_isOptimal
    have himg : (T.image σ.symm).image σ = T := by
      ext j
      simp
    have hfeas' : (I.permute σ).IsFeasible (T.image σ.symm) := by
      rwa [I.permute_isFeasible_iff, himg]
    have hle := (I.permute σ).totalProfit_le_opt hfeas'
    rwa [I.permute_totalProfit, himg, hT_opt] at hle

theorem permute_pMax [NeZero n] (σ : Fin n ≃ Fin n) : (I.permute σ).pMax = I.pMax := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (I.permute σ).exists_profit_eq_pMax
    rw [← hi, permute_profit]
    exact I.profit_le_pMax (σ i)
  · obtain ⟨j, hj⟩ := I.exists_profit_eq_pMax
    rw [← hj]
    have hle := (I.permute σ).profit_le_pMax (σ.symm j)
    simpa [permute_profit] using hle

/-- Permutation sorting the items $\mathcal{I}$ in nondecreasing order of color $\kappa_i$
(stably preserving relative order within each color class). -/
@[expose] noncomputable def sortByColorEquiv : Fin n ≃ Fin n :=
  let L : List (Fin n) :=
    (List.finRange n).mergeSort (fun i j ↦ decide (I.color i ≤ I.color j))
  have hperm : L.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : L.Nodup := (List.nodup_finRange n).perm hperm.symm
  let f : Fin n → Fin n := fun k ↦ L[k.val]'(by rw [hlen]; exact k.isLt)
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  have hsurj : Function.Surjective f := fun x ↦ by
    have hx : x ∈ L := hperm.mem_iff.mpr (List.mem_finRange x)
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, by rw [← hlen]; exact hk⟩, hkx⟩
  Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem sortByColorEquiv_def :
    I.sortByColorEquiv =
      (let L : List (Fin n) :=
        (List.finRange n).mergeSort (fun i j ↦ decide (I.color i ≤ I.color j))
      have hperm : L.Perm (List.finRange n) := List.mergeSort_perm _ _
      have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
      have hnodup : L.Nodup := (List.nodup_finRange n).perm hperm.symm
      let f : Fin n → Fin n := fun k ↦ L[k.val]'(by rw [hlen]; exact k.isLt)
      have hinj : Function.Injective f := fun a b hab ↦
        Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
      have hsurj : Function.Surjective f := fun x ↦ by
        have hx : x ∈ L := hperm.mem_iff.mpr (List.mem_finRange x)
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
        exact ⟨⟨k, by rw [← hlen]; exact hk⟩, hkx⟩
      Equiv.ofBijective f ⟨hinj, hsurj⟩) := rfl

theorem sortByColorEquiv_monotone : Monotone (I.color ∘ I.sortByColorEquiv) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · let L : List (Fin n) :=
      (List.finRange n).mergeSort (fun i j ↦ decide (I.color i ≤ I.color j))
    have hperm : L.Perm (List.finRange n) := List.mergeSort_perm _ _
    have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
    have hpw : L.Pairwise (fun i j ↦ decide (I.color i ≤ I.color j) = true) := by
      refine List.pairwise_mergeSort (le := fun i j ↦ decide (I.color i ≤ I.color j)) ?_ ?_ _
      · intro x y z hxy hyz
        simp only [decide_eq_true_eq] at hxy hyz ⊢
        exact le_trans hxy hyz
      · intro x y
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (I.color x) (I.color y)
    have ha : a.val < L.length := by rw [hlen]; exact a.isLt
    have hb : b.val < L.length := by rw [hlen]; exact b.isLt
    have hrel := List.pairwise_iff_getElem.mp hpw a.val b.val ha hb hlt
    simp only [decide_eq_true_eq] at hrel
    exact hrel

end ColoredKnapsack

/-! ### Running Example -/

/-- The 5-item, 2-color running example with capacity $b = 9$, weights $(3, 1, 5, 1, 7)$,
profits $(4, 4, 11, 1, 12)$, and colors $(0, 0, 0, 1, 1)$ (0-indexed). -/
@[expose] def runningExample : ColoredKnapsack 5 2 where
  capacity := 9
  weight := ![3, 1, 5, 1, 7]
  profit := ![4, 4, 11, 1, 12]
  color := ![0, 0, 0, 1, 1]
  capacity_pos := by decide
  weight_pos := by decide

/-- In the running example, the classical knapsack optimum $\{0, 1, 2\}$ (items $1, 2, 3$) has
profit $19$ and weight $9$, but is not color-feasible ($2 d = 6 > 4$). -/
theorem runningExample_kp_not_colorFeasible :
    let S : Finset (Fin 5) := {0, 1, 2}
    runningExample.totalWeight S = 9 ∧
    runningExample.totalProfit S = 19 ∧
    ¬ runningExample.IsColorFeasible S := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h1 : runningExample.maxColorCount {0, 1, 2} = 3 := by decide
  have h2 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  rw [ColoredKnapsack.isColorFeasible_iff, h1, h2] at h
  omega

/-- In the running example, $S^\star = \{1, 3, 4\}$ (items $2, 4, 5$) is feasible with profit $17$,
has unique dominant and critical color $1$ (color $2$ in 1-based indexing), and attains
$\mathrm{OPT} = 17$. -/
theorem runningExample_isOptimal_star :
    let S : Finset (Fin 5) := {1, 3, 4}
    runningExample.IsFeasible S ∧
    runningExample.totalProfit S = 17 ∧
    runningExample.IsCriticalColor S 1 ∧
    runningExample.opt = 17 := by
  have hfeas : runningExample.IsFeasible {1, 3, 4} := by decide
  have hprof : runningExample.totalProfit {1, 3, 4} = 17 := by decide
  have hcrit : runningExample.IsCriticalColor {1, 3, 4} 1 := by
    rw [ColoredKnapsack.isCriticalColor_iff, ColoredKnapsack.isDominantColor_iff]
    decide
  have hopt : runningExample.opt = 17 := by decide
  exact ⟨hfeas, hprof, hcrit, hopt⟩

end Papers.arxiv_2609_17713
