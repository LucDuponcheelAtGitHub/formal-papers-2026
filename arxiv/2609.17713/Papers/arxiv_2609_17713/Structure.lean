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

public import Papers.arxiv_2609_17713.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of Colored Knapsack Solutions

This module formalizes Section 2 of Ciccarelli and Furini (`arXiv:2609.17713v1`), establishing
singleton feasibility bounds, item-removal color-feasibility preservation lemmas, elimination of
items with profit at most $-p_{\max}$, and criticality/cardinality bounds for negative-profit items
in optimal solutions.

## Main declarations

- `ColoredKnapsack.isFeasible_empty`, `ColoredKnapsack.isFeasible_singleton`,
  `ColoredKnapsack.pMax_le_opt`, `ColoredKnapsack.zero_le_opt`,
  `ColoredKnapsack.isOptimal_empty_of_pMax_nonpos` (Observation 2.1).
- `ColoredKnapsack.isColorFeasible_erase_of_isDominantColor`,
  `ColoredKnapsack.isColorFeasible_erase_two_of_isDominantColor` (Lemma 2.2).
- `ColoredKnapsack.exists_isOptimal_no_very_negative`,
  `ColoredKnapsack.HasBoundedProfitRange` (Lemma 2.3 and profit range reduction).
- `ColoredKnapsack.IsOptimal.two_mul_maxColorCount_eq_of_neg_profit`,
  `ColoredKnapsack.IsOptimal.existsUnique_isDominantColor_of_neg_profit`,
  `ColoredKnapsack.IsOptimal.neg_profit_card_le` (Lemma 2.4).

## Source correspondence

- Observation 2.1, Eqs. (2.1)–(2.2) (`manuscript.tex`, lines 335–350):
  `ColoredKnapsack.isFeasible_empty`, `ColoredKnapsack.isFeasible_singleton`,
  `ColoredKnapsack.pMax_le_opt`, `ColoredKnapsack.zero_le_opt`,
  `ColoredKnapsack.isOptimal_empty_of_pMax_nonpos`.
- Lemma 2.2 (`manuscript.tex`, lines 356–375):
  `ColoredKnapsack.isColorFeasible_erase_of_isDominantColor` and
  `ColoredKnapsack.isColorFeasible_erase_two_of_isDominantColor`.
- Lemma 2.3, Eq. (2.3) (`manuscript.tex`, lines 379–395):
  `ColoredKnapsack.exists_isOptimal_no_very_negative` and
  `ColoredKnapsack.HasBoundedProfitRange`.
- Lemma 2.4 (`manuscript.tex`, lines 401–411):
  `ColoredKnapsack.IsOptimal.two_mul_maxColorCount_eq_of_neg_profit`,
  `ColoredKnapsack.IsOptimal.existsUnique_isDominantColor_of_neg_profit`, and
  `ColoredKnapsack.IsOptimal.neg_profit_card_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Observation 2.1 -/

/-- The empty subset $\emptyset$ is always feasible for $\mathrm{ColKP}$. -/
theorem isFeasible_empty : I.IsFeasible ∅ :=
  I.mem_feasibleSubsets_iff.mp I.empty_mem_feasibleSubsets

/-- Consequently $\mathrm{OPT} \ge 0$. -/
theorem zero_le_opt : 0 ≤ I.opt := by
  simpa using I.totalProfit_le_opt I.isFeasible_empty

/-- Every singleton $\{i\}$ with $w_i \le b$ is feasible for $\mathrm{ColKP}$. -/
theorem isFeasible_singleton {i : Fin n} (hw : I.weight i ≤ I.capacity) :
    I.IsFeasible {i} := by
  refine ⟨by simpa using hw, ?_⟩
  rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]
  intro c
  have hle := I.colorCount_le_card {i} c
  have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  omega

/-- When $w_i \le b$ for all $i \in \mathcal{I}$, we have $\mathrm{OPT} \ge p_{\max}$. -/
theorem pMax_le_opt [NeZero n] (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) :
    I.pMax ≤ I.opt := by
  obtain ⟨i, hi⟩ := I.exists_profit_eq_pMax
  rw [← hi, ← I.totalProfit_singleton i]
  exact I.totalProfit_le_opt (I.isFeasible_singleton (hw i))

/-- If $p_{\max} \le 0$, then every subset has nonpositive profit and $\emptyset$ is optimal. -/
theorem isOptimal_empty_of_pMax_nonpos [NeZero n] (hp : I.pMax ≤ 0) :
    I.IsOptimal ∅ := by
  refine ⟨I.isFeasible_empty, ?_⟩
  apply le_antisymm
  · simpa using I.zero_le_opt
  · obtain ⟨S, _, hS_opt⟩ := I.exists_isOptimal
    rw [← hS_opt, totalProfit_empty, totalProfit_def]
    exact Finset.sum_nonpos fun i _ ↦ le_trans (I.profit_le_pMax i) hp

/-! ### Lemma 2.2 -/

/-- Part (a) of Lemma 2.2: removing an item $i \in S$ belonging to a dominant color of $S$
preserves color feasibility. -/
theorem isColorFeasible_erase_of_isDominantColor {S : Finset (Fin n)} {i : Fin n}
    (hS : I.IsColorFeasible S) (hi : i ∈ S) (hdom : I.IsDominantColor S (I.color i)) :
    I.IsColorFeasible (S.erase i) := by
  rw [isDominantColor_iff] at hdom
  rw [isColorFeasible_iff] at hS ⊢
  rw [two_mul_maxColorCount_le_iff]
  have hcard : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
  have hdrop : I.colorCount (S.erase i) (I.color i) + 1 = I.maxColorCount S := by
    rw [← hdom]
    exact I.colorCount_erase_of_eq hi
  by_cases htie : ∃ c' : Fin m, c' ≠ I.color i ∧ I.colorCount S c' = I.maxColorCount S
  · obtain ⟨c', hc'ne, hc'eq⟩ := htie
    have hsum := I.sum_colorCount S
    have htwo : 2 * I.maxColorCount S ≤ S.card := by
      have hpair : I.colorCount S (I.color i) + I.colorCount S c' ≤
          ∑ c : Fin m, I.colorCount S c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (I.color i))]
        have hc'_mem : c' ∈ Finset.univ.erase (I.color i) :=
          Finset.mem_erase.mpr ⟨hc'ne, Finset.mem_univ c'⟩
        rw [← Finset.add_sum_erase _ _ hc'_mem]
        omega
      omega
    intro c
    by_cases hceq : c = I.color i
    · subst hceq
      omega
    · have hce : I.colorCount (S.erase i) c = I.colorCount S c :=
        I.colorCount_erase_of_ne (Ne.symm hceq)
      have hle : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
      omega
  · push Not at htie
    intro c
    by_cases hceq : c = I.color i
    · subst hceq
      omega
    · have hce : I.colorCount (S.erase i) c = I.colorCount S c :=
        I.colorCount_erase_of_ne (Ne.symm hceq)
      have hle : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
      have hne : I.colorCount S c ≠ I.maxColorCount S := htie c hceq
      omega

/-- Part (b) of Lemma 2.2: removing an item $i \in S$ of a dominant color and an item $j \in S$
of a non-dominant color preserves color feasibility. -/
theorem isColorFeasible_erase_two_of_isDominantColor {S : Finset (Fin n)} {i j : Fin n}
    (hS : I.IsColorFeasible S) (hi : i ∈ S) (hj : j ∈ S)
    (hdom_i : I.IsDominantColor S (I.color i))
    (hndom_j : ¬ I.IsDominantColor S (I.color j)) :
    I.IsColorFeasible ((S.erase i).erase j) := by
  rw [isDominantColor_iff] at hdom_i hndom_j
  have hij : i ≠ j := fun h ↦ hndom_j (h ▸ hdom_i)
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hcard1 : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
  have hcard2 : ((S.erase i).erase j).card + 1 = (S.erase i).card := Finset.card_erase_add_one hj'
  have hcol_ne : I.color i ≠ I.color j := fun h ↦ hndom_j (h ▸ hdom_i)
  have hdrop_i : I.colorCount (S.erase i) (I.color i) + 1 = I.maxColorCount S := by
    rw [← hdom_i]
    exact I.colorCount_erase_of_eq hi
  have hkeep_i : I.colorCount ((S.erase i).erase j) (I.color i) =
      I.colorCount (S.erase i) (I.color i) :=
    I.colorCount_erase_of_ne (Ne.symm hcol_ne)
  rw [isColorFeasible_iff] at hS ⊢
  rw [two_mul_maxColorCount_le_iff]
  by_cases htie : ∃ c'' : Fin m, c'' ≠ I.color i ∧ I.colorCount S c'' = I.maxColorCount S
  · obtain ⟨c'', hc''ne, hc''eq⟩ := htie
    have hc''_ne_j : c'' ≠ I.color j := fun h ↦ hndom_j (h ▸ hc''eq)
    have hj_pos : 0 < I.colorCount S (I.color j) := by
      rw [colorCount_eq_card_filter, Finset.card_pos]
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    have hsum := I.sum_colorCount S
    have hthree : 2 * I.maxColorCount S + 1 ≤ S.card := by
      have htriple : I.colorCount S (I.color i) + I.colorCount S c'' +
          I.colorCount S (I.color j) ≤ ∑ c : Fin m, I.colorCount S c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (I.color i))]
        have hc''_mem : c'' ∈ Finset.univ.erase (I.color i) :=
          Finset.mem_erase.mpr ⟨hc''ne, Finset.mem_univ c''⟩
        rw [← Finset.add_sum_erase _ _ hc''_mem]
        have hj_mem : I.color j ∈ (Finset.univ.erase (I.color i)).erase c'' :=
          Finset.mem_erase.mpr ⟨hc''_ne_j.symm,
            Finset.mem_erase.mpr ⟨hcol_ne.symm, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        omega
      omega
    intro c
    have hle1 : I.colorCount ((S.erase i).erase j) c ≤ I.colorCount (S.erase i) c :=
      Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
    have hle2 : I.colorCount (S.erase i) c ≤ I.colorCount S c :=
      Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
    have hle3 : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
    omega
  · push Not at htie
    intro c
    by_cases hceq : c = I.color i
    · subst hceq
      omega
    · have hle1 : I.colorCount ((S.erase i).erase j) c ≤ I.colorCount (S.erase i) c :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
      have hce : I.colorCount (S.erase i) c = I.colorCount S c :=
        I.colorCount_erase_of_ne (Ne.symm hceq)
      have hle2 : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
      have hne : I.colorCount S c ≠ I.maxColorCount S := htie c hceq
      omega

/-! ### Lemma 2.3 and Profit Range -/

/-- Standing profit range assumption: after removing items with
$p_i \le -p_{\max}$, every item satisfies $-p_{\max} < p_i \le p_{\max}$ with $p_{\max} > 0$. -/
@[expose] def HasBoundedProfitRange [NeZero n] : Prop :=
  0 < I.pMax ∧ ∀ i : Fin n, -I.pMax < I.profit i ∧ I.profit i ≤ I.pMax

theorem hasBoundedProfitRange_iff [NeZero n] :
    I.HasBoundedProfitRange ↔
      0 < I.pMax ∧ ∀ i : Fin n, -I.pMax < I.profit i ∧ I.profit i ≤ I.pMax := Iff.rfl

/-- Lemma 2.3: when $p_{\max} > 0$, there exists an optimal
$\mathrm{ColKP}$ solution containing no item $i$ with $p_i \le -p_{\max}$. -/
theorem exists_isOptimal_no_very_negative [NeZero n] (hp : 0 < I.pMax) :
    ∃ S : Finset (Fin n), I.IsOptimal S ∧ ∀ i ∈ S, -I.pMax < I.profit i := by
  let optSets : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun S ↦
      I.IsFeasible S ∧ I.totalProfit S = I.opt
  have hopt_ne : optSets.Nonempty := by
    obtain ⟨S, hS_feas, hS_opt⟩ := I.exists_isOptimal
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),
      hS_feas, hS_opt⟩⟩
  let badCount (S : Finset (Fin n)) : ℕ := (S.filter fun i ↦ I.profit i ≤ -I.pMax).card
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image optSets badCount hopt_ne
  have hS_opt : I.IsOptimal S := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_opt, ?_⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨i, hiS, hpi⟩ := hbad
  have hS_ne : S.Nonempty := ⟨i, hiS⟩
  by_cases hdom_i : I.IsDominantColor S (I.color i)
  · let S' := S.erase i
    have hS'_cfeas : I.IsColorFeasible S' :=
      I.isColorFeasible_erase_of_isDominantColor hS_opt.1.2 hiS hdom_i
    have hS'_w : I.totalWeight S' ≤ I.capacity :=
      le_trans (I.totalWeight_mono (Finset.erase_subset i S)) hS_opt.1.1
    have hS'_feas : I.IsFeasible S' := ⟨hS'_w, hS'_cfeas⟩
    have hS'_prof : I.totalProfit S' = I.totalProfit S - I.profit i := I.totalProfit_erase hiS
    have hlt : I.opt < I.totalProfit S' := by
      rw [← hS_opt.2]
      linarith [hp]
    exact not_lt_of_ge (I.totalProfit_le_opt hS'_feas) hlt
  · obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor hS_ne
    have hc_pos : 0 < I.colorCount S c := by
      rw [hc_dom]
      have hi_pos : 0 < I.colorCount S (I.color i) := by
        rw [colorCount_eq_card_filter, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl⟩⟩
      exact lt_of_lt_of_le hi_pos (I.colorCount_le_maxColorCount S (I.color i))
    obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp hc_pos
    have hjS : j ∈ S := (Finset.mem_inter.mp hj_mem).1
    have hjc : I.color j = c := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hj_mem).2
    have hdom_j : I.IsDominantColor S (I.color j) := hjc ▸ hc_dom
    have hij : i ≠ j := fun h ↦ hdom_i (h ▸ hdom_j)
    let S' := (S.erase i).erase j
    have hS'_cfeas : I.IsColorFeasible S' := by
      have heq : S' = (S.erase j).erase i := by
        ext x
        simp [S', and_left_comm]
      rw [heq]
      exact I.isColorFeasible_erase_two_of_isDominantColor hS_opt.1.2 hjS hiS hdom_j hdom_i
    have hS'_sub : S' ⊆ S :=
      Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hS'_w : I.totalWeight S' ≤ I.capacity :=
      le_trans (I.totalWeight_mono hS'_sub) hS_opt.1.1
    have hS'_feas : I.IsFeasible S' := ⟨hS'_w, hS'_cfeas⟩
    have hjS_erase : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
    have hS'_prof : I.totalProfit S' = I.totalProfit S - I.profit i - I.profit j := by
      rw [I.totalProfit_erase hjS_erase, I.totalProfit_erase hiS]
    have hpj_le : I.profit j ≤ I.pMax := I.profit_le_pMax j
    have hS'_ge : I.opt ≤ I.totalProfit S' := by
      rw [← hS_opt.2]
      linarith
    have hS'_opt : I.IsOptimal S' :=
      ⟨hS'_feas, le_antisymm (I.totalProfit_le_opt hS'_feas) hS'_ge⟩
    have hS'_mem : S' ∈ optSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S'),
        hS'_opt.1, hS'_opt.2⟩
    have hbad_lt : badCount S' < badCount S := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset_filter _ hS'_sub, ?_⟩
      intro heq
      have hi_in : i ∈ S'.filter fun k ↦ I.profit k ≤ -I.pMax := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨hiS, hpi⟩
      have hi_S' : i ∈ S' := (Finset.mem_filter.mp hi_in).1
      exact Finset.notMem_erase i S (Finset.mem_of_mem_erase hi_S')
    exact not_lt_of_ge (hS_min S' hS'_mem) hbad_lt

/-! ### Lemma 2.4 -/

/-- Lemma 2.4, part 1: if an optimal $\mathrm{ColKP}$ solution $S$ contains
an item $i$ with $p_i < 0$, then $|S| = 2 d(S) - 1$ (so $2 d(S) = |S| + 1$). -/
theorem IsOptimal.two_mul_maxColorCount_eq_of_neg_profit {S : Finset (Fin n)} {i : Fin n}
    (hopt : I.IsOptimal S) (hi : i ∈ S) (hneg : I.profit i < 0) :
    2 * I.maxColorCount S = S.card + 1 := by
  have hfeas := hopt.1.2
  rw [isColorFeasible_iff] at hfeas
  by_contra hne
  have hstrict : 2 * I.maxColorCount S ≤ S.card := by omega
  let S' := S.erase i
  have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hi
  have hS'_cfeas : I.IsColorFeasible S' := by
    by_cases hdom : I.IsDominantColor S (I.color i)
    · exact I.isColorFeasible_erase_of_isDominantColor hopt.1.2 hi hdom
    · rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]
      intro c
      have hle1 : I.colorCount S' c ≤ I.colorCount S c :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
      have hle2 : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
      omega
  have hS'_w : I.totalWeight S' ≤ I.capacity :=
    le_trans (I.totalWeight_mono (Finset.erase_subset i S)) hopt.1.1
  have hS'_prof : I.totalProfit S' = I.totalProfit S - I.profit i := I.totalProfit_erase hi
  have hlt : I.opt < I.totalProfit S' := by
    rw [← hopt.2]
    linarith
  exact not_lt_of_ge (I.totalProfit_le_opt ⟨hS'_w, hS'_cfeas⟩) hlt

/-- Lemma 2.4, part 2: if an optimal $\mathrm{ColKP}$ solution $S$ contains
an item with negative profit, then $S$ has a unique dominant color $c$, which is also critical,
and $|S| = 2 d(S) - 1$. -/
theorem IsOptimal.existsUnique_isDominantColor_of_neg_profit {S : Finset (Fin n)} {i : Fin n}
    (hopt : I.IsOptimal S) (hi : i ∈ S) (hneg : I.profit i < 0) :
    ∃! c : Fin m, I.IsDominantColor S c ∧ I.IsCriticalColor S c ∧
      S.card = 2 * I.maxColorCount S - 1 := by
  have htight := IsOptimal.two_mul_maxColorCount_eq_of_neg_profit I hopt hi hneg
  obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor ⟨i, hi⟩
  rw [isDominantColor_iff] at hc_dom
  have hsplit := I.card_sdiff_colorClass S c
  have hcrit : I.IsCriticalColor S c := ⟨hc_dom, by omega⟩
  refine ⟨c, ⟨hc_dom, hcrit, by omega⟩, ?_⟩
  rintro c' ⟨hc'_dom, _, _⟩
  rw [isDominantColor_iff] at hc'_dom
  have hcrit' : I.IsCriticalColor S c' := by
    have hsplit' := I.card_sdiff_colorClass S c'
    exact ⟨hc'_dom, by omega⟩
  exact IsCriticalColor.unique I hcrit' hcrit

/-- Lemma 2.4, part 3: if an optimal $\mathrm{ColKP}$ solution $S$ contains
an item with negative profit, then $S$ contains at most $d(S) - 1$ items of negative profit,
and hence $2 |\{j \in S : p_j < 0\}| + 1 \le n$. -/
theorem IsOptimal.neg_profit_card_le {S : Finset (Fin n)} {i : Fin n}
    (hopt : I.IsOptimal S) (hi : i ∈ S) (hneg : I.profit i < 0) :
    (S.filter fun j ↦ I.profit j < 0).card ≤ I.maxColorCount S - 1 ∧
      2 * (S.filter fun j ↦ I.profit j < 0).card + 1 ≤ n := by
  have htight := IsOptimal.two_mul_maxColorCount_eq_of_neg_profit I hopt hi hneg
  obtain ⟨c, ⟨hc_dom, _, _⟩, _⟩ :=
    IsOptimal.existsUnique_isDominantColor_of_neg_profit I hopt hi hneg
  rw [isDominantColor_iff] at hc_dom
  have hno_neg_dom : ∀ j ∈ S ∩ I.colorClass c, 0 ≤ I.profit j := by
    intro j hj
    by_contra hj_neg
    push Not at hj_neg
    have hjS : j ∈ S := (Finset.mem_inter.mp hj).1
    have hjc : I.color j = c := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hj).2
    let S' := S.erase j
    have hS'_cfeas : I.IsColorFeasible S' :=
      I.isColorFeasible_erase_of_isDominantColor hopt.1.2 hjS (hjc ▸ hc_dom)
    have hS'_w : I.totalWeight S' ≤ I.capacity :=
      le_trans (I.totalWeight_mono (Finset.erase_subset j S)) hopt.1.1
    have hS'_prof : I.totalProfit S' = I.totalProfit S - I.profit j := I.totalProfit_erase hjS
    have hlt : I.opt < I.totalProfit S' := by
      rw [← hopt.2]
      linarith
    exact not_lt_of_ge (I.totalProfit_le_opt ⟨hS'_w, hS'_cfeas⟩) hlt
  have hsub : (S.filter fun j ↦ I.profit j < 0) ⊆ S \ I.colorClass c := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
    refine ⟨hj.1, fun hjc ↦ ?_⟩
    exact not_lt_of_ge (hno_neg_dom j (Finset.mem_inter.mpr ⟨hj.1, hjc⟩)) hj.2
  have hcard_le : (S.filter fun j ↦ I.profit j < 0).card ≤ (S \ I.colorClass c).card :=
    Finset.card_le_card hsub
  have hsplit := I.card_sdiff_colorClass S c
  have hScard_le : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have hpos_d : 1 ≤ I.maxColorCount S := by
    have hi_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have h1 : (S.filter fun j ↦ I.profit j < 0).card ≤ I.maxColorCount S - 1 := by omega
  have h2 : 2 * (S.filter fun j ↦ I.profit j < 0).card + 1 ≤ n := by omega
  exact ⟨h1, h2⟩

end ColoredKnapsack

end Papers.arxiv_2609_17713
