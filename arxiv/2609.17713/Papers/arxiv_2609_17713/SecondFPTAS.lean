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

public import Papers.arxiv_2609_17713.LPApprox
public import Papers.arxiv_2609_17713.SecondDP
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color-by-Color FPTAS for the Colored Knapsack Problem

This module formalizes Section 6 (Part B) of Ciccarelli and Furini (`arXiv:2609.17713v1`),
defining the profit-scaled color-by-color approximation scheme (Algorithm 6.2,
`manuscript.tex:1047-1052`) and proving its feasibility and $(1 - \varepsilon)\mathrm{OPT}$
approximation guarantee (Proposition 6.2, `manuscript.tex:1025-1121`) under standard Lean axioms.

## Main declarations

- `ColoredKnapsack.scaleFactor`, `ColoredKnapsack.secondFPTASScaledProfit`, `ColoredKnapsack.zMin`,
  `ColoredKnapsack.zMax`: profit scaling parameter $\lambda = \varepsilon \cdot \mathrm{LB} / n$,
  scaled profits $\hat p_i = \lfloor p_i / \lambda \rfloor$, and scaled profit window
  $[z_{\min}, z_{\max}]$.
- `ColoredKnapsack.restrictedInnerDPList`, `ColoredKnapsack.restrictedInnerDPBacktrack`,
  `ColoredKnapsack.restrictedInnerDPBacktrack_spec`, `ColoredKnapsack.restrictedInnerDPTable`,
  `ColoredKnapsack.restrictedAttainablePairs`, `ColoredKnapsack.restrictedOuterDPTable`,
  `ColoredKnapsack.restrictedOuterDPBacktrack`, `ColoredKnapsack.restrictedOuterDPBacktrack_spec`,
  `ColoredKnapsack.restrictedTerminalStates`, `ColoredKnapsack.secondFPTAS`: profit-window and
  capacity-pruned inner/outer DP tables, explicit backtracking, and Algorithm 6.2.
- `ColoredKnapsack.secondFPTAS_isFeasible`, `ColoredKnapsack.secondFPTAS_approx_guarantee`:
  feasibility and $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee (Proposition 6.2,
  `manuscript.tex:1025-1121`).

## Source correspondence

- Section 6, Algorithm 6.2 (`manuscript.tex:1047-1052`), and Proposition 6.2
  (`manuscript.tex:1025-1121`):
  `ColoredKnapsack.scaleFactor`, `ColoredKnapsack.secondFPTASScaledProfit`, `ColoredKnapsack.zMin`,
  `ColoredKnapsack.zMax`, `ColoredKnapsack.restrictedInnerDPList`,
  `ColoredKnapsack.restrictedInnerDPBacktrack`, `ColoredKnapsack.restrictedInnerDPBacktrack_spec`,
  `ColoredKnapsack.restrictedInnerDPTable`, `ColoredKnapsack.restrictedAttainablePairs`,
  `ColoredKnapsack.restrictedOuterDPTable`, `ColoredKnapsack.restrictedOuterDPBacktrack`,
  `ColoredKnapsack.restrictedOuterDPBacktrack_spec`, `ColoredKnapsack.restrictedTerminalStates`,
  `ColoredKnapsack.secondFPTAS`, `ColoredKnapsack.secondFPTAS_isFeasible`,
  `ColoredKnapsack.secondFPTAS_approx_guarantee`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

private theorem withTop_inf_lt_top_iff {α : Type*} {S : Finset α} {f : α → WithTop ℤ} :
    S.inf f < ⊤ ↔ ∃ x ∈ S, f x < ⊤ := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at h
    · obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_inf S hne f
      exact ⟨x, hx, hfx ▸ h⟩
  · rintro ⟨x, hx, hfx⟩
    exact lt_of_le_of_lt (Finset.inf_le hx) hfx

private theorem withTop_exists_eq_inf {α : Type*} {S : Finset α} {f : α → WithTop ℤ}
    (h : S.inf f < ⊤) : ∃ x ∈ S, S.inf f = f x := by
  obtain ⟨x, hx, _⟩ := withTop_inf_lt_top_iff.mp h
  exact Finset.exists_mem_eq_inf S ⟨x, hx⟩ f

/-! ### Profit Scaling and Restricted DP Tables -/

/-- Scaling factor $\lambda = \varepsilon \cdot \mathrm{LB} / n$ in Algorithm 6.2. -/
@[expose] noncomputable def scaleFactor (_I : ColoredKnapsack n m) (LB : ℤ) (ε : ℝ) : ℝ :=
  ε * (LB : ℝ) / (n : ℝ)

theorem scaleFactor_def (_I : ColoredKnapsack n m) (LB : ℤ) (ε : ℝ) :
    _I.scaleFactor LB ε = ε * (LB : ℝ) / (n : ℝ) := by
  unfold scaleFactor; rfl

theorem scaleFactor_pos [NeZero n] {LB : ℤ} {ε : ℝ} (hLB : 0 < LB) (hε : 0 < ε) :
    0 < I.scaleFactor LB ε := by
  rw [scaleFactor_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
  positivity

/-- Scaled item profit $\hat p_i = \lfloor p_i / \lambda \rfloor$. -/
@[expose] noncomputable def secondFPTASScaledProfit (LB : ℤ) (ε : ℝ) (i : Fin n) : ℤ :=
  ⌊(I.profit i : ℝ) / I.scaleFactor LB ε⌋

theorem secondFPTASScaledProfit_def (LB : ℤ) (ε : ℝ) (i : Fin n) :
    I.secondFPTASScaledProfit LB ε i = ⌊(I.profit i : ℝ) / I.scaleFactor LB ε⌋ := by
  unfold secondFPTASScaledProfit; rfl

/-- Lower endpoint $z_{\min}$ of the scaled profit window $\mathcal{Z}$ in Algorithm 6.2. -/
@[expose] noncomputable def zMin [NeZero n] (LB : ℤ) (ε : ℝ) : ℤ :=
  if ∀ i : Fin n, 0 ≤ I.profit i then
    0
  else
    ⌊-(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε⌋

theorem zMin_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.zMin LB ε =
      if ∀ i : Fin n, 0 ≤ I.profit i then 0
      else ⌊-(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε⌋ := by
  unfold zMin; rfl

/-- Upper endpoint $z_{\max}$ of the scaled profit window $\mathcal{Z}$ in Algorithm 6.2. -/
@[expose] noncomputable def zMax [NeZero n] (LB : ℤ) (ε : ℝ) : ℤ :=
  if ∀ i : Fin n, 0 ≤ I.profit i then
    ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
  else
    ⌈(((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) / I.scaleFactor LB ε⌉

theorem zMax_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.zMax LB ε =
      if ∀ i : Fin n, 0 ≤ I.profit i then
        ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
      else
        ⌈(((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) / I.scaleFactor LB ε⌉ := by
  unfold zMax; rfl

/-- Restricted item-by-item inner DP retaining only states with profit in $[z_{\min}, z_{\max}]$
and weight at most $b$. -/
@[expose] def restrictedInnerDPList (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    List (Fin n) → ℕ → ℤ → WithTop ℤ
  | [], k, ζ =>
      if k = 0 ∧ ζ = 0 ∧ zMin ≤ 0 ∧ 0 ≤ zMax then (0 : ℤ) else ⊤
  | i :: rest, k, ζ =>
      if zMin ≤ ζ ∧ ζ ≤ zMax then
        let wNo := I.restrictedInnerDPList zMin zMax rest k ζ
        let wYes :=
          if 1 ≤ k then
            I.restrictedInnerDPList zMin zMax rest (k - 1) (ζ - I.profit i) +
              (I.weight i : WithTop ℤ)
          else ⊤
        let w := min wNo wYes
        if w ≤ (I.capacity : WithTop ℤ) then w else ⊤
      else ⊤

theorem innerDPList_le_restrictedInnerDPList (I : ColoredKnapsack n m) (zMin zMax : ℤ)
    (L : List (Fin n)) (k : ℕ) (ζ : ℤ) :
    I.innerDPList L k ζ ≤ I.restrictedInnerDPList zMin zMax L k ζ := by
  induction L generalizing k ζ with
  | nil =>
      simp only [innerDPList_nil, restrictedInnerDPList]
      split_ifs <;> simp_all
  | cons i rest ih =>
      simp only [innerDPList_cons, restrictedInnerDPList]
      split_ifs <;>
        first
        | exact le_top
        | exact min_le_min (ih k ζ) le_top
        | exact min_le_min (ih k ζ) (add_le_add_left (ih (k - 1) (ζ - I.profit i)) _)

theorem restrictedInnerDPList_le_of_subset (I : ColoredKnapsack n m) (zMin zMax : ℤ)
    {S : Finset (Fin n)}
    (hwin : ∀ T ⊆ S, zMin ≤ I.totalProfit T ∧ I.totalProfit T ≤ zMax)
    (hwcap : I.totalWeight S ≤ I.capacity) :
    ∀ (L : List (Fin n)), L.Nodup →
      I.restrictedInnerDPList zMin zMax L (S ∩ L.toFinset).card
        (I.totalProfit (S ∩ L.toFinset)) ≤
        (I.totalWeight (S ∩ L.toFinset) : WithTop ℤ)
  | [], _ => by
      simp only [List.toFinset_nil, Finset.inter_empty, Finset.card_empty, I.totalProfit_empty,
        I.totalWeight_empty, restrictedInnerDPList]
      have h0 := hwin ∅ (Finset.empty_subset S)
      rw [I.totalProfit_empty] at h0
      simp [h0]
  | i :: rest, hnodup => by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi_not_mem, hrest_nodup⟩
      have hi_not_fin : i ∉ rest.toFinset := by simpa using hi_not_mem
      have ih := I.restrictedInnerDPList_le_of_subset zMin zMax hwin hwcap rest hrest_nodup
      let S_all := S ∩ (i :: rest).toFinset
      let S_rest := S ∩ rest.toFinset
      have hz_all := hwin S_all Finset.inter_subset_left
      have hw_all : (I.totalWeight S_all : WithTop ℤ) ≤ (I.capacity : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (le_trans (I.totalWeight_mono Finset.inter_subset_left) hwcap)
      simp only [restrictedInnerDPList]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz_all hnot]
      by_cases hiS : i ∈ S
      · have hS_eq : S_all = insert i S_rest := by
          ext x
          simp only [S_all, S_rest, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hxS, h⟩ ↦ h.elim (fun h' ↦ Or.inl h') (fun h' ↦ Or.inr ⟨hxS, h'⟩),
            fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ hiS, Or.inl h'⟩)
              (fun ⟨hxS, h'⟩ ↦ ⟨hxS, Or.inr h'⟩)⟩
        have hi_not_rest : i ∉ S_rest := fun h ↦ hi_not_fin (Finset.mem_inter.mp h).2
        have hcard_eq : S_all.card = S_rest.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem hi_not_rest]
        have hprof_eq : I.totalProfit S_all = I.profit i + I.totalProfit S_rest := by
          rw [hS_eq, I.totalProfit_insert hi_not_rest]
        have hw_eq : (I.totalWeight S_all : WithTop ℤ) =
            (I.totalWeight S_rest : WithTop ℤ) + (I.weight i : WithTop ℤ) := by
          rw [hS_eq, I.totalWeight_insert hi_not_rest, add_comm]
          rfl
        have hk : 1 ≤ S_all.card := by omega
        have hyes_le : I.restrictedInnerDPList zMin zMax rest (S_all.card - 1)
              (I.totalProfit S_all - I.profit i) + (I.weight i : WithTop ℤ) ≤
            (I.totalWeight S_all : WithTop ℤ) := by
          have hc' : S_all.card - 1 = S_rest.card := by omega
          have hp' : I.totalProfit S_all - I.profit i = I.totalProfit S_rest := by linarith
          rw [hc', hp', hw_eq]
          exact add_le_add_left ih _
        have hmin_le : min (I.restrictedInnerDPList zMin zMax rest S_all.card (I.totalProfit S_all))
            (if 1 ≤ S_all.card then
              I.restrictedInnerDPList zMin zMax rest (S_all.card - 1)
                (I.totalProfit S_all - I.profit i) + (I.weight i : WithTop ℤ)
            else ⊤) ≤ (I.totalWeight S_all : WithTop ℤ) := by
          simp only [hk, ↓reduceIte]
          exact min_le_of_right_le hyes_le
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (le_trans hmin_le hw_all) hnot]
        exact hmin_le
      · have hS_eq : S_all = S_rest := by
          ext x
          simp only [S_all, S_rest, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hxS, h⟩ ↦ ⟨hxS, h.resolve_left fun h' ↦ hiS (h' ▸ hxS)⟩,
            fun ⟨hxS, hx_rest⟩ ↦ ⟨hxS, Or.inr hx_rest⟩⟩
        have hmin_le : min (I.restrictedInnerDPList zMin zMax rest S_all.card (I.totalProfit S_all))
            (if 1 ≤ S_all.card then
              I.restrictedInnerDPList zMin zMax rest (S_all.card - 1)
                (I.totalProfit S_all - I.profit i) + (I.weight i : WithTop ℤ)
            else ⊤) ≤ (I.totalWeight S_all : WithTop ℤ) := by
          rw [hS_eq]
          exact min_le_of_left_le ih
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (le_trans hmin_le hw_all) hnot]
        exact hmin_le

/-- Explicit item-by-item restricted inner DP backtracking matching `restrictedInnerDPList`
(Algorithm 6.2, `manuscript.tex:1047-1052`). -/
@[expose] def restrictedInnerDPBacktrack (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    List (Fin n) → ℕ → ℤ → Finset (Fin n)
  | [], _, _ => ∅
  | i :: rest, k, ζ =>
      if zMin ≤ ζ ∧ ζ ≤ zMax then
        let target := I.restrictedInnerDPList zMin zMax (i :: rest) k ζ
        let wNo := I.restrictedInnerDPList zMin zMax rest k ζ
        let wYes :=
          if 1 ≤ k then
            I.restrictedInnerDPList zMin zMax rest (k - 1) (ζ - I.profit i) +
              (I.weight i : WithTop ℤ)
          else ⊤
        if wNo = target then
          I.restrictedInnerDPBacktrack zMin zMax rest k ζ
        else if 1 ≤ k ∧ wYes = target then
          insert i (I.restrictedInnerDPBacktrack zMin zMax rest (k - 1) (ζ - I.profit i))
        else ∅
      else ∅

theorem restrictedInnerDPBacktrack_spec (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (k : ℕ) (ζ : ℤ),
      I.restrictedInnerDPList zMin zMax L k ζ < ⊤ →
      I.restrictedInnerDPBacktrack zMin zMax L k ζ ⊆ L.toFinset ∧
        (I.restrictedInnerDPBacktrack zMin zMax L k ζ).card = k ∧
        I.totalProfit (I.restrictedInnerDPBacktrack zMin zMax L k ζ) = ζ ∧
        (I.totalWeight (I.restrictedInnerDPBacktrack zMin zMax L k ζ) : WithTop ℤ) ≤
          I.restrictedInnerDPList zMin zMax L k ζ
  | [], _, k, ζ, hlt => by
      simp only [restrictedInnerDPList] at hlt
      by_cases h : k = 0 ∧ ζ = 0 ∧ zMin ≤ 0 ∧ 0 ≤ zMax
      · rcases h with ⟨rfl, rfl, hz1, hz2⟩
        simp [restrictedInnerDPBacktrack, restrictedInnerDPList, hz1, hz2]
      · simp [h] at hlt
  | i :: rest, hnodup, k, ζ, hlt => by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi_not_mem, hrest_nodup⟩
      have hi_not_fin : i ∉ rest.toFinset := by simpa using hi_not_mem
      have ih := I.restrictedInnerDPBacktrack_spec zMin zMax rest hrest_nodup
      have hz : zMin ≤ ζ ∧ ζ ≤ zMax := by
        by_contra hnot
        simp only [restrictedInnerDPList, hnot, ↓reduceIte] at hlt
        exact lt_irrefl (⊤ : WithTop ℤ) hlt
      let target := I.restrictedInnerDPList zMin zMax (i :: rest) k ζ
      let wNo := I.restrictedInnerDPList zMin zMax rest k ζ
      let wYes :=
        if 1 ≤ k then
          I.restrictedInnerDPList zMin zMax rest (k - 1) (ζ - I.profit i) +
            (I.weight i : WithTop ℤ)
        else ⊤
      have hw_cap : min wNo wYes ≤ (I.capacity : WithTop ℤ) := by
        by_contra hnot
        have htop : target = ⊤ := by
          dsimp only [target, wNo, wYes]
          rw [restrictedInnerDPList, ite_eq_left hz, ite_eq_right hnot]
        exact lt_irrefl (⊤ : WithTop ℤ) (htop ▸ hlt)
      have htarget_eq : target = min wNo wYes := by
        dsimp only [target, wNo, wYes]
        rw [restrictedInnerDPList, ite_eq_left hz, ite_eq_left hw_cap]
      simp only [restrictedInnerDPBacktrack, hz]
      change (if wNo = target then
          I.restrictedInnerDPBacktrack zMin zMax rest k ζ
        else if 1 ≤ k ∧ wYes = target then
          insert i (I.restrictedInnerDPBacktrack zMin zMax rest (k - 1) (ζ - I.profit i))
        else ∅) |> fun S ↦
          S ⊆ (i :: rest).toFinset ∧ S.card = k ∧ I.totalProfit S = ζ ∧
            (I.totalWeight S : WithTop ℤ) ≤ target
      by_cases heq : wNo = target
      · simp only [heq, ↓reduceIte]
        have hlt_rest : wNo < ⊤ := heq ▸ hlt
        obtain ⟨hsub, hcard, hprof, hw⟩ := ih k ζ hlt_rest
        refine ⟨Finset.Subset.trans hsub ?_, hcard, hprof, ?_⟩
        · simp
        · rw [← heq]
          exact hw
      · have hwYes_eq : wYes = target := by
          rw [htarget_eq]
          rcases min_choice wNo wYes with h1 | h2
          · exact absurd (h1.symm.trans htarget_eq.symm) heq
          · exact h2.symm
        have hk : 1 ≤ k := by
          by_contra hk_not
          have htop : wYes = ⊤ := ite_eq_right hk_not
          rw [hwYes_eq] at htop
          exact lt_irrefl (⊤ : WithTop ℤ) (htop ▸ hlt)
        simp only [heq, hk, hwYes_eq, and_self, ↓reduceIte]
        have hb_eq :
            target =
              I.restrictedInnerDPList zMin zMax rest (k - 1) (ζ - I.profit i) +
                (I.weight i : WithTop ℤ) := by
          simpa [wYes, hk] using hwYes_eq.symm
        have hlt_rest : I.restrictedInnerDPList zMin zMax rest (k - 1) (ζ - I.profit i) < ⊤ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          have htop' : target = ⊤ := by
            rw [hb_eq, htop]
            simp
          exact lt_irrefl (⊤ : WithTop ℤ) (htop' ▸ hlt)
        obtain ⟨hsub, hcard, hprof, hw⟩ := ih (k - 1) (ζ - I.profit i) hlt_rest
        have hiS : i ∉ I.restrictedInnerDPBacktrack zMin zMax rest (k - 1) (ζ - I.profit i) :=
          fun hi ↦ hi_not_fin (hsub hi)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · simp [List.toFinset_cons, hsub hx']
        · rw [Finset.card_insert_of_notMem hiS, hcard]
          omega
        · rw [I.totalProfit_insert hiS, hprof]
          ring
        · have hw_ins :
              (I.totalWeight
                (insert i
                  (I.restrictedInnerDPBacktrack zMin zMax rest (k - 1) (ζ - I.profit i))) :
                WithTop ℤ) =
                (I.totalWeight
                  (I.restrictedInnerDPBacktrack zMin zMax rest (k - 1) (ζ - I.profit i)) :
                  WithTop ℤ) +
                  (I.weight i : WithTop ℤ) := by
            rw [I.totalWeight_insert hiS, add_comm]
            rfl
          rw [hw_ins, hb_eq]
          exact add_le_add_left hw _

/-- Restricted inner DP table for color $c$. -/
@[expose] def restrictedInnerDPTable (zMin zMax : ℤ) (c : Fin m) (k : ℕ) (ζ : ℤ) : WithTop ℤ :=
  I.restrictedInnerDPList zMin zMax ((I.colorClass c).sort (· ≤ ·)) k ζ

theorem innerDPTable_le_restrictedInnerDPTable (zMin zMax : ℤ) (c : Fin m) (k : ℕ) (ζ : ℤ) :
    I.innerDPTable c k ζ ≤ I.restrictedInnerDPTable zMin zMax c k ζ := by
  rw [innerDPTable_def]
  exact I.innerDPList_le_restrictedInnerDPList zMin zMax _ k ζ

/-- Restricted attainable pairs $\mathcal{S}_c$ within $[z_{\min}, z_{\max}]$ and weight $\le b$. -/
@[expose] def restrictedAttainablePairs (zMin zMax : ℤ) (c : Fin m) : Finset (ℕ × ℤ) :=
  (Finset.Iic (I.colorClass c).card ×ˢ Finset.Icc zMin zMax).filter fun p ↦
    I.restrictedInnerDPTable zMin zMax c p.1 p.2 ≤ (I.capacity : WithTop ℤ)

/-- Restricted outer DP table over color stages $c \in \{0, \dots, m\}$. -/
@[expose] def restrictedOuterDPTable (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    ℕ → ℕ → ℕ → ℤ → WithTop ℤ
  | 0, t, d, z =>
      if t = 0 ∧ d = 0 ∧ z = 0 ∧ zMin ≤ 0 ∧ 0 ≤ zMax then (0 : ℤ) else ⊤
  | c + 1, t, d, z =>
      if hc : c < m then
        if zMin ≤ z ∧ z ≤ zMax then
          let w := (((Finset.Iic t ×ˢ Finset.Iic d) ×ˢ
              I.restrictedAttainablePairs zMin zMax ⟨c, hc⟩).filter fun q ↦
                q.1.1 + q.2.1 = t ∧ max q.1.2 q.2.1 = d).inf fun q ↦
              I.restrictedOuterDPTable zMin zMax c q.1.1 q.1.2 (z - q.2.2) +
                I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ q.2.1 q.2.2
          if w ≤ (I.capacity : WithTop ℤ) then w else ⊤
        else ⊤
      else
        I.restrictedOuterDPTable zMin zMax c t d z

theorem outerDPTable_le_restrictedOuterDPTable (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    ∀ (c t d : ℕ) (z : ℤ),
      I.outerDPTable c t d z ≤ I.restrictedOuterDPTable zMin zMax c t d z
  | 0, t, d, z => by
      simp only [outerDPTable_zero, restrictedOuterDPTable]
      split_ifs <;> simp_all
  | c + 1, t, d, z => by
      simp only [restrictedOuterDPTable]
      split_ifs with hc hz hw
      · apply Finset.le_inf
        rintro ⟨⟨t', d'⟩, ⟨k, ζ⟩⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
          restrictedAttainablePairs, Finset.mem_Icc] at hq
        rcases hq with ⟨⟨⟨_, _⟩, ⟨⟨hk, _⟩, hp_lt⟩⟩, ht_eq, hd_eq⟩
        have hp_att : (k, ζ) ∈ I.attainablePairs ⟨c, hc⟩ := by
          rw [mem_attainablePairs_iff, ← I.innerDPTable_eq_innerDPExact]
          exact ⟨hk, lt_of_le_of_lt (I.innerDPTable_le_restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ)
            (lt_of_le_of_lt hp_lt (WithTop.coe_lt_top _))⟩
        have hstep := I.outerDPTable_succ_le_transition hc (t' := t') (d' := d')
          (z' := z - ζ) hp_att
        rw [ht_eq, hd_eq, sub_add_cancel] at hstep
        exact le_trans hstep
          (add_le_add (I.outerDPTable_le_restrictedOuterDPTable zMin zMax c t' d' (z - ζ))
            (I.innerDPTable_le_restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ))
      · exact le_top
      · exact le_top
      · rw [I.outerDPTable_succ_of_not_lt hc]
        exact I.outerDPTable_le_restrictedOuterDPTable zMin zMax c t d z

/-- Explicit outer DP backtracking matching `restrictedOuterDPTable`
(Algorithm 6.2, `manuscript.tex:1047-1052`). -/
@[expose] def restrictedOuterDPBacktrack (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    ℕ → ℕ → ℕ → ℤ → Finset (Fin n)
  | 0, _, _, _ => ∅
  | c + 1, t, d, z =>
      if hc : c < m then
        if zMin ≤ z ∧ z ≤ zMax then
          let cands : List (ℕ × ℕ × ℕ × ℤ) :=
            (List.range (t + 1)).flatMap fun t' ↦
              (List.range (d + 1)).flatMap fun d' ↦
                (List.range ((I.colorClass ⟨c, hc⟩).card + 1)).flatMap fun k ↦
                  ((List.range (zMax + 1 - zMin).toNat).map
                      fun r : ℕ ↦ zMin + (r : ℤ)).map fun ζ ↦ (t', d', k, ζ)
          match cands.find? fun q ↦
              let (t', d', k, ζ) := q
              decide (t' + k = t ∧ max d' k = d ∧
                I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ ≤ (I.capacity : WithTop ℤ) ∧
                I.restrictedOuterDPTable zMin zMax c t' d' (z - ζ) +
                  I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ =
                  I.restrictedOuterDPTable zMin zMax (c + 1) t d z) with
          | some (t', d', k, ζ) =>
              I.restrictedOuterDPBacktrack zMin zMax c t' d' (z - ζ) ∪
                I.restrictedInnerDPBacktrack zMin zMax
                  ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k ζ
          | none => ∅
        else ∅
      else
        I.restrictedOuterDPBacktrack zMin zMax c t d z

theorem restrictedOuterDPBacktrack_spec (I : ColoredKnapsack n m) (zMin zMax : ℤ) :
    ∀ {c : ℕ}, c ≤ m → ∀ (t d : ℕ) (z : ℤ),
      I.restrictedOuterDPTable zMin zMax c t d z < ⊤ →
      (∀ i ∈ I.restrictedOuterDPBacktrack zMin zMax c t d z, (I.color i).val < c) ∧
        (I.restrictedOuterDPBacktrack zMin zMax c t d z).card = t ∧
        I.maxColorCount (I.restrictedOuterDPBacktrack zMin zMax c t d z) = d ∧
        I.totalProfit (I.restrictedOuterDPBacktrack zMin zMax c t d z) = z ∧
        (I.totalWeight (I.restrictedOuterDPBacktrack zMin zMax c t d z) : WithTop ℤ) ≤
          I.restrictedOuterDPTable zMin zMax c t d z
  | 0, _, t, d, z, hlt => by
      simp only [restrictedOuterDPTable] at hlt
      by_cases h : t = 0 ∧ d = 0 ∧ z = 0 ∧ zMin ≤ 0 ∧ 0 ≤ zMax
      · rcases h with ⟨rfl, rfl, rfl, hz1, hz2⟩
        simp [restrictedOuterDPBacktrack, restrictedOuterDPTable, hz1, hz2]
      · simp [h] at hlt
  | c + 1, hc_le, t, d, z, hlt => by
      have hc : c < m := Nat.lt_of_succ_le hc_le
      have ih := I.restrictedOuterDPBacktrack_spec zMin zMax (Nat.le_of_lt hc)
      have hz : zMin ≤ z ∧ z ≤ zMax := by
        by_contra hnot
        simp only [restrictedOuterDPTable, hc, ↓reduceDIte, hnot, ↓reduceIte] at hlt
        exact lt_irrefl (⊤ : WithTop ℤ) hlt
      let w := (((Finset.Iic t ×ˢ Finset.Iic d) ×ˢ
          I.restrictedAttainablePairs zMin zMax ⟨c, hc⟩).filter fun q ↦
            q.1.1 + q.2.1 = t ∧ max q.1.2 q.2.1 = d).inf fun q ↦
          I.restrictedOuterDPTable zMin zMax c q.1.1 q.1.2 (z - q.2.2) +
            I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ q.2.1 q.2.2
      have hw_cap : w ≤ (I.capacity : WithTop ℤ) := by
        by_contra hnot
        have htop : I.restrictedOuterDPTable zMin zMax (c + 1) t d z = ⊤ := by
          rw [restrictedOuterDPTable, dite_eq_left hc, ite_eq_left hz]
          exact ite_eq_right hnot
        exact lt_irrefl (⊤ : WithTop ℤ) (htop ▸ hlt)
      have htable_eq : I.restrictedOuterDPTable zMin zMax (c + 1) t d z = w := by
        rw [restrictedOuterDPTable, dite_eq_left hc, ite_eq_left hz]
        exact ite_eq_left hw_cap
      have htable_lt : w < ⊤ := lt_of_le_of_lt hw_cap (WithTop.coe_lt_top _)
      obtain ⟨⟨⟨t', d'⟩, ⟨k, ζ⟩⟩, hq_mem, hq_eq⟩ := withTop_exists_eq_inf htable_lt
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
        restrictedAttainablePairs, Finset.mem_Icc] at hq_mem
      rcases hq_mem with ⟨⟨⟨ht', hd'⟩, ⟨⟨hk, hζ_lo, hζ_hi⟩, hinner_cap⟩⟩, ht_eq, hd_eq⟩
      let cands : List (ℕ × ℕ × ℕ × ℤ) :=
        (List.range (t + 1)).flatMap fun t' ↦
          (List.range (d + 1)).flatMap fun d' ↦
            (List.range ((I.colorClass ⟨c, hc⟩).card + 1)).flatMap fun k ↦
              ((List.range (zMax + 1 - zMin).toNat).map
                  fun r : ℕ ↦ zMin + (r : ℤ)).map fun ζ ↦ (t', d', k, ζ)
      let pred : ℕ × ℕ × ℕ × ℤ → Bool := fun q ↦
        let (t', d', k, ζ) := q
        decide (t' + k = t ∧ max d' k = d ∧
          I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ ≤ (I.capacity : WithTop ℤ) ∧
          I.restrictedOuterDPTable zMin zMax c t' d' (z - ζ) +
            I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k ζ =
            I.restrictedOuterDPTable zMin zMax (c + 1) t d z)
      let r : ℕ := (ζ - zMin).toNat
      have hr_coe : (r : ℤ) = ζ - zMin := Int.toNat_of_nonneg (by omega)
      have hz_span : ((zMax + 1 - zMin).toNat : ℤ) = zMax + 1 - zMin :=
        Int.toNat_of_nonneg (by omega)
      have hr_lt : r < (zMax + 1 - zMin).toNat := by omega
      have hcands_mem : (t', d', k, ζ) ∈ cands := by
        simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨t', Nat.lt_succ_of_le ht', d', Nat.lt_succ_of_le hd',
          k, Nat.lt_succ_of_le hk, ζ, ⟨r, hr_lt, by omega⟩, rfl⟩
      have hpred_mem : pred (t', d', k, ζ) = true := by
        simp only [pred, decide_eq_true_eq]
        exact ⟨ht_eq, hd_eq, hinner_cap, htable_eq.symm ▸ hq_eq.symm⟩
      simp only [restrictedOuterDPBacktrack, hc, ↓reduceDIte, hz]
      change (match cands.find? pred with
        | some (t', d', k, ζ) =>
            I.restrictedOuterDPBacktrack zMin zMax c t' d' (z - ζ) ∪
              I.restrictedInnerDPBacktrack zMin zMax
                ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k ζ
        | none => ∅) |> fun S ↦
          (∀ i ∈ S, (I.color i).val < c + 1) ∧ S.card = t ∧ I.maxColorCount S = d ∧
            I.totalProfit S = z ∧
            (I.totalWeight S : WithTop ℤ) ≤ I.restrictedOuterDPTable zMin zMax (c + 1) t d z
      cases hfind : cands.find? pred with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind (t', d', k, ζ) hcands_mem
          exact hnone hpred_mem
      | some q =>
          rcases q with ⟨t0, d0, k0, ζ0⟩
          have hq_pred := List.find?_some hfind
          simp only [pred, decide_eq_true_eq] at hq_pred
          rcases hq_pred with ⟨ht_eq0, hd_eq0, hinner_cap0, hsum_eq0⟩
          have hinner_lt0 : I.restrictedInnerDPTable zMin zMax ⟨c, hc⟩ k0 ζ0 < ⊤ :=
            lt_of_le_of_lt hinner_cap0 (WithTop.coe_lt_top _)
          have houter_lt0 : I.restrictedOuterDPTable zMin zMax c t0 d0 (z - ζ0) < ⊤ := by
            by_contra htop
            rw [not_lt, top_le_iff] at htop
            rw [htop] at hsum_eq0
            simp only [WithTop.top_add] at hsum_eq0
            rw [← hsum_eq0] at hlt
            exact lt_irrefl (⊤ : WithTop ℤ) hlt
          obtain ⟨hcol_prev, hcard_prev, hmax_prev, hprof_prev, hw_prev⟩ :=
            ih t0 d0 (z - ζ0) houter_lt0
          obtain ⟨hsub_cur, hcard_cur, hprof_cur, hw_cur⟩ :=
            I.restrictedInnerDPBacktrack_spec zMin zMax
              ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) (Finset.sort_nodup _ _) k0 ζ0 hinner_lt0
          rw [Finset.sort_toFinset] at hsub_cur
          let S_prev := I.restrictedOuterDPBacktrack zMin zMax c t0 d0 (z - ζ0)
          let S_cur :=
            I.restrictedInnerDPBacktrack zMin zMax ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k0 ζ0
          change (∀ i ∈ S_prev ∪ S_cur, (I.color i).val < c + 1) ∧
            (S_prev ∪ S_cur).card = t ∧ I.maxColorCount (S_prev ∪ S_cur) = d ∧
            I.totalProfit (S_prev ∪ S_cur) = z ∧
            (I.totalWeight (S_prev ∪ S_cur) : WithTop ℤ) ≤
              I.restrictedOuterDPTable zMin zMax (c + 1) t d z
          have hdisj : Disjoint S_prev S_cur := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := hcol_prev i hi1
            have h2 : (I.color i).val = c :=
              congrArg Fin.val (I.mem_colorClass_iff.mp (hsub_cur hi2))
            omega
          have hcc_self : I.colorCount (S_prev ∪ S_cur) ⟨c, hc⟩ = k0 := by
            have hinter : (S_prev ∪ S_cur) ∩ I.colorClass ⟨c, hc⟩ = S_cur := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_union, I.mem_colorClass_iff]
              constructor
              · rintro ⟨hi1 | hi2, hcol⟩
                · exact absurd (congrArg Fin.val hcol) (Nat.ne_of_lt (hcol_prev i hi1))
                · exact hi2
              · intro hi2
                exact ⟨Or.inr hi2, I.mem_colorClass_iff.mp (hsub_cur hi2)⟩
            rw [colorCount_def, hinter, hcard_cur]
          have hcc_prev_self : I.colorCount S_prev ⟨c, hc⟩ = 0 := by
            rw [colorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            simp only [Finset.mem_inter, I.mem_colorClass_iff] at hi
            exact absurd (congrArg Fin.val hi.2) (Nat.ne_of_lt (hcol_prev i hi.1))
          have hcc_ne : ∀ j : Fin m, j ≠ ⟨c, hc⟩ →
              I.colorCount (S_prev ∪ S_cur) j = I.colorCount S_prev j := by
            intro j hj
            have hinter : (S_prev ∪ S_cur) ∩ I.colorClass j = S_prev ∩ I.colorClass j := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_union, I.mem_colorClass_iff]
              constructor
              · rintro ⟨hi1 | hi2, hcol⟩
                · exact ⟨hi1, hcol⟩
                · exact absurd ((I.mem_colorClass_iff.mp (hsub_cur hi2)).symm.trans hcol) hj.symm
              · rintro ⟨hi1, hcol⟩
                exact ⟨Or.inl hi1, hcol⟩
            rw [colorCount_def, colorCount_def, hinter]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_union.mp hi with hi1 | hi2
            · exact Nat.lt_succ_of_lt (hcol_prev i hi1)
            · have h2 : (I.color i).val = c :=
                congrArg Fin.val (I.mem_colorClass_iff.mp (hsub_cur hi2))
              omega
          · rw [Finset.card_union_of_disjoint hdisj, hcard_prev, hcard_cur, ht_eq0]
          · rw [← hd_eq0, ← hmax_prev]
            apply le_antisymm
            · rw [maxColorCount_le_iff]
              intro j
              by_cases hj : j = ⟨c, hc⟩
              · subst hj
                rw [hcc_self]
                exact le_max_right _ _
              · rw [hcc_ne j hj]
                exact le_trans (I.colorCount_le_maxColorCount S_prev j) (le_max_left _ _)
            · apply max_le
              · rw [maxColorCount_le_iff]
                intro j
                by_cases hj : j = ⟨c, hc⟩
                · subst hj
                  rw [hcc_prev_self]
                  exact Nat.zero_le _
                · rw [← hcc_ne j hj]
                  exact I.colorCount_le_maxColorCount (S_prev ∪ S_cur) j
              · rw [← hcc_self]
                exact I.colorCount_le_maxColorCount (S_prev ∪ S_cur) ⟨c, hc⟩
          · rw [totalProfit_def, Finset.sum_union hdisj, ← totalProfit_def, ← totalProfit_def,
              hprof_prev, hprof_cur]
            ring
          · have hw_union : (I.totalWeight (S_prev ∪ S_cur) : WithTop ℤ) =
                (I.totalWeight S_prev : WithTop ℤ) + (I.totalWeight S_cur : WithTop ℤ) := by
              rw [totalWeight_def, Finset.sum_union hdisj, ← totalWeight_def, ← totalWeight_def]
              rfl
            rw [hw_union, ← hsum_eq0]
            exact add_le_add hw_prev hw_cur

/-- Feasible terminal states at stage $m$ of the restricted outer DP. -/
@[expose] def restrictedTerminalStates (zMin zMax : ℤ) : Finset (ℕ × ℕ × ℤ) :=
  (Finset.Iic n ×ˢ (Finset.Iic n ×ˢ Finset.Icc zMin zMax)).filter fun s ↦
    2 * s.2.1 ≤ s.1 + 1 ∧
      I.restrictedOuterDPTable zMin zMax m s.1 s.2.1 s.2.2 ≤ (I.capacity : WithTop ℤ)

/-- Feasible subset $\hat S \subseteq \mathcal{I}$ returned by Algorithm 6.2
(`manuscript.tex:1047-1052`): runs the restricted inner and outer DPs on scaled profits
$\hat p_i = \lfloor p_i / \lambda \rfloor$ within $[z_{\min}, z_{\max}]$ and capacity $b$,
and recovers a feasible subset achieving the maximum retained scaled profit level via explicit
outer and inner backtracking. -/
@[expose] noncomputable def secondFPTAS [NeZero n] (LB : ℤ) (ε : ℝ) : Finset (Fin n) :=
  let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
  let terms := I'.restrictedTerminalStates (I.zMin LB ε) (I.zMax LB ε)
  if hne : terms.Nonempty then
    let zBest := (terms.image fun s ↦ s.2.2).max' (hne.image _)
    let cands : List (ℕ × ℕ) :=
      (List.range (n + 1)).flatMap fun t ↦
        (List.range (n + 1)).map fun d ↦ (t, d)
    match cands.find? fun td ↦
        decide (2 * td.2 ≤ td.1 + 1 ∧
          I'.restrictedOuterDPTable (I.zMin LB ε) (I.zMax LB ε) m td.1 td.2 zBest ≤
            (I'.capacity : WithTop ℤ)) with
    | some (t, d) => I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest
    | none => ∅
  else ∅

theorem secondFPTAS_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.secondFPTAS LB ε =
      (let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
      let terms := I'.restrictedTerminalStates (I.zMin LB ε) (I.zMax LB ε)
      if hne : terms.Nonempty then
        let zBest := (terms.image fun s ↦ s.2.2).max' (hne.image _)
        let cands : List (ℕ × ℕ) :=
          (List.range (n + 1)).flatMap fun t ↦
            (List.range (n + 1)).map fun d ↦ (t, d)
        match cands.find? fun td ↦
            decide (2 * td.2 ≤ td.1 + 1 ∧
              I'.restrictedOuterDPTable (I.zMin LB ε) (I.zMax LB ε) m td.1 td.2 zBest ≤
                (I'.capacity : WithTop ℤ)) with
        | some (t, d) => I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest
        | none => ∅
      else ∅) := rfl

/-! ### Approximation Guarantee -/

private theorem opt_le_n_mul_pMax [NeZero n] (hp : 0 ≤ I.pMax) : I.opt ≤ (n : ℤ) * I.pMax := by
  obtain ⟨S, _, hopt⟩ := I.exists_isOptimal
  rw [← hopt, totalProfit_def]
  calc ∑ i ∈ S, I.profit i
      ≤ ∑ _i ∈ S, I.pMax := Finset.sum_le_sum fun i _ ↦ I.profit_le_pMax i
    _ = (S.card : ℤ) * I.pMax := by simp
    _ ≤ (n : ℤ) * I.pMax := by
        have hcard : (S.card : ℤ) ≤ (n : ℤ) :=
          Int.ofNat_le.mpr (by simpa using Finset.card_le_univ S)
        exact mul_le_mul_of_nonneg_right hcard hp

private theorem scaleFactor_lt_pMax [NeZero n] {LB : ℤ} {ε : ℝ}
    (hLB_hi : LB ≤ I.opt) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hp_pos : 0 < I.pMax) :
    I.scaleFactor LB ε < (I.pMax : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp' : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
  have hopt_le : (LB : ℝ) ≤ (n : ℝ) * (I.pMax : ℝ) := by
    exact_mod_cast le_trans hLB_hi (I.opt_le_n_mul_pMax (le_of_lt hp_pos))
  rw [scaleFactor_def, div_lt_iff₀ hn]
  have hmul : (I.pMax : ℝ) * (n : ℝ) = (n : ℝ) * (I.pMax : ℝ) := mul_comm _ _
  have hpos_prod : (0 : ℝ) < (I.pMax : ℝ) * (n : ℝ) := mul_pos hp' hn
  by_contra hle
  push Not at hle
  have hLB_pos : (0 : ℝ) < (LB : ℝ) := by
    by_contra hLB_le
    push Not at hLB_le
    have : ε * (LB : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε_pos) hLB_le
    linarith
  nlinarith

theorem scaleFactor_mul_secondFPTASScaledProfit_bounds [NeZero n] {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε : 0 < ε) (S : Finset (Fin n)) :
    I.scaleFactor LB ε * ((I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit S : ℝ) ≤
      (I.totalProfit S : ℝ) ∧
    (I.totalProfit S : ℝ) ≤
      I.scaleFactor LB ε * ((I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit S : ℝ) +
        (S.card : ℝ) * I.scaleFactor LB ε := by
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB hε
  simp only [totalProfit_def, withProfit_profit, Int.cast_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, ?_⟩
  · rw [secondFPTASScaledProfit_def]
    exact (le_div_iff₀' hlam).mp (Int.floor_le _)
  · have hcard_sum : (S.card : ℝ) * I.scaleFactor LB ε = ∑ _i ∈ S, I.scaleFactor LB ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [secondFPTASScaledProfit_def]
    have hfl := (div_lt_iff₀' hlam).mp
      (Int.lt_floor_add_one ((I.profit i : ℝ) / I.scaleFactor LB ε))
    rw [mul_add, mul_one] at hfl
    linarith

theorem secondFPTASScaledProfit_subset_opt_in_window [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange) (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt)
    (hUB : I.opt ≤ 3 * LB) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {Sstar : Finset (Fin n)} (hopt : I.IsOptimal Sstar)
    {T : Finset (Fin n)} (hT : T ⊆ Sstar) :
    I.zMin LB ε ≤ (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T ∧
      (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T ≤ I.zMax LB ε := by
  have hp_pos : 0 < I.pMax := hrange.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB_lo
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB_pos hε_pos
  have hlam_lt : I.scaleFactor LB ε < (I.pMax : ℝ) :=
    I.scaleFactor_lt_pMax hLB_hi hε_pos hε_lt hp_pos
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp' : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
  have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB_pos
  by_cases hnonneg : ∀ i : Fin n, 0 ≤ I.profit i
  · have hhat_nonneg : ∀ i : Fin n, 0 ≤ I.secondFPTASScaledProfit LB ε i := fun i ↦ by
      rw [secondFPTASScaledProfit_def, Int.floor_nonneg]
      exact div_nonneg (by exact_mod_cast hnonneg i) (le_of_lt hlam)
    have hT_nonneg : 0 ≤ (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T :=
      Finset.sum_nonneg fun i _ ↦ hhat_nonneg i
    have hT_le_S : (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T ≤
        (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit Sstar :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun i _ _ ↦ hhat_nonneg i
    have hS_le : ((I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit Sstar : ℝ) ≤
        ((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε := by
      have h1 := (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos Sstar).1
      rw [hopt.2] at h1
      rw [le_div_iff₀' hlam]
      have hUB_real : (I.opt : ℝ) ≤ ((3 * LB : ℤ) : ℝ) := by exact_mod_cast hUB
      linarith
    refine ⟨by simp [zMin_def, hnonneg, hT_nonneg], ?_⟩
    simp only [zMax_def]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hnonneg hnot]
    exact Int.cast_le.mp (le_trans (Int.cast_le.mpr hT_le_S) (le_trans hS_le (Int.le_ceil _)))
  · let N := Sstar.filter fun i : Fin n ↦ I.profit i < 0
    have hhat_pos : ∀ i : Fin n, 0 ≤ I.profit i → 0 ≤ I.secondFPTASScaledProfit LB ε i :=
      fun i hi ↦ by
        rw [secondFPTASScaledProfit_def, Int.floor_nonneg]
        exact div_nonneg (by exact_mod_cast hi) (le_of_lt hlam)
    have hlo : I.zMin LB ε ≤ (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T := by
      simp only [zMin_def, hnonneg, ↓reduceIte]
      rw [Int.floor_le_iff]
      have hT_ge_N : (∑ i ∈ N, (I.secondFPTASScaledProfit LB ε i : ℝ)) ≤
          ((I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T : ℝ) := by
        have h1 : ∑ i ∈ T ∩ N, I.secondFPTASScaledProfit LB ε i ≤
            ∑ i ∈ T, I.secondFPTASScaledProfit LB ε i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun i hiT hiN ↦ ?_
          apply hhat_pos
          by_contra hlt0
          push Not at hlt0
          exact hiN (Finset.mem_inter.mpr ⟨hiT, Finset.mem_filter.mpr ⟨hT hiT, hlt0⟩⟩)
        have h2 : ∑ i ∈ N, I.secondFPTASScaledProfit LB ε i ≤
            ∑ i ∈ T ∩ N, I.secondFPTASScaledProfit LB ε i := by
          have hsdiff := Finset.sum_sdiff (f := I.secondFPTASScaledProfit LB ε)
            (Finset.inter_subset_right (s₁ := T) (s₂ := N))
          have hnonpos : ∑ i ∈ N \ (T ∩ N), I.secondFPTASScaledProfit LB ε i ≤ 0 := by
            refine Finset.sum_nonpos fun i hi ↦ ?_
            have hneg : I.profit i < 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
            rw [secondFPTASScaledProfit_def]
            apply Int.floor_nonpos
            exact div_nonpos_of_nonpos_of_nonneg
              (le_of_lt (by exact_mod_cast hneg)) (le_of_lt hlam)
          linarith
        exact_mod_cast le_trans h2 h1
      have hN_bound : -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε ≤
          ∑ i ∈ N, (I.secondFPTASScaledProfit LB ε i : ℝ) := by
        rcases N.eq_empty_or_nonempty with hN_emp | hN_ne
        · simp only [hN_emp, Finset.sum_empty]
          apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hlam)
          nlinarith
        · obtain ⟨i0, hi0⟩ := hN_ne
          have hN_card_real : 2 * (N.card : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (IsOptimal.neg_profit_card_le I hopt
              (Finset.mem_filter.mp hi0).1 (Finset.mem_filter.mp hi0).2).2
          have hterm : ∀ i ∈ N,
              -((I.pMax : ℝ) / I.scaleFactor LB ε + 1) ≤
                (I.secondFPTASScaledProfit LB ε i : ℝ) := by
            intro i _
            have hip_real : -(I.pMax : ℝ) < (I.profit i : ℝ) :=
              by exact_mod_cast (hrange.2 i).1
            have hfl := Int.sub_one_lt_floor ((I.profit i : ℝ) / I.scaleFactor LB ε)
            have hdiv := div_lt_div_of_pos_right hip_real hlam
            rw [neg_div] at hdiv
            rw [secondFPTASScaledProfit_def]
            linarith
          have hsum_N : -(N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1) ≤
              ∑ i ∈ N, (I.secondFPTASScaledProfit LB ε i : ℝ) := by
            calc -(N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1)
                = ∑ _i ∈ N, -((I.pMax : ℝ) / I.scaleFactor LB ε + 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  ring
              _ ≤ ∑ i ∈ N, (I.secondFPTASScaledProfit LB ε i : ℝ) := Finset.sum_le_sum hterm
          have hcompare : -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε ≤
              -(N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1) := by
            have hlhs : -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε =
                -(((n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε) := by ring
            have hrhs : -(N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1) =
                -((N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1)) := by ring
            rw [hlhs, hrhs, neg_le_neg_iff]
            have hNc_nonneg : (0 : ℝ) ≤ (N.card : ℝ) := Nat.cast_nonneg _
            have hmul : (N.card : ℝ) * ((I.pMax : ℝ) + I.scaleFactor LB ε) ≤
                (n : ℝ) * (I.pMax : ℝ) := by nlinarith
            calc (N.card : ℝ) * ((I.pMax : ℝ) / I.scaleFactor LB ε + 1)
                = ((N.card : ℝ) * ((I.pMax : ℝ) + I.scaleFactor LB ε)) / I.scaleFactor LB ε := by
                  field_simp [ne_of_gt hlam]
              _ ≤ ((n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε :=
                  div_le_div_of_nonneg_right hmul (le_of_lt hlam)
          exact le_trans hcompare hsum_N
      linarith
    have hhi : (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T ≤ I.zMax LB ε := by
      simp only [zMax_def, hnonneg, ↓reduceIte]
      let P := Sstar \ N
      have hT_le_P : (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit T ≤
          (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit P := by
        simp only [totalProfit_def]
        have h1 : ∑ i ∈ T, I.secondFPTASScaledProfit LB ε i ≤
            ∑ i ∈ T ∩ P, I.secondFPTASScaledProfit LB ε i := by
          have hsdiff := Finset.sum_sdiff (f := I.secondFPTASScaledProfit LB ε)
            (Finset.inter_subset_left (s₁ := T) (s₂ := P))
          have hnonpos : ∑ i ∈ T \ (T ∩ P), I.secondFPTASScaledProfit LB ε i ≤ 0 := by
            refine Finset.sum_nonpos fun i hi ↦ ?_
            have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
            have hi_not_P : i ∉ P := fun hP ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr ⟨hiT, hP⟩)
            have hneg : I.profit i < 0 := by
              by_contra hge
              push Not at hge
              exact hi_not_P (Finset.mem_sdiff.mpr ⟨hT hiT, by simp [N, not_lt.mpr hge]⟩)
            rw [secondFPTASScaledProfit_def]
            apply Int.floor_nonpos
            exact div_nonpos_of_nonpos_of_nonneg
              (le_of_lt (by exact_mod_cast hneg)) (le_of_lt hlam)
          linarith
        have h2 : ∑ i ∈ T ∩ P, I.secondFPTASScaledProfit LB ε i ≤
            ∑ i ∈ P, I.secondFPTASScaledProfit LB ε i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun i hiP _ ↦ ?_
          apply hhat_pos
          have hi_not_N : i ∉ N := (Finset.mem_sdiff.mp hiP).2
          by_contra hlt0
          push Not at hlt0
          exact hi_not_N (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hiP).1, hlt0⟩)
        exact le_trans h1 h2
      have hP_scaled := (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos P).1
      have hsplit : I.totalProfit P + I.totalProfit N = I.opt := by
        dsimp only [P, N]
        rw [← hopt.2, totalProfit_def, totalProfit_def, totalProfit_def,
          Finset.sum_sdiff (Finset.filter_subset _ _)]
      have hN_lower : -((n : ℤ) * I.pMax) ≤ I.totalProfit N := by
        have h1 : -((N.card : ℤ) * I.pMax) ≤ I.totalProfit N := by
          rw [totalProfit_def]
          calc -((N.card : ℤ) * I.pMax)
              = ∑ _i ∈ N, -I.pMax := by simp
            _ ≤ ∑ i ∈ N, I.profit i := Finset.sum_le_sum fun i _ ↦ le_of_lt (hrange.2 i).1
        have hcard : (N.card : ℤ) ≤ (n : ℤ) :=
          Int.ofNat_le.mpr (by simpa using Finset.card_le_univ N)
        nlinarith [hp_pos]
      have hP_bound : (I.totalProfit P : ℝ) ≤
          (((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) := by
        exact_mod_cast
          (by linarith [hUB, hsplit, hN_lower] : I.totalProfit P ≤ (3 * LB : ℤ) + (n : ℤ) * I.pMax)
      have hP_div : ((I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit P : ℝ) ≤
          (((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) / I.scaleFactor LB ε := by
        rw [le_div_iff₀' hlam]
        linarith
      exact Int.cast_le.mp
        (le_trans (Int.cast_le.mpr hT_le_P) (le_trans hP_div (Int.le_ceil _)))
    exact ⟨hlo, hhi⟩

private theorem restrictedOuterDPTable_le_of_subset (I : ColoredKnapsack n m) (zMin zMax : ℤ)
    {S : Finset (Fin n)}
    (hwin : ∀ T ⊆ S, zMin ≤ I.totalProfit T ∧ I.totalProfit T ≤ zMax)
    (hwcap : I.totalWeight S ≤ I.capacity) :
    ∀ {c : ℕ}, c ≤ m →
      let Sc := S.filter fun i ↦ (I.color i).val < c
      I.restrictedOuterDPTable zMin zMax c Sc.card (I.maxColorCount Sc) (I.totalProfit Sc) ≤
        (I.totalWeight Sc : WithTop ℤ)
  | 0, _ => by
      dsimp only
      have hemp : (S.filter fun i ↦ (I.color i).val < 0) = ∅ := by
        ext i
        simp
      have hz0 := hwin ∅ (Finset.empty_subset S)
      rw [I.totalProfit_empty] at hz0
      simp [restrictedOuterDPTable, hz0]
  | c + 1, hc_le => by
      have hc : c < m := Nat.lt_of_succ_le hc_le
      have ih := I.restrictedOuterDPTable_le_of_subset zMin zMax hwin hwcap (Nat.le_of_lt hc)
      dsimp only at ih ⊢
      let cFin : Fin m := ⟨c, hc⟩
      let S_prev := S.filter fun i ↦ (I.color i).val < c
      let S_all := S.filter fun i ↦ (I.color i).val < c + 1
      let S_c := S ∩ I.colorClass cFin
      have hdisj : Disjoint S_prev S_c := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hlt : (I.color i).val < c := (Finset.mem_filter.mp hi1).2
        have heq := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hi2).2
        rw [heq] at hlt
        exact Nat.lt_irrefl c hlt
      have hunion : S_all = S_prev ∪ S_c := by
        ext i
        simp only [S_all, S_prev, S_c, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
          mem_colorClass_iff]
        constructor
        · rintro ⟨hiS, hlt⟩
          by_cases heq : I.color i = cFin
          · exact Or.inr ⟨hiS, heq⟩
          · have hne : (I.color i).val ≠ c := fun h ↦ heq (Fin.ext h)
            exact Or.inl ⟨hiS, by omega⟩
        · rintro (⟨hiS, hlt⟩ | ⟨hiS, heq⟩)
          · exact ⟨hiS, by omega⟩
          · have hval : (I.color i).val = c := congrArg Fin.val heq
            exact ⟨hiS, by omega⟩
      have hz_all := hwin S_all (Finset.filter_subset _ _)
      have hw_all : (I.totalWeight S_all : WithTop ℤ) ≤ (I.capacity : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (le_trans (I.totalWeight_mono (Finset.filter_subset _ _)) hwcap)
      have hcard_eq : S_prev.card + S_c.card = S_all.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hcc_self : I.colorCount S_all cFin = S_c.card := by
        rw [colorCount_def]
        congr 1
        ext i
        simp only [S_all, S_c, Finset.mem_inter, Finset.mem_filter, mem_colorClass_iff]
        refine ⟨fun ⟨⟨hiS, _⟩, heq⟩ ↦ ⟨hiS, heq⟩, fun ⟨hiS, heq⟩ ↦ ?_⟩
        have hval : (I.color i).val = c := congrArg Fin.val heq
        exact ⟨⟨hiS, by omega⟩, heq⟩
      have hmax_eq : max (I.maxColorCount S_prev) S_c.card = I.maxColorCount S_all := by
        apply le_antisymm
        · refine max_le ?_ (hcc_self ▸ I.colorCount_le_maxColorCount S_all cFin)
          rw [maxColorCount_le_iff]
          intro j
          exact le_trans
            (Finset.card_le_card
              (Finset.inter_subset_inter_right (hunion ▸ Finset.subset_union_left)))
            (I.colorCount_le_maxColorCount S_all j)
        · rw [maxColorCount_le_iff]
          intro j
          by_cases hjc : j = cFin
          · subst hjc
            rw [hcc_self]
            exact le_max_right _ _
          · have hcc : I.colorCount S_all j = I.colorCount S_prev j := by
              rw [colorCount_def, colorCount_def]
              congr 1
              ext i
              simp only [S_all, S_prev, Finset.mem_inter, Finset.mem_filter, mem_colorClass_iff]
              refine ⟨fun ⟨⟨hiS, hlt⟩, heq⟩ ↦ ?_,
                fun ⟨⟨hiS, hlt⟩, heq⟩ ↦ ⟨⟨hiS, by omega⟩, heq⟩⟩
              have hne : (I.color i).val ≠ c := fun h ↦ hjc (heq.symm.trans (Fin.ext h))
              exact ⟨⟨hiS, by omega⟩, heq⟩
            rw [hcc]
            exact le_trans (I.colorCount_le_maxColorCount S_prev j) (le_max_left _ _)
      have hprof_eq : I.totalProfit S_prev + I.totalProfit S_c = I.totalProfit S_all := by
        rw [totalProfit_def, totalProfit_def, totalProfit_def, hunion, Finset.sum_union hdisj]
      have hw_eq : (I.totalWeight S_prev : WithTop ℤ) + (I.totalWeight S_c : WithTop ℤ) =
          (I.totalWeight S_all : WithTop ℤ) := by
        rw [totalWeight_def, totalWeight_def, totalWeight_def, hunion, Finset.sum_union hdisj,
          WithTop.coe_add]
      have hinner_le : I.restrictedInnerDPTable zMin zMax cFin S_c.card (I.totalProfit S_c) ≤
          (I.totalWeight S_c : WithTop ℤ) := by
        have hlist := I.restrictedInnerDPList_le_of_subset zMin zMax hwin hwcap
          ((I.colorClass cFin).sort (· ≤ ·)) (Finset.sort_nodup _ _)
        rwa [Finset.sort_toFinset] at hlist
      have hinner_cap : I.restrictedInnerDPTable zMin zMax cFin S_c.card (I.totalProfit S_c) ≤
          (I.capacity : WithTop ℤ) :=
        le_trans hinner_le
          (WithTop.coe_le_coe.mpr (le_trans (I.totalWeight_mono Finset.inter_subset_left) hwcap))
      have hp_att : (S_c.card, I.totalProfit S_c) ∈
          I.restrictedAttainablePairs zMin zMax cFin := by
        simp only [restrictedAttainablePairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Iic, Finset.mem_Icc]
        exact ⟨⟨Finset.card_le_card Finset.inter_subset_right,
          hwin S_c Finset.inter_subset_left⟩, hinner_cap⟩
      have hmem : ((S_prev.card, I.maxColorCount S_prev), (S_c.card, I.totalProfit S_c)) ∈
          ((Finset.Iic S_all.card ×ˢ Finset.Iic (I.maxColorCount S_all)) ×ˢ
            I.restrictedAttainablePairs zMin zMax cFin).filter fun q ↦
              q.1.1 + q.2.1 = S_all.card ∧ max q.1.2 q.2.1 = I.maxColorCount S_all := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
        exact ⟨⟨⟨by omega, hmax_eq ▸ le_max_left _ _⟩, hp_att⟩, hcard_eq, hmax_eq⟩
      simp only [restrictedOuterDPTable, hc, ↓reduceDIte]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz_all hnot]
      have hinf_le : (((Finset.Iic S_all.card ×ˢ Finset.Iic (I.maxColorCount S_all)) ×ˢ
            I.restrictedAttainablePairs zMin zMax cFin).filter fun q ↦
              q.1.1 + q.2.1 = S_all.card ∧ max q.1.2 q.2.1 = I.maxColorCount S_all).inf
          (fun q ↦ I.restrictedOuterDPTable zMin zMax c q.1.1 q.1.2
              (I.totalProfit S_all - q.2.2) +
            I.restrictedInnerDPTable zMin zMax cFin q.2.1 q.2.2) ≤
          (I.totalWeight S_all : WithTop ℤ) := by
        refine le_trans (Finset.inf_le hmem) ?_
        have hsub_prof : I.totalProfit S_all - I.totalProfit S_c = I.totalProfit S_prev := by
          linarith
        rw [hsub_prof, ← hw_eq]
        exact add_le_add ih hinner_le
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (le_trans hinf_le hw_all) hnot]
      exact hinf_le

private theorem secondFPTAS_spec [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange) (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt)
    (hUB : I.opt ≤ 3 * LB) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {Sstar : Finset (Fin n)} (hopt : I.IsOptimal Sstar) :
    let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
    I.IsFeasible (I.secondFPTAS LB ε) ∧
      I'.totalProfit Sstar ≤ I'.totalProfit (I.secondFPTAS LB ε) := by
  dsimp only
  let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
  let terms := I'.restrictedTerminalStates (I.zMin LB ε) (I.zMax LB ε)
  have hwin : ∀ T ⊆ Sstar, I.zMin LB ε ≤ I'.totalProfit T ∧ I'.totalProfit T ≤ I.zMax LB ε :=
    fun T hT ↦
      I.secondFPTASScaledProfit_subset_opt_in_window hrange hLB_lo hLB_hi hUB hε_pos hε_lt hopt hT
  have houter := I'.restrictedOuterDPTable_le_of_subset (I.zMin LB ε) (I.zMax LB ε) hwin
    hopt.1.1 (le_rfl : m ≤ m)
  dsimp only at houter
  have hfilter_all : (Sstar.filter fun i ↦ (I'.color i).val < m) = Sstar := by
    ext i
    simp
  rw [hfilter_all] at houter
  have hterm_mem : (Sstar.card, I.maxColorCount Sstar, I'.totalProfit Sstar) ∈ terms := by
    simp only [terms, restrictedTerminalStates, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic, Finset.mem_Icc]
    have hcard_le : Sstar.card ≤ n := by simpa using Finset.card_le_univ Sstar
    have hmax_le : I'.maxColorCount Sstar ≤ n :=
      le_trans (Finset.sup_le fun c _ ↦ I'.colorCount_le_card Sstar c) hcard_le
    exact ⟨⟨hcard_le, hmax_le, hwin Sstar (Finset.Subset.refl Sstar)⟩, hopt.1.2,
      le_trans houter (WithTop.coe_le_coe.mpr hopt.1.1)⟩
  have hne : terms.Nonempty := ⟨_, hterm_mem⟩
  let zBest := (terms.image fun s ↦ s.2.2).max' (hne.image _)
  have hmem_img : I'.totalProfit Sstar ∈ terms.image (fun s ↦ s.2.2) :=
    Finset.mem_image.mpr ⟨_, hterm_mem, rfl⟩
  have hzBest_ge : I'.totalProfit Sstar ≤ zBest :=
    Finset.le_max' _ _ hmem_img
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    Finset.mem_image.mp ((terms.image fun s ↦ s.2.2).max'_mem (hne.image _))
  have hs_z : s.2.2 = zBest := hs_eq
  simp only [terms, restrictedTerminalStates, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Iic, Finset.mem_Icc] at hs_mem
  rcases hs_mem with ⟨⟨ht_le, hd_le, _⟩, hcol_feas, houter_le⟩
  rw [hs_z] at houter_le
  let cands : List (ℕ × ℕ) :=
    (List.range (n + 1)).flatMap fun t ↦
      (List.range (n + 1)).map fun d ↦ (t, d)
  let pred : ℕ × ℕ → Bool := fun td ↦
    decide (2 * td.2 ≤ td.1 + 1 ∧
      I'.restrictedOuterDPTable (I.zMin LB ε) (I.zMax LB ε) m td.1 td.2 zBest ≤
        (I'.capacity : WithTop ℤ))
  have hcands_mem : (s.1, s.2.1) ∈ cands := by
    simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s.1, Nat.lt_succ_of_le ht_le, s.2.1, Nat.lt_succ_of_le hd_le, rfl⟩
  have hpred_mem : pred (s.1, s.2.1) = true := by
    simp only [pred, decide_eq_true_eq]
    exact ⟨hcol_feas, houter_le⟩
  have h_secondFPTAS :
      I.secondFPTAS LB ε =
        match cands.find? pred with
        | some (t, d) =>
            I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest
        | none => ∅ := by
    rw [secondFPTAS]
    exact dite_eq_left hne
  rw [h_secondFPTAS]
  cases hfind : cands.find? pred with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind (s.1, s.2.1) hcands_mem
      exact hnone hpred_mem
  | some td =>
      rcases td with ⟨t, d⟩
      have htd_pred := List.find?_some hfind
      simp only [pred, decide_eq_true_eq] at htd_pred
      rcases htd_pred with ⟨hcol_td, houter_td⟩
      have hlt :
          I'.restrictedOuterDPTable (I.zMin LB ε) (I.zMax LB ε) m t d zBest < ⊤ :=
        lt_of_le_of_lt houter_td (WithTop.coe_lt_top I'.capacity)
      obtain ⟨_, hcard, hmax, hprof, hw⟩ :=
        I'.restrictedOuterDPBacktrack_spec (I.zMin LB ε) (I.zMax LB ε) (le_refl m) t d zBest hlt
      have hw_le :
          I.totalWeight
              (I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest) ≤
            I.capacity :=
        WithTop.coe_le_coe.mp (le_trans hw houter_td)
      refine ⟨⟨hw_le, ?_⟩, ?_⟩
      · rw [isColorFeasible_iff]
        change
          2 * I'.maxColorCount
              (I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest) ≤
            (I'.restrictedOuterDPBacktrack (I.zMin LB ε) (I.zMax LB ε) m t d zBest).card + 1
        rw [hmax, hcard]
        exact hcol_td
      · rw [hprof]
        exact hzBest_ge

/-- First part of Proposition 6.2: for every $\varepsilon \in (0, 1)$,
Algorithm 6.2 returns a feasible $\mathrm{ColKP}$ solution $\hat S \subseteq \mathcal{I}$. -/
theorem secondFPTAS_isFeasible [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange)
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ 3 * LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    I.IsFeasible (I.secondFPTAS LB ε) := by
  obtain ⟨Sstar, hopt⟩ := I.exists_isOptimal
  exact (I.secondFPTAS_spec hrange hLB_lo hLB_hi hUB hε_pos hε_lt hopt).1

/-- Second part of Proposition 6.2: for every $\varepsilon \in (0, 1)$,
Algorithm 6.2 returns a solution $\hat S$ with $p(\hat S) \ge (1 - \varepsilon)\mathrm{OPT}$. -/
theorem secondFPTAS_approx_guarantee [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange)
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ 3 * LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.secondFPTAS LB ε) : ℝ) := by
  have hLB_pos : 0 < LB := lt_of_lt_of_le hrange.1 hLB_lo
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB_pos hε_pos
  obtain ⟨Sstar, hopt⟩ := I.exists_isOptimal
  let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
  have hscaled_dom : (I'.totalProfit Sstar : ℝ) ≤
      (I'.totalProfit (I.secondFPTAS LB ε) : ℝ) := by
    exact_mod_cast (I.secondFPTAS_spec hrange hLB_lo hLB_hi hUB hε_pos hε_lt hopt).2
  have h1 :=
    (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos (I.secondFPTAS LB ε)).1
  have h2 := (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos Sstar).2
  have hcard_le : (Sstar.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_le_univ Sstar : Sstar.card ≤ n)
  have hSstar_lam : (Sstar.card : ℝ) * I.scaleFactor LB ε ≤ ε * (LB : ℝ) := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    calc (Sstar.card : ℝ) * I.scaleFactor LB ε
        ≤ (n : ℝ) * I.scaleFactor LB ε :=
          mul_le_mul_of_nonneg_right hcard_le (le_of_lt hlam)
      _ = ε * (LB : ℝ) := by
          rw [scaleFactor_def]
          field_simp [ne_of_gt hn]
  have hopt_cast : (I.totalProfit Sstar : ℝ) = (I.opt : ℝ) := by exact_mod_cast hopt.2
  have hLB_cast : (LB : ℝ) ≤ (I.opt : ℝ) := by exact_mod_cast hLB_hi
  nlinarith

/-- **Proposition 6.2 with $\mathrm{LB} = \textsc{LP-Round}$**:
instantiating Algorithm 6.2 with `I.lpLowerBound` returns a feasible solution. -/
theorem secondFPTAS_lpLowerBound_isFeasible [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hrange : I.HasBoundedProfitRange)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    I.IsFeasible (I.secondFPTAS I.lpLowerBound ε) :=
  I.secondFPTAS_isFeasible hrange I.pMax_le_lpLowerBound
    (I.lpLowerBound_le_opt hw)
    (by rw [← lpUpperBound_eq]; exact I.opt_le_lpUpperBound) hε_pos hε_lt

/-- **Proposition 6.2 approximation guarantee with
$\mathrm{LB} = p(\textsc{LP-Round})$**: instantiating Algorithm 6.2 with `I.lpLowerBound` yields
a feasible solution with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem secondFPTAS_lpLowerBound_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hrange : I.HasBoundedProfitRange)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.secondFPTAS I.lpLowerBound ε) : ℝ) :=
  I.secondFPTAS_approx_guarantee hrange I.pMax_le_lpLowerBound
    (I.lpLowerBound_le_opt hw)
    (by rw [← lpUpperBound_eq]; exact I.opt_le_lpUpperBound) hε_pos hε_lt

end ColoredKnapsack

end Papers.arxiv_2609_17713
