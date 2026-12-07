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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Papers.arxiv_2609_17713.Structure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profit-Indexed Color-by-Color Dynamic Program

This module formalizes Section 6 (Part A) of Ciccarelli and Furini (`arXiv:2609.17713v1`),
developing the profit-indexed reformulation $\mathrm{DP}^p_2$ of the color-by-color dynamic
program (Section 6, `manuscript.tex:910-1022`; Algorithm 6.1, `manuscript.tex:958-990`) and
proving its exactness (Proposition 6.1, `manuscript.tex:993-1022`) under standard Lean axioms.

## Main declarations

- `ColoredKnapsack.pAbs`, `ColoredKnapsack.innerSubsets`, `ColoredKnapsack.innerDPExact`,
  `ColoredKnapsack.innerDPList`, `ColoredKnapsack.innerDPBacktrack`,
  `ColoredKnapsack.innerDPBacktrack_spec`, `ColoredKnapsack.innerDPTable`,
  `ColoredKnapsack.innerDPTable_eq_innerDPExact`, `ColoredKnapsack.attainablePairs`: the inner
  DP $h_c(k, \zeta)$ (Eq. (6.1)), explicit backtracking, and attainable cardinality–profit pairs
  $\mathcal{S}_c$.
- `ColoredKnapsack.prefixColors`, `ColoredKnapsack.outerChoices`, `ColoredKnapsack.outerDPExact`,
  `ColoredKnapsack.outerDPTable`, `ColoredKnapsack.outerDPTable_succ_le_transition`,
  `ColoredKnapsack.outerDPTable_eq_outerDPExact`, `ColoredKnapsack.outerDPBacktrack`,
  `ColoredKnapsack.outerDPBacktrack_spec`: the outer DP $g(c, t, d, z)$ (Eq. (6.2)–(6.3)) and
  explicit backtracking.
- `ColoredKnapsack.secondDPTerminalStates`, `ColoredKnapsack.secondDPOpt`,
  `ColoredKnapsack.exists_subset_of_outerDPTable_le`, `ColoredKnapsack.secondDP_opt_eq`,
  `ColoredKnapsack.secondDPSolution`, `ColoredKnapsack.secondDP_isOptimal`: Algorithm 6.1 and
  exactness (Proposition 6.1, `manuscript.tex:993-1022`).

## Source correspondence

- Section 6, Eq. (6.1) (`manuscript.tex:910-930`):
  `ColoredKnapsack.pAbs`, `ColoredKnapsack.innerSubsets`, `ColoredKnapsack.innerDPExact`,
  `ColoredKnapsack.innerDPList`, `ColoredKnapsack.innerDPBacktrack`,
  `ColoredKnapsack.innerDPBacktrack_spec`, `ColoredKnapsack.innerDPTable`,
  `ColoredKnapsack.innerDPTable_eq_innerDPExact`, `ColoredKnapsack.attainablePairs`.
- Eq. (6.2), Eq. (6.3), Algorithm 6.1 (`manuscript.tex:985-988`), and Proposition 6.1
  (`manuscript.tex:932-1022`):
  `ColoredKnapsack.outerDPExact`, `ColoredKnapsack.outerDPTable`,
  `ColoredKnapsack.outerDPTable_succ_le_transition`,
  `ColoredKnapsack.outerDPTable_eq_outerDPExact`, `ColoredKnapsack.outerDPBacktrack`,
  `ColoredKnapsack.outerDPBacktrack_spec`, `ColoredKnapsack.secondDPTerminalStates`,
  `ColoredKnapsack.secondDPOpt`, `ColoredKnapsack.secondDP_opt_eq`,
  `ColoredKnapsack.secondDPSolution`, `ColoredKnapsack.secondDP_isOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Auxiliary `WithTop ℤ` and Color-Partition Helpers -/

private theorem withTop_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : WithTop ℤ) = ∑ i ∈ s, (f i : WithTop ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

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

private theorem pairwiseDisjoint_inter_colorClass (S : Finset (Fin n)) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j : Fin m ↦ S ∩ I.colorClass j) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have hc₁ := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hi₁).2
  have hc₂ := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hi₂).2
  exact hne (hc₁.symm.trans hc₂)

private theorem biUnion_inter_colorClass (S : Finset (Fin n)) :
    (Finset.univ.biUnion fun j : Fin m ↦ S ∩ I.colorClass j) = S := by
  ext i
  simp [mem_colorClass_iff]

/-! ### Inner Dynamic Program $h_c(k, \zeta)$ -/

/-- Sum of absolute item profits $p_{\mathrm{abs}} = \sum_{i \in \mathcal{I}} |p_i|$. -/
@[expose] def pAbs : ℤ :=
  ∑ i : Fin n, |I.profit i|

theorem pAbs_nonneg : 0 ≤ I.pAbs :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (I.profit i)

theorem abs_totalProfit_le_pAbs (S : Finset (Fin n)) :
    -I.pAbs ≤ I.totalProfit S ∧ I.totalProfit S ≤ I.pAbs := by
  have habs : |I.totalProfit S| ≤ I.pAbs := by
    calc |I.totalProfit S|
        = |∑ i ∈ S, I.profit i| := by rw [totalProfit_def]
      _ ≤ ∑ i ∈ S, |I.profit i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |I.profit i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ abs_nonneg _
  exact abs_le.mp habs

/-- Candidate subsets $S \subseteq \mathcal{I}_c$ with $|S| = k$ and $p(S) = \zeta$. -/
@[expose] def innerSubsets (c : Fin m) (k : ℕ) (ζ : ℤ) : Finset (Finset (Fin n)) :=
  (I.colorClass c).powerset.filter fun S ↦ S.card = k ∧ I.totalProfit S = ζ

/-- Exact inner DP value $h_c(k, \zeta) = \min \{w(S) : S \subseteq \mathcal{I}_c,\ |S| = k,\
p(S) = \zeta\} \in \mathrm{WithTop}\ \mathbb{Z}$. -/
@[expose] def innerDPExact (c : Fin m) (k : ℕ) (ζ : ℤ) : WithTop ℤ :=
  (I.innerSubsets c k ζ).inf fun S ↦ (I.totalWeight S : WithTop ℤ)

theorem innerDPExact_def (c : Fin m) (k : ℕ) (ζ : ℤ) :
    I.innerDPExact c k ζ =
      (I.innerSubsets c k ζ).inf fun S ↦ (I.totalWeight S : WithTop ℤ) := rfl

theorem innerDPExact_le_of_mem {c : Fin m} {k : ℕ} {ζ : ℤ} {S : Finset (Fin n)}
    (hsub : S ⊆ I.colorClass c) (hcard : S.card = k) (hprof : I.totalProfit S = ζ) :
    I.innerDPExact c k ζ ≤ (I.totalWeight S : WithTop ℤ) :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard, hprof⟩)

theorem exists_of_innerDPExact_lt_top {c : Fin m} {k : ℕ} {ζ : ℤ}
    (h : I.innerDPExact c k ζ < ⊤) :
    ∃ S ⊆ I.colorClass c, S.card = k ∧ I.totalProfit S = ζ ∧
      (I.totalWeight S : WithTop ℤ) = I.innerDPExact c k ζ := by
  obtain ⟨S, hS, hmin⟩ := withTop_exists_eq_inf h
  simp only [innerSubsets, Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2.1, hS.2.2, hmin.symm⟩

theorem innerDPExact_lt_top_iff {c : Fin m} {k : ℕ} {ζ : ℤ} :
    I.innerDPExact c k ζ < ⊤ ↔ ∃ S ⊆ I.colorClass c, S.card = k ∧ I.totalProfit S = ζ := by
  constructor
  · intro h
    obtain ⟨S, hsub, hcard, hprof, _⟩ := I.exists_of_innerDPExact_lt_top h
    exact ⟨S, hsub, hcard, hprof⟩
  · rintro ⟨S, hsub, hcard, hprof⟩
    exact lt_of_le_of_lt (I.innerDPExact_le_of_mem hsub hcard hprof) (WithTop.coe_lt_top _)

theorem innerDPExact_zero_zero (c : Fin m) : I.innerDPExact c 0 0 = (0 : ℤ) := by
  apply le_antisymm
  · simpa using
      I.innerDPExact_le_of_mem (Finset.empty_subset _) Finset.card_empty I.totalProfit_empty
  · apply Finset.le_inf
    intro S hS
    simp only [innerSubsets, Finset.mem_filter, Finset.card_eq_zero] at hS
    rcases hS with ⟨_, rfl, _⟩
    simp

/-- Recursive item-by-item inner DP over a list of items. -/
@[expose] def innerDPList (I : ColoredKnapsack n m) : List (Fin n) → ℕ → ℤ → WithTop ℤ
  | [], k, ζ => if k = 0 ∧ ζ = 0 then (0 : ℤ) else ⊤
  | i :: rest, k, ζ =>
      min (I.innerDPList rest k ζ)
        (if 1 ≤ k then
          I.innerDPList rest (k - 1) (ζ - I.profit i) + (I.weight i : WithTop ℤ)
        else ⊤)

theorem innerDPList_nil (k : ℕ) (ζ : ℤ) :
    I.innerDPList [] k ζ = if k = 0 ∧ ζ = 0 then (0 : WithTop ℤ) else ⊤ := rfl

theorem innerDPList_cons (i : Fin n) (rest : List (Fin n)) (k : ℕ) (ζ : ℤ) :
    I.innerDPList (i :: rest) k ζ =
      min (I.innerDPList rest k ζ)
        (if 1 ≤ k then
          I.innerDPList rest (k - 1) (ζ - I.profit i) + (I.weight i : WithTop ℤ)
        else ⊤) := rfl

theorem innerDPList_eq_inf (I : ColoredKnapsack n m) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (k : ℕ) (ζ : ℤ),
      I.innerDPList L k ζ =
        (L.toFinset.powerset.filter fun S ↦ S.card = k ∧ I.totalProfit S = ζ).inf
          fun S ↦ (I.totalWeight S : WithTop ℤ)
  | [], _, k, ζ => by
      simp only [innerDPList, List.toFinset_nil, Finset.powerset_empty]
      by_cases h : k = 0 ∧ ζ = 0
      · rcases h with ⟨rfl, rfl⟩
        have hfilt : ({∅} : Finset (Finset (Fin n))).filter
            (fun S ↦ S.card = 0 ∧ I.totalProfit S = 0) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero,
            and_iff_left_iff_imp]
          rintro rfl
          exact ⟨rfl, I.totalProfit_empty⟩
        rw [hfilt]
        simp
      · have hfilt : ({∅} : Finset (Finset (Fin n))).filter
            (fun S ↦ S.card = k ∧ I.totalProfit S = ζ) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl hk hz
          exact h ⟨hk.symm, hz.symm⟩
        rw [hfilt]
        simp only [Finset.inf_empty]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  | i :: rest, hnodup, k, ζ => by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi_not_mem, hrest_nodup⟩
      have hi_not_fin : i ∉ rest.toFinset := by simpa using hi_not_mem
      have ih := I.innerDPList_eq_inf rest hrest_nodup
      let F_no := rest.toFinset.powerset.filter fun S ↦ S.card = k ∧ I.totalProfit S = ζ
      let F_yes := rest.toFinset.powerset.filter fun S' ↦
        S'.card + 1 = k ∧ I.profit i + I.totalProfit S' = ζ
      have hsplit :
          ((i :: rest).toFinset.powerset.filter fun S ↦ S.card = k ∧ I.totalProfit S = ζ) =
            F_no ∪ F_yes.image (insert i) := by
        ext S
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_image, F_no, F_yes]
        constructor
        · rintro ⟨hsub, hcard, hprof⟩
          by_cases hiS : i ∈ S
          · right
            refine ⟨S.erase i, ⟨?_, ?_, ?_⟩, Finset.insert_erase hiS⟩
            · intro x hx
              rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with
                hx_eq | hx_rest
              · subst hx_eq
                exact absurd hx (Finset.notMem_erase _ S)
              · exact hx_rest
            · rw [Finset.card_erase_add_one hiS, hcard]
            · have hp := I.totalProfit_erase hiS
              linarith
          · left
            refine ⟨fun x hx ↦ ?_, hcard, hprof⟩
            rcases Finset.mem_insert.mp (hsub hx) with hx_eq | hx_rest
            · subst hx_eq
              exact absurd hx hiS
            · exact hx_rest
        · rintro (⟨hsub, hcard, hprof⟩ | ⟨S', ⟨hsub', hcard', hprof'⟩, rfl⟩)
          · exact ⟨Finset.Subset.trans hsub (Finset.subset_insert _ _), hcard, hprof⟩
          · have hiS' : i ∉ S' := fun h ↦ hi_not_fin (hsub' h)
            refine ⟨Finset.insert_subset_insert i hsub', ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hiS', hcard']
            · rw [I.totalProfit_insert hiS', hprof']
      rw [innerDPList, hsplit, Finset.inf_union, Finset.inf_image]
      congr 1
      · exact ih k ζ
      · by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceIte]
          have hF_yes : F_yes = rest.toFinset.powerset.filter fun S' ↦
              S'.card = k - 1 ∧ I.totalProfit S' = ζ - I.profit i := by
            ext S'
            simp only [F_yes, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, by linarith⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, by linarith⟩⟩
          rw [hF_yes, ih (k - 1) (ζ - I.profit i)]
          apply le_antisymm
          · apply Finset.le_inf
            intro S' hS'
            have hiS' : i ∉ S' := fun h ↦
              hi_not_fin (Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1 h)
            have hw : (I.totalWeight (insert i S') : WithTop ℤ) =
                (I.totalWeight S' : WithTop ℤ) + (I.weight i : WithTop ℤ) := by
              rw [I.totalWeight_insert hiS', add_comm]
              rfl
            dsimp only [Function.comp_apply]
            rw [hw]
            exact add_le_add_left (Finset.inf_le hS') _
          · let F' := rest.toFinset.powerset.filter fun S' ↦
              S'.card = k - 1 ∧ I.totalProfit S' = ζ - I.profit i
            change F'.inf ((fun S ↦ (I.totalWeight S : WithTop ℤ)) ∘ insert i) ≤
              F'.inf (fun S' ↦ (I.totalWeight S' : WithTop ℤ)) + (I.weight i : WithTop ℤ)
            rcases F'.eq_empty_or_nonempty with hempty | hne
            · simp [F', hempty]
            · obtain ⟨S', hS', hmin⟩ := Finset.exists_mem_eq_inf F' hne
                (fun S' ↦ (I.totalWeight S' : WithTop ℤ))
              rw [hmin]
              have hiS' : i ∉ S' := fun h ↦
                hi_not_fin (Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1 h)
              have hw : (I.totalWeight (insert i S') : WithTop ℤ) =
                  (I.totalWeight S' : WithTop ℤ) + (I.weight i : WithTop ℤ) := by
                rw [I.totalWeight_insert hiS', add_comm]
                rfl
              calc F'.inf ((fun S ↦ (I.totalWeight S : WithTop ℤ)) ∘ insert i)
                  ≤ ((fun S ↦ (I.totalWeight S : WithTop ℤ)) ∘ insert i) S' :=
                    Finset.inf_le hS'
                _ = (I.totalWeight S' : WithTop ℤ) + (I.weight i : WithTop ℤ) := hw
        · simp only [hk, ↓reduceIte]
          have hF_yes : F_yes = ∅ := by
            ext S'
            simp only [F_yes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hcard' _
            omega
          simp [hF_yes]

/-- Explicit item-by-item inner DP backtracking matching `innerDPList`
(Algorithm 6.1, `manuscript.tex:987`). -/
@[expose] def innerDPBacktrack (I : ColoredKnapsack n m) :
    List (Fin n) → ℕ → ℤ → Finset (Fin n)
  | [], _, _ => ∅
  | i :: rest, k, ζ =>
      if I.innerDPList rest k ζ = I.innerDPList (i :: rest) k ζ then
        I.innerDPBacktrack rest k ζ
      else
        insert i (I.innerDPBacktrack rest (k - 1) (ζ - I.profit i))

theorem innerDPBacktrack_spec (I : ColoredKnapsack n m) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (k : ℕ) (ζ : ℤ),
      I.innerDPList L k ζ < ⊤ →
      I.innerDPBacktrack L k ζ ⊆ L.toFinset ∧
        (I.innerDPBacktrack L k ζ).card = k ∧
        I.totalProfit (I.innerDPBacktrack L k ζ) = ζ ∧
        (I.totalWeight (I.innerDPBacktrack L k ζ) : WithTop ℤ) ≤ I.innerDPList L k ζ
  | [], _, k, ζ, hlt => by
      simp only [innerDPList] at hlt
      by_cases h : k = 0 ∧ ζ = 0
      · rcases h with ⟨rfl, rfl⟩
        simp [innerDPBacktrack, innerDPList]
      · simp [h] at hlt
  | i :: rest, hnodup, k, ζ, hlt => by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi_not_mem, hrest_nodup⟩
      have hi_not_fin : i ∉ rest.toFinset := by simpa using hi_not_mem
      have ih := I.innerDPBacktrack_spec rest hrest_nodup
      by_cases heq : I.innerDPList rest k ζ = I.innerDPList (i :: rest) k ζ
      · simp only [innerDPBacktrack, heq, ↓reduceIte]
        have hlt_rest : I.innerDPList rest k ζ < ⊤ := heq ▸ hlt
        obtain ⟨hsub, hcard, hprof, hw⟩ := ih k ζ hlt_rest
        refine ⟨Finset.Subset.trans hsub ?_, hcard, hprof, ?_⟩
        · simp
        · simpa [heq] using hw
      · simp only [innerDPBacktrack, heq, ↓reduceIte]
        have hmin_eq :
            I.innerDPList (i :: rest) k ζ =
              if 1 ≤ k then
                I.innerDPList rest (k - 1) (ζ - I.profit i) + (I.weight i : WithTop ℤ)
              else ⊤ := by
          rw [innerDPList] at heq ⊢
          rcases min_choice (I.innerDPList rest k ζ)
              (if 1 ≤ k then
                I.innerDPList rest (k - 1) (ζ - I.profit i) + (I.weight i : WithTop ℤ)
              else ⊤) with h1 | h2
          · exact absurd h1.symm heq
          · exact h2
        have hk : 1 ≤ k := by
          by_contra hk_not
          rw [hmin_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hk_not] at hlt
          exact lt_irrefl (⊤ : WithTop ℤ) hlt
        have hb_eq :
            I.innerDPList (i :: rest) k ζ =
              I.innerDPList rest (k - 1) (ζ - I.profit i) + (I.weight i : WithTop ℤ) := by
          simpa [hk] using hmin_eq
        have hlt_rest : I.innerDPList rest (k - 1) (ζ - I.profit i) < ⊤ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [hb_eq, htop] at hlt
          simp at hlt
        obtain ⟨hsub, hcard, hprof, hw⟩ := ih (k - 1) (ζ - I.profit i) hlt_rest
        have hiS : i ∉ I.innerDPBacktrack rest (k - 1) (ζ - I.profit i) :=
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
              (I.totalWeight (insert i (I.innerDPBacktrack rest (k - 1) (ζ - I.profit i))) :
                WithTop ℤ) =
                (I.totalWeight (I.innerDPBacktrack rest (k - 1) (ζ - I.profit i)) : WithTop ℤ) +
                  (I.weight i : WithTop ℤ) := by
            rw [I.totalWeight_insert hiS, add_comm]
            rfl
          rw [hw_ins, hb_eq]
          exact add_le_add_left hw _

/-- Inner DP table $h_c(k, \zeta)$ computed item-by-item over $\mathcal{I}_c$. -/
@[expose] def innerDPTable (c : Fin m) (k : ℕ) (ζ : ℤ) : WithTop ℤ :=
  I.innerDPList ((I.colorClass c).sort (· ≤ ·)) k ζ

theorem innerDPTable_def (c : Fin m) (k : ℕ) (ζ : ℤ) :
    I.innerDPTable c k ζ = I.innerDPList ((I.colorClass c).sort (· ≤ ·)) k ζ := by
  unfold innerDPTable; rfl

theorem innerDPTable_eq_innerDPExact (c : Fin m) (k : ℕ) (ζ : ℤ) :
    I.innerDPTable c k ζ = I.innerDPExact c k ζ := by
  rw [innerDPTable, I.innerDPList_eq_inf _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

/-- Attainable cardinality–profit pairs $\mathcal{S}_c = \{(k, \zeta) : h_c(k, \zeta) < +\infty\}$
for color $c \in \mathcal{C}$. -/
@[expose] def attainablePairs (c : Fin m) : Finset (ℕ × ℤ) :=
  (Finset.Iic (I.colorClass c).card ×ˢ Finset.Icc (-I.pAbs) I.pAbs).filter fun p ↦
    I.innerDPTable c p.1 p.2 < ⊤

theorem mem_attainablePairs_iff {c : Fin m} {k : ℕ} {ζ : ℤ} :
    (k, ζ) ∈ I.attainablePairs c ↔ k ≤ (I.colorClass c).card ∧ I.innerDPExact c k ζ < ⊤ := by
  simp only [attainablePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Finset.mem_Icc, innerDPTable_eq_innerDPExact]
  refine ⟨fun ⟨⟨hk, _⟩, hlt⟩ ↦ ⟨hk, hlt⟩, fun ⟨hk, hlt⟩ ↦ ?_⟩
  obtain ⟨S, _, _, hprof, _⟩ := I.exists_of_innerDPExact_lt_top hlt
  have hbounds := I.abs_totalProfit_le_pAbs S
  rw [hprof] at hbounds
  exact ⟨⟨hk, hbounds⟩, hlt⟩

theorem mem_attainablePairs_iff_exists {c : Fin m} {k : ℕ} {ζ : ℤ} :
    (k, ζ) ∈ I.attainablePairs c ↔
      ∃ S ⊆ I.colorClass c, S.card = k ∧ I.totalProfit S = ζ := by
  rw [mem_attainablePairs_iff, innerDPExact_lt_top_iff]
  exact ⟨fun h ↦ h.2, fun ⟨S, hsub, hcard, hprof⟩ ↦
    ⟨hcard ▸ Finset.card_le_card hsub, ⟨S, hsub, hcard, hprof⟩⟩⟩

theorem zero_zero_mem_attainablePairs (c : Fin m) : (0, 0) ∈ I.attainablePairs c :=
  I.mem_attainablePairs_iff_exists.mpr
    ⟨∅, Finset.empty_subset _, Finset.card_empty, I.totalProfit_empty⟩

/-! ### Outer Dynamic Program $g(c, t, d, z)$ and Proposition 6.1 -/

/-- Prefix of color indices $\{j \in \mathcal{C} : j < c\}$. -/
@[expose] def prefixColors (m c : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ j.val < c

private theorem prefixColors_zero (m : ℕ) : prefixColors m 0 = ∅ := by
  ext j
  simp [prefixColors]

private theorem prefixColors_succ {m c : ℕ} (hc : c < m) :
    prefixColors m (c + 1) = insert ⟨c, hc⟩ (prefixColors m c) := by
  ext j
  simp only [prefixColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private theorem notMem_prefixColors_self {m c : ℕ} (hc : c < m) :
    (⟨c, hc⟩ : Fin m) ∉ prefixColors m c := by
  simp [prefixColors]

private theorem prefixColors_self (m : ℕ) : prefixColors m m = Finset.univ := by
  ext j
  simp [prefixColors]

/-- Admissible tuples $(k_j, \zeta_j)_{j < c}$ realizing state $(c, t, d, z)$ in Eq. (6.2). -/
@[expose] def outerChoices (c : ℕ) (t d : ℕ) (z : ℤ) : Finset (Fin m → ℕ × ℤ) :=
  (Fintype.piFinset fun j : Fin m ↦
    if j.val < c then I.attainablePairs j else {(0, 0)}).filter fun f ↦
      (∑ j ∈ prefixColors m c, (f j).1) = t ∧
      (prefixColors m c).sup (fun j ↦ (f j).1) = d ∧
      (∑ j ∈ prefixColors m c, (f j).2) = z

/-- Exact outer DP objective $g(c, t, d, z)$. -/
@[expose] def outerDPExact (c : ℕ) (t d : ℕ) (z : ℤ) : WithTop ℤ :=
  (I.outerChoices c t d z).inf fun f ↦ ∑ j ∈ prefixColors m c, I.innerDPExact j (f j).1 (f j).2

/-- Recursive outer DP table over color stages $c \in \{0, \dots, m\}$
(Eq. (6.3), Algorithm 6.1). -/
@[expose] def outerDPTable (I : ColoredKnapsack n m) : ℕ → ℕ → ℕ → ℤ → WithTop ℤ
  | 0, t, d, z => if t = 0 ∧ d = 0 ∧ z = 0 then (0 : ℤ) else ⊤
  | c + 1, t, d, z =>
      if hc : c < m then
        (((Finset.Iic t ×ˢ Finset.Iic d) ×ˢ I.attainablePairs ⟨c, hc⟩).filter fun q ↦
          q.1.1 + q.2.1 = t ∧ max q.1.2 q.2.1 = d).inf fun q ↦
            I.outerDPTable c q.1.1 q.1.2 (z - q.2.2) + I.innerDPTable ⟨c, hc⟩ q.2.1 q.2.2
      else
        I.outerDPTable c t d z

theorem outerDPTable_zero (t d : ℕ) (z : ℤ) :
    I.outerDPTable 0 t d z = if t = 0 ∧ d = 0 ∧ z = 0 then (0 : WithTop ℤ) else ⊤ := by
  unfold outerDPTable; rfl

theorem outerDPTable_succ_of_not_lt {c : ℕ} (hc : ¬ c < m) (t d : ℕ) (z : ℤ) :
    I.outerDPTable (c + 1) t d z = I.outerDPTable c t d z := by
  simp [outerDPTable, hc]

/-- Forward transition inequality for `outerDPTable`. -/
theorem outerDPTable_succ_le_transition {c : ℕ} (hc : c < m) {t' d' k : ℕ} {z' ζ : ℤ}
    (hp : (k, ζ) ∈ I.attainablePairs ⟨c, hc⟩) :
    I.outerDPTable (c + 1) (t' + k) (max d' k) (z' + ζ) ≤
      I.outerDPTable c t' d' z' + I.innerDPTable ⟨c, hc⟩ k ζ := by
  simp only [outerDPTable, hc, ↓reduceDIte]
  have hmem : ((t', d'), (k, ζ)) ∈
      ((Finset.Iic (t' + k) ×ˢ Finset.Iic (max d' k)) ×ˢ I.attainablePairs ⟨c, hc⟩).filter
        fun q ↦ q.1.1 + q.2.1 = t' + k ∧ max q.1.2 q.2.1 = max d' k := by
    simp [hp]
  simpa using Finset.inf_le (f := fun q : (ℕ × ℕ) × (ℕ × ℤ) ↦
    I.outerDPTable c q.1.1 q.1.2 ((z' + ζ) - q.2.2) + I.innerDPTable ⟨c, hc⟩ q.2.1 q.2.2) hmem

/-- First part of Proposition 6.1: the recursive outer DP table
computes $g(c, t, d, z)$ as defined in Eq. (6.2) for every stage $c \le m$. -/
theorem outerDPTable_eq_outerDPExact (I : ColoredKnapsack n m) :
    ∀ {c : ℕ}, c ≤ m → ∀ (t d : ℕ) (z : ℤ), I.outerDPTable c t d z = I.outerDPExact c t d z
  | 0, _, t, d, z => by
      simp only [outerDPTable, outerDPExact, outerChoices, prefixColors_zero, Finset.sum_empty,
        Finset.sup_empty, Nat.bot_eq_zero, Nat.not_lt_zero, ↓reduceIte]
      by_cases h : t = 0 ∧ d = 0 ∧ z = 0
      · rcases h with ⟨rfl, rfl, rfl⟩
        have hset : ((Fintype.piFinset fun _ : Fin m ↦ ({(0, 0)} : Finset (ℕ × ℤ))).filter
            fun _ : Fin m → ℕ × ℤ ↦ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℤ) = 0) =
            {fun _ ↦ (0, 0)} := by
          ext f
          simp [funext_iff]
        rw [hset]
        simp
      · have hempty : ((Fintype.piFinset fun _ : Fin m ↦ ({(0, 0)} : Finset (ℕ × ℤ))).filter
            fun _ ↦ 0 = t ∧ 0 = d ∧ 0 = z) = ∅ := by
          ext f
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h1 h2 h3
          exact h ⟨h1.symm, h2.symm, h3.symm⟩
        rw [hempty]
        simp [h]
  | c + 1, hc_le, t, d, z => by
      have hc : c < m := Nat.lt_of_succ_le hc_le
      have ih := I.outerDPTable_eq_outerDPExact (Nat.le_of_lt hc)
      let cFin : Fin m := ⟨c, hc⟩
      apply le_antisymm
      · simp only [outerDPExact]
        apply Finset.le_inf
        intro f hf
        simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter] at hf
        rcases hf with ⟨hf_pi, ht_sum, hd_sup, hz_sum⟩
        let k := (f cFin).1
        let ζ := (f cFin).2
        let t' := ∑ j ∈ prefixColors m c, (f j).1
        let d' := (prefixColors m c).sup (fun j ↦ (f j).1)
        let z' := ∑ j ∈ prefixColors m c, (f j).2
        have hp_c : (k, ζ) ∈ I.attainablePairs cFin := by simpa [cFin] using hf_pi cFin
        have ht_eq : t' + k = t := by
          rw [← ht_sum, prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc),
            add_comm]
        have hd_eq : max d' k = d := by
          rw [← hd_sup, prefixColors_succ hc, Finset.sup_insert, max_comm]
        have hz_eq : z' + ζ = z := by
          rw [← hz_sum, prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc),
            add_comm]
        let f' : Fin m → ℕ × ℤ := fun j ↦ if j.val < c then f j else (0, 0)
        have hf'_mem : f' ∈ I.outerChoices c t' d' z' := by
          simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter]
          refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
          · dsimp only [f']
            split_ifs with hj
            · have := hf_pi j
              have hj' : j.val < c + 1 := Nat.lt_succ_of_lt hj
              simpa [hj, hj'] using this
            · simp
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [f', (Finset.mem_filter.mp hj).2]
          · refine Finset.sup_congr rfl fun j hj ↦ ?_
            simp [f', (Finset.mem_filter.mp hj).2]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [f', (Finset.mem_filter.mp hj).2]
        have hstep :=
          I.outerDPTable_succ_le_transition hc (t' := t') (d' := d') (z' := z') hp_c
        rw [ht_eq, hd_eq, hz_eq] at hstep
        refine le_trans hstep ?_
        rw [ih t' d' z']
        have hle_prev : I.outerDPExact c t' d' z' ≤
            ∑ j ∈ prefixColors m c, I.innerDPExact j (f' j).1 (f' j).2 :=
          Finset.inf_le hf'_mem
        have hsum_prev : (∑ j ∈ prefixColors m c, I.innerDPExact j (f' j).1 (f' j).2) =
            ∑ j ∈ prefixColors m c, I.innerDPExact j (f j).1 (f j).2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [f', (Finset.mem_filter.mp hj).2]
        rw [hsum_prev] at hle_prev
        calc I.outerDPExact c t' d' z' + I.innerDPTable cFin k ζ
            ≤ (∑ j ∈ prefixColors m c, I.innerDPExact j (f j).1 (f j).2) +
                I.innerDPExact cFin k ζ := by
              rw [I.innerDPTable_eq_innerDPExact]
              exact add_le_add_left hle_prev (I.innerDPExact cFin k ζ)
          _ = ∑ j ∈ prefixColors m (c + 1), I.innerDPExact j (f j).1 (f j).2 := by
              rw [prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc), add_comm]
      · simp only [outerDPTable, hc, ↓reduceDIte]
        apply Finset.le_inf
        rintro ⟨⟨t', d'⟩, ⟨k, ζ⟩⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hq
        rcases hq with ⟨⟨⟨_, _⟩, hp_c⟩, ht_eq, hd_eq⟩
        rw [ih t' d' (z - ζ), I.innerDPTable_eq_innerDPExact]
        rcases eq_top_or_lt_top (I.outerDPExact c t' d' (z - ζ)) with htop | hlt
        · simp [htop]
        · obtain ⟨f', hf'_mem, hf'_val⟩ := withTop_exists_eq_inf hlt
          simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter] at hf'_mem
          rcases hf'_mem with ⟨hf'_pi, ht'_sum, hd'_sup, hz'_sum⟩
          let f : Fin m → ℕ × ℤ := fun j ↦ if j = cFin then (k, ζ) else f' j
          have hf_mem : f ∈ I.outerChoices (c + 1) t d z := by
            simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter]
            refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
            · dsimp only [f]
              by_cases hjc : j = cFin
              · subst hjc
                simp [cFin, hp_c]
              · have hne : j.val ≠ c := fun h ↦ hjc (Fin.ext h)
                have hiff : j.val < c + 1 ↔ j.val < c := by omega
                simpa [hjc, hiff] using hf'_pi j
            · rw [prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc)]
              have hrest : (∑ j ∈ prefixColors m c, (f j).1) = t' := by
                rw [← ht'_sum]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ cFin := by
                  rintro rfl
                  exact notMem_prefixColors_self hc hj
                simp [f, hne]
              have hc_val : (f ⟨c, hc⟩).1 = k := by simp [f, cFin]
              rw [hc_val, hrest, add_comm, ht_eq]
            · rw [prefixColors_succ hc, Finset.sup_insert]
              have hrest : (prefixColors m c).sup (fun j ↦ (f j).1) = d' := by
                rw [← hd'_sup]
                refine Finset.sup_congr rfl fun j hj ↦ ?_
                have hne : j ≠ cFin := by
                  rintro rfl
                  exact notMem_prefixColors_self hc hj
                simp [f, hne]
              have hc_val : (f ⟨c, hc⟩).1 = k := by simp [f, cFin]
              change max (f ⟨c, hc⟩).1 ((prefixColors m c).sup (fun j ↦ (f j).1)) = d
              rw [hc_val, hrest, max_comm, hd_eq]
            · rw [prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc)]
              have hrest : (∑ j ∈ prefixColors m c, (f j).2) = z - ζ := by
                rw [← hz'_sum]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ cFin := by
                  rintro rfl
                  exact notMem_prefixColors_self hc hj
                simp [f, hne]
              have hc_val : (f ⟨c, hc⟩).2 = ζ := by simp [f, cFin]
              rw [hc_val, hrest, add_sub_cancel]
          have hobj : ∑ j ∈ prefixColors m (c + 1), I.innerDPExact j (f j).1 (f j).2 =
              I.outerDPExact c t' d' (z - ζ) + I.innerDPExact cFin k ζ := by
            rw [prefixColors_succ hc, Finset.sum_insert (notMem_prefixColors_self hc)]
            have hrest : (∑ j ∈ prefixColors m c, I.innerDPExact j (f j).1 (f j).2) =
                I.outerDPExact c t' d' (z - ζ) := by
              rw [outerDPExact, hf'_val]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ cFin := by
                rintro rfl
                exact notMem_prefixColors_self hc hj
              simp [f, hne]
            have hc_val : f ⟨c, hc⟩ = (k, ζ) := by simp [f, cFin]
            rw [hc_val, hrest, add_comm]
          rw [← hobj]
          exact Finset.inf_le hf_mem

/-- Explicit outer DP backtracking matching `outerDPTable`
(Algorithm 6.1, `manuscript.tex:987`). -/
@[expose] def outerDPBacktrack (I : ColoredKnapsack n m) : ℕ → ℕ → ℕ → ℤ → Finset (Fin n)
  | 0, _, _, _ => ∅
  | c + 1, t, d, z =>
      if hc : c < m then
        let cands : List (ℕ × ℕ × ℕ × ℤ) :=
          (List.range (t + 1)).flatMap fun t' ↦
            (List.range (d + 1)).flatMap fun d' ↦
              (List.range ((I.colorClass ⟨c, hc⟩).card + 1)).flatMap fun k ↦
                ((List.range (2 * I.pAbs.toNat + 1)).map
                    fun r : ℕ ↦ (r : ℤ) - I.pAbs).map fun ζ ↦ (t', d', k, ζ)
        match cands.find? fun q ↦
            let (t', d', k, ζ) := q
            decide (t' + k = t ∧ max d' k = d ∧
              I.innerDPTable ⟨c, hc⟩ k ζ < ⊤ ∧
              I.outerDPTable c t' d' (z - ζ) + I.innerDPTable ⟨c, hc⟩ k ζ =
                I.outerDPTable (c + 1) t d z) with
        | some (t', d', k, ζ) =>
            I.outerDPBacktrack c t' d' (z - ζ) ∪
              I.innerDPBacktrack ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k ζ
        | none => ∅
      else
        I.outerDPBacktrack c t d z

theorem outerDPBacktrack_spec (I : ColoredKnapsack n m) :
    ∀ {c : ℕ}, c ≤ m → ∀ (t d : ℕ) (z : ℤ),
      I.outerDPTable c t d z < ⊤ →
      (∀ i ∈ I.outerDPBacktrack c t d z, (I.color i).val < c) ∧
        (I.outerDPBacktrack c t d z).card = t ∧
        I.maxColorCount (I.outerDPBacktrack c t d z) = d ∧
        I.totalProfit (I.outerDPBacktrack c t d z) = z ∧
        (I.totalWeight (I.outerDPBacktrack c t d z) : WithTop ℤ) ≤ I.outerDPTable c t d z
  | 0, _, t, d, z, hlt => by
      simp only [outerDPTable] at hlt
      by_cases h : t = 0 ∧ d = 0 ∧ z = 0
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp [outerDPBacktrack, outerDPTable]
      · simp [h] at hlt
  | c + 1, hc_le, t, d, z, hlt => by
      have hc : c < m := Nat.lt_of_succ_le hc_le
      have ih := I.outerDPBacktrack_spec (Nat.le_of_lt hc)
      let cands : List (ℕ × ℕ × ℕ × ℤ) :=
        (List.range (t + 1)).flatMap fun t' ↦
          (List.range (d + 1)).flatMap fun d' ↦
            (List.range ((I.colorClass ⟨c, hc⟩).card + 1)).flatMap fun k ↦
              ((List.range (2 * I.pAbs.toNat + 1)).map
                  fun r : ℕ ↦ (r : ℤ) - I.pAbs).map fun ζ ↦ (t', d', k, ζ)
      let pred : ℕ × ℕ × ℕ × ℤ → Bool := fun q ↦
        let (t', d', k, ζ) := q
        decide (t' + k = t ∧ max d' k = d ∧
          I.innerDPTable ⟨c, hc⟩ k ζ < ⊤ ∧
          I.outerDPTable c t' d' (z - ζ) + I.innerDPTable ⟨c, hc⟩ k ζ =
            I.outerDPTable (c + 1) t d z)
      have htable_lt :
          (((Finset.Iic t ×ˢ Finset.Iic d) ×ˢ I.attainablePairs ⟨c, hc⟩).filter
            fun q ↦ q.1.1 + q.2.1 = t ∧ max q.1.2 q.2.1 = d).inf
            (fun q ↦ I.outerDPTable c q.1.1 q.1.2 (z - q.2.2) +
              I.innerDPTable ⟨c, hc⟩ q.2.1 q.2.2) < ⊤ := by
        simpa [outerDPTable, hc] using hlt
      obtain ⟨⟨⟨t', d'⟩, ⟨k, ζ⟩⟩, hq_mem, hq_eq⟩ := withTop_exists_eq_inf htable_lt
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
        attainablePairs, Finset.mem_Icc] at hq_mem
      rcases hq_mem with ⟨⟨⟨ht', hd'⟩, ⟨⟨hk, hζ_lo, hζ_hi⟩, hinner_lt⟩⟩, ht_eq, hd_eq⟩
      have hpAbs_coe : (I.pAbs.toNat : ℤ) = I.pAbs := Int.toNat_of_nonneg I.pAbs_nonneg
      let r : ℕ := (ζ + I.pAbs).toNat
      have hr_coe : (r : ℤ) = ζ + I.pAbs := Int.toNat_of_nonneg (by omega)
      have hr_lt : r < 2 * I.pAbs.toNat + 1 := by omega
      have hcands_mem : (t', d', k, ζ) ∈ cands := by
        simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨t', Nat.lt_succ_of_le ht', d', Nat.lt_succ_of_le hd',
          k, Nat.lt_succ_of_le hk, ζ, ⟨r, hr_lt, by omega⟩, rfl⟩
      have hpred_mem : pred (t', d', k, ζ) = true := by
        simp only [pred, decide_eq_true_eq]
        refine ⟨ht_eq, hd_eq, hinner_lt, ?_⟩
        rw [← hq_eq]
        simp [outerDPTable, hc]
      simp only [outerDPBacktrack, hc, ↓reduceDIte]
      change (match cands.find? pred with
        | some (t', d', k, ζ) =>
            I.outerDPBacktrack c t' d' (z - ζ) ∪
              I.innerDPBacktrack ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k ζ
        | none => ∅) |> fun S ↦
          (∀ i ∈ S, (I.color i).val < c + 1) ∧ S.card = t ∧ I.maxColorCount S = d ∧
            I.totalProfit S = z ∧ (I.totalWeight S : WithTop ℤ) ≤ I.outerDPTable (c + 1) t d z
      cases hfind : cands.find? pred with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind (t', d', k, ζ) hcands_mem
          exact hnone hpred_mem
      | some q =>
          rcases q with ⟨t0, d0, k0, ζ0⟩
          have hq_pred := List.find?_some hfind
          simp only [pred, decide_eq_true_eq] at hq_pred
          rcases hq_pred with ⟨ht_eq0, hd_eq0, hinner_lt0, hsum_eq0⟩
          have houter_lt0 : I.outerDPTable c t0 d0 (z - ζ0) < ⊤ := by
            by_contra htop
            rw [not_lt, top_le_iff] at htop
            rw [htop] at hsum_eq0
            simp only [WithTop.top_add] at hsum_eq0
            rw [← hsum_eq0] at hlt
            exact lt_irrefl (⊤ : WithTop ℤ) hlt
          obtain ⟨hcol_prev, hcard_prev, hmax_prev, hprof_prev, hw_prev⟩ :=
            ih t0 d0 (z - ζ0) houter_lt0
          obtain ⟨hsub_cur, hcard_cur, hprof_cur, hw_cur⟩ :=
            I.innerDPBacktrack_spec ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·))
              (Finset.sort_nodup _ _) k0 ζ0 hinner_lt0
          rw [Finset.sort_toFinset] at hsub_cur
          let S_prev := I.outerDPBacktrack c t0 d0 (z - ζ0)
          let S_cur := I.innerDPBacktrack ((I.colorClass ⟨c, hc⟩).sort (· ≤ ·)) k0 ζ0
          change (∀ i ∈ S_prev ∪ S_cur, (I.color i).val < c + 1) ∧
            (S_prev ∪ S_cur).card = t ∧ I.maxColorCount (S_prev ∪ S_cur) = d ∧
            I.totalProfit (S_prev ∪ S_cur) = z ∧
            (I.totalWeight (S_prev ∪ S_cur) : WithTop ℤ) ≤ I.outerDPTable (c + 1) t d z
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

/-- Feasible terminal states $(t, d, z)$ at stage $m$ in Algorithm 6.1. -/
@[expose] def secondDPTerminalStates : Finset (ℕ × ℕ × ℤ) :=
  (Finset.Iic n ×ˢ (Finset.Iic n ×ˢ Finset.Icc (-I.pAbs) I.pAbs)).filter fun s ↦
    2 * s.2.1 ≤ s.1 + 1 ∧ I.outerDPTable m s.1 s.2.1 s.2.2 ≤ (I.capacity : WithTop ℤ)

theorem zero_mem_secondDPTerminalStates : (0, 0, 0) ∈ I.secondDPTerminalStates := by
  simp only [secondDPTerminalStates, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Finset.mem_Icc, Nat.zero_le, true_and, I.outerDPTable_eq_outerDPExact le_rfl]
  refine ⟨⟨neg_nonpos.mpr I.pAbs_nonneg, I.pAbs_nonneg⟩, by omega, ?_⟩
  have hf0 : (fun _ : Fin m ↦ (0, 0)) ∈ I.outerChoices m 0 0 0 := by
    simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter, Finset.sum_const_zero,
      and_true]
    refine ⟨fun j ↦ ?_, trivial, le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)⟩
    split_ifs
    · exact I.zero_zero_mem_attainablePairs j
    · simp
  have hle0 : I.outerDPExact m 0 0 0 ≤ (0 : ℤ) := by
    calc I.outerDPExact m 0 0 0
        ≤ ∑ j ∈ prefixColors m m, I.innerDPExact j 0 0 := Finset.inf_le hf0
      _ = (0 : ℤ) := by simp [I.innerDPExact_zero_zero]
  exact le_trans hle0 (WithTop.coe_le_coe.mpr (le_of_lt I.capacity_pos))

theorem secondDPTerminalStates_nonempty : I.secondDPTerminalStates.Nonempty :=
  ⟨(0, 0, 0), I.zero_mem_secondDPTerminalStates⟩

/-- Optimal profit value $z^\star$ returned by Algorithm 6.1. -/
@[expose] def secondDPOpt : ℤ :=
  (I.secondDPTerminalStates.image fun s ↦ s.2.2).max'
    (I.secondDPTerminalStates_nonempty.image _)

theorem secondDPOpt_def :
    I.secondDPOpt =
      (I.secondDPTerminalStates.image fun s ↦ s.2.2).max'
        (I.secondDPTerminalStates_nonempty.image _) := rfl

/-- Any terminal state $(t, d, z)$ at stage $m$ with finite outer DP weight $w$ is realized by a
subset $S \subseteq \mathcal{I}$ with $|S| = t$, $d(S) = d$, $p(S) = z$, and $w(S) \le w$. -/
theorem exists_subset_of_outerDPTable_le {t d : ℕ} {z w : ℤ}
    (h : I.outerDPTable m t d z ≤ (w : WithTop ℤ)) :
    ∃ S : Finset (Fin n), S.card = t ∧ I.maxColorCount S = d ∧
      I.totalProfit S = z ∧ I.totalWeight S ≤ w := by
  rw [I.outerDPTable_eq_outerDPExact le_rfl] at h
  have hlt : I.outerDPExact m t d z < ⊤ := lt_of_le_of_lt h (WithTop.coe_lt_top w)
  obtain ⟨f, hf_mem, hf_val⟩ := withTop_exists_eq_inf hlt
  simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter, prefixColors_self] at hf_mem
  rcases hf_mem with ⟨hf_pi, ht_sum, hd_sup, hz_sum⟩
  have hhex : ∀ j : Fin m, ∃ S_j ⊆ I.colorClass j,
      S_j.card = (f j).1 ∧ I.totalProfit S_j = (f j).2 ∧
        (I.totalWeight S_j : WithTop ℤ) = I.innerDPExact j (f j).1 (f j).2 := by
    intro j
    have hpj : (f j).1 ≤ (I.colorClass j).card ∧ I.innerDPExact j (f j).1 (f j).2 < ⊤ := by
      rw [← mem_attainablePairs_iff]
      simpa [j.isLt] using hf_pi j
    exact I.exists_of_innerDPExact_lt_top hpj.2
  choose S_j hS_sub hS_card hS_prof hS_w using hhex
  let S : Finset (Fin n) := Finset.univ.biUnion S_j
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) S_j := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hc₁ := I.mem_colorClass_iff.mp (hS_sub j₁ hi₁)
    have hc₂ := I.mem_colorClass_iff.mp (hS_sub j₂ hi₂)
    exact hne (hc₁.symm.trans hc₂)
  have hinter : ∀ j : Fin m, S ∩ I.colorClass j = S_j j := by
    intro j
    ext i
    simp only [S, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_colorClass_iff]
    refine ⟨fun ⟨⟨j', hi'⟩, hc⟩ ↦ ?_,
      fun hi ↦ ⟨⟨j, hi⟩, I.mem_colorClass_iff.mp (hS_sub j hi)⟩⟩
    have hjj : j' = j := (I.mem_colorClass_iff.mp (hS_sub j' hi')).symm.trans hc
    rwa [← hjj]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    simp only [hS_card, ht_sum]
  · rw [maxColorCount_def]
    have hcc : ∀ j : Fin m, I.colorCount S j = (f j).1 := fun j ↦ by
      rw [colorCount_def, hinter j, hS_card j]
    simp only [hcc, hd_sup]
  · rw [totalProfit_def, Finset.sum_biUnion hdisj]
    simp only [← totalProfit_def, hS_prof, hz_sum]
  · have hw_coe : (I.totalWeight S : WithTop ℤ) ≤ (w : WithTop ℤ) := by
      have hw_eq : (I.totalWeight S : WithTop ℤ) =
          ∑ j : Fin m, I.innerDPExact j (f j).1 (f j).2 := by
        rw [totalWeight_def, Finset.sum_biUnion hdisj, withTop_coe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← totalWeight_def, hS_w j]
      rw [prefixColors_self] at hf_val
      rw [outerDPExact, prefixColors_self] at h
      rw [hw_eq, ← hf_val]
      exact h
    exact WithTop.coe_le_coe.mp hw_coe

/-- Second part of Proposition 6.1: Algorithm 6.1 recovers the
exact optimal value $\mathrm{OPT}$. -/
theorem secondDP_opt_eq : I.secondDPOpt = I.opt := by
  apply le_antisymm
  · obtain ⟨s, hs_mem, hs_eq⟩ := Finset.mem_image.mp
      ((I.secondDPTerminalStates.image fun s ↦ s.2.2).max'_mem
        (I.secondDPTerminalStates_nonempty.image _))
    rw [secondDPOpt, ← hs_eq]
    simp only [secondDPTerminalStates, Finset.mem_filter] at hs_mem
    obtain ⟨S, hcard, hmax, hprof, hw⟩ := I.exists_subset_of_outerDPTable_le hs_mem.2.2
    rw [← hprof]
    refine I.totalProfit_le_opt ⟨hw, ?_⟩
    rw [isColorFeasible_iff, hmax, hcard]
    exact hs_mem.2.1
  · obtain ⟨S, hfeas, hopt⟩ := I.exists_isOptimal
    let f : Fin m → ℕ × ℤ := fun j ↦ (I.colorCount S j, I.totalProfit (S ∩ I.colorClass j))
    have hf_mem : f ∈ I.outerChoices m S.card (I.maxColorCount S) I.opt := by
      simp only [outerChoices, Fintype.mem_piFinset, Finset.mem_filter, prefixColors_self]
      refine ⟨fun j ↦ ?_, I.sum_colorCount S, rfl, ?_⟩
      · simp only [j.isLt, ↓reduceIte]
        exact I.mem_attainablePairs_iff_exists.mpr
          ⟨S ∩ I.colorClass j, Finset.inter_subset_right, rfl, rfl⟩
      · rw [← hopt, totalProfit_def]
        conv_rhs => rw [← I.biUnion_inter_colorClass S]
        rw [Finset.sum_biUnion (I.pairwiseDisjoint_inter_colorClass S)]
        rfl
    have houter_le : I.outerDPTable m S.card (I.maxColorCount S) I.opt ≤
        (I.capacity : WithTop ℤ) := by
      rw [I.outerDPTable_eq_outerDPExact le_rfl]
      calc I.outerDPExact m S.card (I.maxColorCount S) I.opt
          ≤ ∑ j : Fin m, I.innerDPExact j (f j).1 (f j).2 := by
            have hinf := Finset.inf_le (f := fun g : Fin m → ℕ × ℤ ↦
              ∑ j ∈ prefixColors m m, I.innerDPExact j (g j).1 (g j).2) hf_mem
            simpa [outerDPExact, prefixColors_self] using hinf
        _ ≤ ∑ j : Fin m, (I.totalWeight (S ∩ I.colorClass j) : WithTop ℤ) :=
            Finset.sum_le_sum fun j _ ↦
              I.innerDPExact_le_of_mem Finset.inter_subset_right rfl rfl
        _ = (I.totalWeight S : WithTop ℤ) := by
            rw [totalWeight_def]
            conv_rhs => rw [← I.biUnion_inter_colorClass S]
            rw [Finset.sum_biUnion (I.pairwiseDisjoint_inter_colorClass S), withTop_coe_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [totalWeight_def]
        _ ≤ (I.capacity : WithTop ℤ) := WithTop.coe_le_coe.mpr hfeas.1
    have hterm : (S.card, I.maxColorCount S, I.opt) ∈ I.secondDPTerminalStates := by
      simp only [secondDPTerminalStates, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
        Finset.mem_Icc]
      have hcard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hmax_le : I.maxColorCount S ≤ n :=
        le_trans (Finset.sup_le fun c _ ↦ I.colorCount_le_card S c) hcard_le
      have hprof_bounds := I.abs_totalProfit_le_pAbs S
      rw [hopt] at hprof_bounds
      exact ⟨⟨hcard_le, hmax_le, hprof_bounds⟩, hfeas.2, houter_le⟩
    have hmem_img : I.opt ∈ I.secondDPTerminalStates.image (fun s ↦ s.2.2) :=
      Finset.mem_image.mpr ⟨_, hterm, rfl⟩
    rw [secondDPOpt]
    exact Finset.le_max' _ _ hmem_img

theorem exists_feasible_eq_secondDPOpt :
    (I.feasibleSubsets.filter fun S ↦ I.totalProfit S = I.secondDPOpt).Nonempty := by
  rw [I.secondDP_opt_eq]
  obtain ⟨S, hfeas, hopt⟩ := I.exists_isOptimal
  exact ⟨S, Finset.mem_filter.mpr ⟨I.mem_feasibleSubsets_iff.mpr hfeas, hopt⟩⟩

/-- Optimal subset $S^\star$ recovered by outer and inner backtracking from the terminal states
of Algorithm 6.1 (`manuscript.tex:985-988`). -/
@[expose] def secondDPSolution : Finset (Fin n) :=
  let cands : List (ℕ × ℕ) :=
    (List.range (n + 1)).flatMap fun t ↦
      (List.range (n + 1)).map fun d ↦ (t, d)
  match cands.find? fun td ↦
      decide (2 * td.2 ≤ td.1 + 1 ∧
        I.outerDPTable m td.1 td.2 I.secondDPOpt ≤ (I.capacity : WithTop ℤ)) with
  | some (t, d) => I.outerDPBacktrack m t d I.secondDPOpt
  | none => ∅

theorem secondDPSolution_def :
    I.secondDPSolution =
      (let cands : List (ℕ × ℕ) :=
        (List.range (n + 1)).flatMap fun t ↦
          (List.range (n + 1)).map fun d ↦ (t, d)
      match cands.find? fun td ↦
          decide (2 * td.2 ≤ td.1 + 1 ∧
            I.outerDPTable m td.1 td.2 I.secondDPOpt ≤ (I.capacity : WithTop ℤ)) with
      | some (t, d) => I.outerDPBacktrack m t d I.secondDPOpt
      | none => ∅) := rfl

theorem secondDP_isOptimal : I.IsOptimal I.secondDPSolution := by
  obtain ⟨s, hs_mem, hs_eq⟩ := Finset.mem_image.mp
    ((I.secondDPTerminalStates.image fun s ↦ s.2.2).max'_mem
      (I.secondDPTerminalStates_nonempty.image _))
  have hs_opt : s.2.2 = I.secondDPOpt := hs_eq
  simp only [secondDPTerminalStates, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Finset.mem_Icc] at hs_mem
  rcases hs_mem with ⟨⟨ht_le, hd_le, _⟩, hcol_feas, houter_le⟩
  rw [hs_opt] at houter_le
  let cands : List (ℕ × ℕ) :=
    (List.range (n + 1)).flatMap fun t ↦
      (List.range (n + 1)).map fun d ↦ (t, d)
  let pred : ℕ × ℕ → Bool := fun td ↦
    decide (2 * td.2 ≤ td.1 + 1 ∧
      I.outerDPTable m td.1 td.2 I.secondDPOpt ≤ (I.capacity : WithTop ℤ))
  have hcands_mem : (s.1, s.2.1) ∈ cands := by
    simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s.1, Nat.lt_succ_of_le ht_le, s.2.1, Nat.lt_succ_of_le hd_le, rfl⟩
  have hpred_mem : pred (s.1, s.2.1) = true := by
    simp only [pred, decide_eq_true_eq]
    exact ⟨hcol_feas, houter_le⟩
  change I.IsOptimal (match cands.find? pred with
    | some (t, d) => I.outerDPBacktrack m t d I.secondDPOpt
    | none => ∅)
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
      have hlt : I.outerDPTable m t d I.secondDPOpt < ⊤ :=
        lt_of_le_of_lt houter_td (WithTop.coe_lt_top I.capacity)
      obtain ⟨_, hcard, hmax, hprof, hw⟩ :=
        I.outerDPBacktrack_spec (le_refl m) t d I.secondDPOpt hlt
      have hw_le : I.totalWeight (I.outerDPBacktrack m t d I.secondDPOpt) ≤ I.capacity :=
        WithTop.coe_le_coe.mp (le_trans hw houter_td)
      refine ⟨⟨hw_le, ?_⟩, hprof.trans I.secondDP_opt_eq⟩
      rw [isColorFeasible_iff, hcard, hmax]
      exact hcol_td

end ColoredKnapsack

end Papers.arxiv_2609_17713
