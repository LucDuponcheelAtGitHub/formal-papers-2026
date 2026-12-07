module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratibha Bhandari, Soumyendu Raha,
   "Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow",
   arXiv:2609.38988v1, https://arxiv.org/abs/2609.38988v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjusted Rand Index (Section 5)

Formalization under standard Lean axioms of the Adjusted Rand Index (ARI) clustering agreement
metric from Section 5 (`main.tex`, lines 573--578) of *Community Detection using the Edge Laplacian
Dynamics vis-a-vis Ricci Flow* (`arXiv:2609.38988v1`).

## Main declarations

- `contingencyCount`, `clusterSize`, `sumChoosePairs`, `sumPairwiseCross`, `adjustedRandIndex`,
  `adjustedRandIndex_comm`, `adjustedRandIndex_eq_one_of_rel`, `adjustedRandIndex_self`,
  `adjustedRandIndex_finFour_witness` (in `Papers.arxiv_2609_38988`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_38988

section AdjustedRandIndex

/-- Contingency table count `n_{ij}` of vertices in cluster `i` under `y₁` and `j` under
`y₂`. -/
def contingencyCount {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) (i : α) (j : β) : ℕ :=
  (Finset.univ.filter fun v ↦ y₁ v = i ∧ y₂ v = j).card

/-- Definitional equation for `contingencyCount`. -/
theorem contingencyCount_def {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) (i : α) (j : β) :
    contingencyCount y₁ y₂ i j =
      (Finset.univ.filter fun v ↦ y₁ v = i ∧ y₂ v = j).card := by
  rw [contingencyCount]

/-- Evaluation lemma for `contingencyCount`. -/
@[simp, grind =] theorem contingencyCount_apply {V α β : Type*} [Fintype V] [DecidableEq α]
    [DecidableEq β] (y₁ : V → α) (y₂ : V → β) (i : α) (j : β) :
    contingencyCount y₁ y₂ i j =
      (Finset.univ.filter fun v ↦ y₁ v = i ∧ y₂ v = j).card := by
  rw [contingencyCount_def]

/-- Symmetry of `contingencyCount`. -/
theorem contingencyCount_comm {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) (i : α) (j : β) :
    contingencyCount y₁ y₂ i j = contingencyCount y₂ y₁ j i := by
  simp only [contingencyCount_apply, and_comm]

/-- Cluster size `a_i` of label `i` under `y : V → α`. -/
def clusterSize {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) (i : α) : ℕ :=
  (Finset.univ.filter fun v ↦ y v = i).card

/-- Definitional equation for `clusterSize`. -/
theorem clusterSize_def {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) (i : α) :
    clusterSize y i = (Finset.univ.filter fun v ↦ y v = i).card := by rw [clusterSize]

/-- Evaluation lemma for `clusterSize`. -/
@[simp, grind =] theorem clusterSize_apply {V α : Type*} [Fintype V] [DecidableEq α]
    (y : V → α) (i : α) : clusterSize y i = (Finset.univ.filter fun v ↦ y v = i).card := by
  rw [clusterSize_def]

/-- Row-marginal identity `a_i = ∑_j n_{ij}`. -/
theorem sum_contingencyCount_right {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) (i : α) :
    ∑ j ∈ Finset.univ.image y₂, contingencyCount y₁ y₂ i j = clusterSize y₁ i := by
  rw [clusterSize_apply, Finset.card_eq_sum_card_fiberwise (f := y₂) (t := Finset.univ.image y₂)
    fun v _ ↦ Finset.mem_image_of_mem y₂ (Finset.mem_univ v)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [contingencyCount_apply, Finset.filter_filter]

/-- Column-marginal identity `b_j = ∑_i n_{ij}`. -/
theorem sum_contingencyCount_left {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) (j : β) :
    ∑ i ∈ Finset.univ.image y₁, contingencyCount y₁ y₂ i j = clusterSize y₂ j := by
  simp_rw [contingencyCount_comm y₁ y₂ _ j]; exact sum_contingencyCount_right y₂ y₁ j

/-- The sum of all cluster sizes equals `Fintype.card V`. -/
theorem sum_clusterSize {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) :
    ∑ i ∈ Finset.univ.image y, clusterSize y i = Fintype.card V := by
  simp_rw [clusterSize_apply]
  rw [← Finset.card_eq_sum_card_fiberwise
    fun v _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ v), Finset.card_univ]

/-- Total number of intra-cluster vertex pairs `∑_i \binom{a_i}{2}`. -/
def sumChoosePairs {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) : ℕ :=
  ∑ i ∈ Finset.univ.image y, Nat.choose (clusterSize y i) 2

/-- Definitional equation for `sumChoosePairs`. -/
theorem sumChoosePairs_def {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) :
    sumChoosePairs y = ∑ i ∈ Finset.univ.image y, Nat.choose (clusterSize y i) 2 := by
  rw [sumChoosePairs]

private lemma sum_choose_two_le_choose_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, Nat.choose (f i) 2 ≤ Nat.choose (∑ i ∈ s, f i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (add_le_add (le_refl _) ih).trans ?_
      have hadd : ∀ m n : ℕ, Nat.choose m 2 + Nat.choose n 2 ≤ Nat.choose (m + n) 2 := by
        intro m n; simp only [Nat.choose_two_right]
        have h1 : m * (m - 1) + n * (n - 1) ≤ (m + n) * (m + n - 1) := by
          rcases m with _ | m
          · simp
          · rcases n with _ | n
            · simp
            · rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by ring]
              simp only [Nat.add_sub_cancel]; nlinarith
        omega
      exact hadd (f a) (∑ i ∈ s, f i)

/-- The sum of within-cluster pairs never exceeds `\binom{n}{2}`. -/
theorem sumChoosePairs_le_total {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α) :
    sumChoosePairs y ≤ Nat.choose (Fintype.card V) 2 := by
  rw [sumChoosePairs_def, ← sum_clusterSize y]; exact sum_choose_two_le_choose_sum _ _

/-- Contingency cross-pair sum `∑_{i, j} \binom{n_{ij}}{2}`. -/
def sumPairwiseCross {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) : ℕ :=
  ∑ i ∈ Finset.univ.image y₁, ∑ j ∈ Finset.univ.image y₂,
    Nat.choose (contingencyCount y₁ y₂ i j) 2

/-- Definitional equation for `sumPairwiseCross`. -/
theorem sumPairwiseCross_def {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) :
    sumPairwiseCross y₁ y₂ = ∑ i ∈ Finset.univ.image y₁, ∑ j ∈ Finset.univ.image y₂,
      Nat.choose (contingencyCount y₁ y₂ i j) 2 := by rw [sumPairwiseCross]

/-- Symmetry of `sumPairwiseCross`. -/
theorem sumPairwiseCross_comm {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) :
    sumPairwiseCross y₁ y₂ = sumPairwiseCross y₂ y₁ := by
  rw [sumPairwiseCross_def, sumPairwiseCross_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [contingencyCount_comm]

private lemma sumPairwiseCross_eq_left_of_rel {V α β : Type*} [Fintype V] [DecidableEq α]
    [DecidableEq β] {y₁ : V → α} {y₂ : V → β}
    (hrel : ∀ u v, y₁ u = y₁ v ↔ y₂ u = y₂ v) :
    sumPairwiseCross y₁ y₂ = sumChoosePairs y₁ := by
  rw [sumPairwiseCross_def, sumChoosePairs_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
  rw [Finset.sum_eq_single (y₂ u)]
  · rw [contingencyCount_apply, clusterSize_apply]; congr 2; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hrel v u).mp h⟩⟩
  · intro j _ hjne
    rw [show contingencyCount y₁ y₂ (y₁ u) j = 0 by
      rw [contingencyCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v _ ⟨hv1, hv2⟩ ↦ hjne (((hrel v u).mp hv1).symm.trans hv2).symm]; rfl
  · exact fun h ↦ (h (Finset.mem_image_of_mem y₂ (Finset.mem_univ u))).elim

/-- For partition-equivalent labelings, `sumPairwiseCross` equals `sumChoosePairs`. -/
theorem sumPairwiseCross_eq_of_rel {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    {y₁ : V → α} {y₂ : V → β} (hrel : ∀ u v, y₁ u = y₁ v ↔ y₂ u = y₂ v) :
    sumPairwiseCross y₁ y₂ = sumChoosePairs y₁ ∧
      sumChoosePairs y₁ = sumChoosePairs y₂ := by
  have h1 := sumPairwiseCross_eq_left_of_rel hrel
  have h2 : sumPairwiseCross y₁ y₂ = sumChoosePairs y₂ :=
    (sumPairwiseCross_comm y₁ y₂).trans
      (sumPairwiseCross_eq_left_of_rel fun u v ↦ (hrel u v).symm)
  exact ⟨h1, h1.symm.trans h2⟩

/-- **Adjusted Rand Index** between two vertex labelings `y₁ : V → α` and `y₂ : V → β`
(Section 5 of `arXiv:2609.38988v1`). -/
noncomputable def adjustedRandIndex {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) : ℝ :=
  let expected := ((sumChoosePairs y₁ : ℝ) * (sumChoosePairs y₂ : ℝ)) /
    (Nat.choose (Fintype.card V) 2 : ℝ)
  ((sumPairwiseCross y₁ y₂ : ℝ) - expected) /
    ((1 / 2 : ℝ) * ((sumChoosePairs y₁ : ℝ) + (sumChoosePairs y₂ : ℝ)) - expected)

/-- Definitional equation for `adjustedRandIndex`. -/
theorem adjustedRandIndex_def {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) :
    adjustedRandIndex y₁ y₂ =
      ((sumPairwiseCross y₁ y₂ : ℝ) -
          ((sumChoosePairs y₁ : ℝ) * (sumChoosePairs y₂ : ℝ)) /
            (Nat.choose (Fintype.card V) 2 : ℝ)) /
        ((1 / 2 : ℝ) * ((sumChoosePairs y₁ : ℝ) + (sumChoosePairs y₂ : ℝ)) -
          ((sumChoosePairs y₁ : ℝ) * (sumChoosePairs y₂ : ℝ)) /
            (Nat.choose (Fintype.card V) 2 : ℝ)) := by rw [adjustedRandIndex]

/-- Symmetry of `adjustedRandIndex`. -/
theorem adjustedRandIndex_comm {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (y₁ : V → α) (y₂ : V → β) :
    adjustedRandIndex y₁ y₂ = adjustedRandIndex y₂ y₁ := by
  rw [adjustedRandIndex_def, adjustedRandIndex_def, sumPairwiseCross_comm,
    mul_comm (sumChoosePairs y₁ : ℝ), add_comm (sumChoosePairs y₁ : ℝ)]

/-- For partition-equivalent labelings satisfying `0 < sumChoosePairs y₁ < Nat.choose |V| 2`,
`adjustedRandIndex y₁ y₂ = 1`. -/
theorem adjustedRandIndex_eq_one_of_rel {V α β : Type*} [Fintype V] [DecidableEq α]
    [DecidableEq β] {y₁ : V → α} {y₂ : V → β}
    (hrel : ∀ u v, y₁ u = y₁ v ↔ y₂ u = y₂ v) (hne : sumChoosePairs y₁ ≠ 0)
    (hlt : sumChoosePairs y₁ < Nat.choose (Fintype.card V) 2) :
    adjustedRandIndex y₁ y₂ = 1 := by
  obtain ⟨hc, hs⟩ := sumPairwiseCross_eq_of_rel hrel
  rw [adjustedRandIndex_def, hc, ← hs]
  have hS_pos : (0 : ℝ) < (sumChoosePairs y₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hN_pos : (0 : ℝ) < (Nat.choose (Fintype.card V) 2 : ℝ) :=
    hS_pos.trans (Nat.cast_lt.mpr hlt)
  rw [show (1 / 2 : ℝ) * ((sumChoosePairs y₁ : ℝ) + (sumChoosePairs y₁ : ℝ)) =
    (sumChoosePairs y₁ : ℝ) by ring]
  refine div_self ?_
  have hfrac_lt : (sumChoosePairs y₁ : ℝ) * (sumChoosePairs y₁ : ℝ) /
      (Nat.choose (Fintype.card V) 2 : ℝ) < (sumChoosePairs y₁ : ℝ) := by
    rw [div_lt_iff₀ hN_pos]; nlinarith [Nat.cast_lt (α := ℝ).mpr hlt]
  linarith

/-- For any non-degenerate partition `y`, `adjustedRandIndex y y = 1`. -/
theorem adjustedRandIndex_self {V α : Type*} [Fintype V] [DecidableEq α] (y : V → α)
    (hne : sumChoosePairs y ≠ 0) (hlt : sumChoosePairs y < Nat.choose (Fintype.card V) 2) :
    adjustedRandIndex y y = 1 :=
  adjustedRandIndex_eq_one_of_rel (fun _ _ ↦ Iff.rfl) hne hlt

/-- Concrete `Fin 4` non-vacuity witness for `adjustedRandIndex`. -/
theorem adjustedRandIndex_finFour_witness :
    let y₁ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let y₂ : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    adjustedRandIndex y₁ y₁ = 1 ∧ adjustedRandIndex y₁ y₂ = -1 / 2 := by
  dsimp only
  let y₁ : Fin 4 → Fin 2 := ![0, 0, 1, 1]; let y₂ : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have himg1 : Finset.univ.image y₁ = ({0, 1} : Finset (Fin 2)) := by decide
  have himg2 : Finset.univ.image y₂ = ({0, 1} : Finset (Fin 2)) := by decide
  have hs1 : sumChoosePairs y₁ = 2 := by rw [sumChoosePairs_def, himg1]; decide
  have hs2 : sumChoosePairs y₂ = 2 := by rw [sumChoosePairs_def, himg2]; decide
  have hcross : sumPairwiseCross y₁ y₂ = 0 := by rw [sumPairwiseCross_def, himg1, himg2]; decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  refine ⟨adjustedRandIndex_self y₁ (by omega)
    (by rw [hs1, Fintype.card_fin, hc4]; omega), ?_⟩
  rw [adjustedRandIndex_def, hcross, hs1, hs2, Fintype.card_fin, hc4]; norm_num

end AdjustedRandIndex

end Papers.arxiv_2609_38988
