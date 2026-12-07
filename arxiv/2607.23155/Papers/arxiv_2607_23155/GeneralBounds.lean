module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.HalinStructure

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Bounds for Eternal Vertex Covers in Halin Graphs (Section 4)

This module formalizes Section 4 of Babu, Ghosal, and Simoes,
*Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`):

* **Algorithm 1** (`algo:evchalin11`, `main.tex:572-593`): `algo1C1`, `algo1C2`, `algo1Class`,
  `algo1Size`.
* **Cycle guard movements** (`def:cyclemovements`, `main.tex:603-614`) and **Observation
  `obs:fullcyclemove`** (`main.tex:616-623`): `anticlockwiseShift`, `restrictedAnticlockwiseShift`,
  `clockwiseShift`, `restrictedClockwiseShift`, and full-cycle shift correctness.
* **Claim `clm:evc<k`** (`main.tex:625-645`): `algo1_isEternalVertexCoverClass` and
  `evcNat_le_algo1Size`.
* **Claim `clm:nbound`** (`main.tex:648-662`): `four_mul_algo1Size_le_three_mul_card` and
  `algo1Size_le_three_quarters_ceil`.
* **Theorem `thm:bound1`** (`main.tex:665-670`): `halin_general_bounds` and
  `rho_halin_le_three_halves` (`ρ(ℋ) ≤ 3/2`).
* **Remark on `K₄`** (`main.tex:672-674`): `halinK4`, `halinK4_graph_eq_top`, and
  `isHalin_completeGraph_four_and_evc`.
* **Wheel exactness** (`main.tex:860-862`): `evcNat_eq_mvc_of_wheel`.
* **Theorem `thm:improvedboundalgo1`** (`main.tex:689-695`):
  `algo1_four_thirds_of_high_mvc_or_many_leaves`.
* **Corollary (`main.tex:697-701`)**: `algo1_four_thirds_of_internal_deg_ge_four`.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Cycle Guard Movements (`def:cyclemovements`, `obs:fullcyclemove`) -/

section CycleMovements

variable {V : Type*}

/-- Anticlockwise shift on a subpath `Ψ ⊆ ZMod l` (`def:cyclemovements`): every guard at `cᵢ`
with `i ∈ Ψ` moves to `c_{i+1}`. -/
noncomputable def anticlockwiseShift {l : ℕ} (Ψ : Set (ZMod l)) (i : ZMod l) : ZMod l := by
  classical
  exact if i ∈ Ψ then i + 1 else i

/-- Restricted anticlockwise shift on `Ψ ⊆ ZMod l` (`def:cyclemovements`): every guard at `cᵢ`
with `i ∈ Ψ` moves to `c_{i+1}` iff `c_{i+1} ∉ D`. -/
noncomputable def restrictedAnticlockwiseShift (H : HalinGraph V) (D : Set V)
    (Ψ : Set (ZMod H.cycleLen)) (i : ZMod H.cycleLen) : ZMod H.cycleLen := by
  classical
  exact if i ∈ Ψ ∧ H.cycle (i + 1) ∉ D then i + 1 else i

/-- Clockwise shift on a subpath `Ψ ⊆ ZMod l` (`def:cyclemovements`): every guard at `cᵢ`
with `i ∈ Ψ` moves to `c_{i-1}`. -/
noncomputable def clockwiseShift {l : ℕ} (Ψ : Set (ZMod l)) (i : ZMod l) : ZMod l := by
  classical
  exact if i ∈ Ψ then i - 1 else i

/-- Restricted clockwise shift on `Ψ ⊆ ZMod l` (`def:cyclemovements`): every guard at `cᵢ`
with `i ∈ Ψ` moves to `c_{i-1}` iff `c_{i-1} ∉ D`. -/
noncomputable def restrictedClockwiseShift (H : HalinGraph V) (D : Set V)
    (Ψ : Set (ZMod H.cycleLen)) (i : ZMod H.cycleLen) : ZMod H.cycleLen := by
  classical
  exact if i ∈ Ψ ∧ H.cycle (i - 1) ∉ D then i - 1 else i

/-- Evaluation of `anticlockwiseShift` on `Set.univ`. -/
theorem anticlockwiseShift_univ {l : ℕ} (i : ZMod l) :
    anticlockwiseShift Set.univ i = i + 1 := by
  simp [anticlockwiseShift]

/-- Evaluation of `clockwiseShift` on `Set.univ`. -/
theorem clockwiseShift_univ {l : ℕ} (i : ZMod l) :
    clockwiseShift Set.univ i = i - 1 := by
  simp [clockwiseShift]

/-- Evaluation of `restrictedClockwiseShift` on `Set.univ` (positive branch on membership). -/
theorem restrictedClockwiseShift_univ (H : HalinGraph V) (D : Set V) (i : ZMod H.cycleLen) :
    restrictedClockwiseShift H D Set.univ i =
      let _ := Classical.dec (H.cycle (i - 1) ∈ D)
      if H.cycle (i - 1) ∈ D then i else i - 1 := by
  classical
  unfold restrictedClockwiseShift
  by_cases h : H.cycle (i - 1) ∈ D <;> simp [h]

/-- Evaluation of `restrictedAnticlockwiseShift` on `Set.univ` (positive branch on membership). -/
theorem restrictedAnticlockwiseShift_univ (H : HalinGraph V) (D : Set V) (i : ZMod H.cycleLen) :
    restrictedAnticlockwiseShift H D Set.univ i =
      let _ := Classical.dec (H.cycle (i + 1) ∈ D)
      if H.cycle (i + 1) ∈ D then i else i + 1 := by
  classical
  unfold restrictedAnticlockwiseShift
  by_cases h : H.cycle (i + 1) ∈ D <;> simp [h]

/-- **Observation `obs:fullcyclemove` (Part 1, anticlockwise shift)**: if `C₂` on the cycle is
the `+1` shift of `C₁`, an anticlockwise shift on the full cycle maps `C₁ ∩ V(C)` bijectively
onto `C₂ ∩ V(C)`. -/
theorem fullcyclemove_anticlockwise (H : HalinGraph V) {C₁ C₂ : Set V}
    (hshift : ∀ i : ZMod H.cycleLen, H.cycle (i + 1) ∈ C₂ ↔ H.cycle i ∈ C₁) :
    Set.InjOn (anticlockwiseShift (Set.univ : Set (ZMod H.cycleLen)))
      { i | H.cycle i ∈ C₁ } ∧
    anticlockwiseShift (Set.univ : Set (ZMod H.cycleLen)) '' { i | H.cycle i ∈ C₁ } =
      { i | H.cycle i ∈ C₂ } := by
  refine ⟨fun a _ b _ h ↦ ?_, ?_⟩
  · simp only [anticlockwiseShift_univ] at h
    have := congrArg (· - 1) h; simpa using this
  · ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, anticlockwiseShift_univ]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hshift i).mpr hi
    · intro hj
      refine ⟨j - 1, ?_, by ring⟩
      have h1 : j - 1 + 1 = j := by ring
      exact (hshift (j - 1)).mp (h1.symm ▸ hj)

/-- **Observation `obs:fullcyclemove` (Part 1, restricted clockwise shift)**: starting from a
vertex cover `C₁`, a restricted clockwise shift on the full cycle maps `C₁ ∩ V(C)` bijectively
onto `C₂ ∩ V(C)`. -/
theorem fullcyclemove_restrictedClockwise (H : HalinGraph V) {C₁ C₂ : Set V}
    (hvc₁ : H.graph.IsVertexCover C₁)
    (hshift : ∀ i : ZMod H.cycleLen, H.cycle (i + 1) ∈ C₂ ↔ H.cycle i ∈ C₁) :
    Set.InjOn (restrictedClockwiseShift H C₁ Set.univ) { i | H.cycle i ∈ C₁ } ∧
    restrictedClockwiseShift H C₁ Set.univ '' { i | H.cycle i ∈ C₁ } =
      { i | H.cycle i ∈ C₂ } := by
  classical
  have hcov : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₁ → H.cycle (t + 1) ∈ C₁ := by
    intro t ht
    rcases hvc₁ (H.graph_adj_cycle_succ t) with h | h
    · exact absurd h ht
    · exact h
  have hcov_pred : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₁ → H.cycle (t - 1) ∈ C₁ := by
    intro t ht
    have h := hvc₁ (H.graph_adj_cycle_succ (t - 1))
    rw [sub_add_cancel] at h
    rcases h with h1 | h2
    · exact h1
    · exact absurd h2 ht
  refine ⟨fun a ha b hb heq ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq] at ha hb
    simp only [restrictedClockwiseShift_univ] at heq
    by_cases h1 : H.cycle (a - 1) ∈ C₁ <;> by_cases h2 : H.cycle (b - 1) ∈ C₁
    · simp only [h1, h2, ↓reduceIte] at heq; exact heq
    · simp only [h1, h2, ↓reduceIte] at heq; exact absurd (heq ▸ ha) h2
    · simp only [h1, h2, ↓reduceIte] at heq; exact absurd (heq.symm ▸ hb) h1
    · simp only [h1, h2, ↓reduceIte] at heq
      have := congrArg (· + 1) heq; simpa using this
  · ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, restrictedClockwiseShift_univ]
    constructor
    · rintro ⟨i, hi, hti⟩
      by_cases hpred : H.cycle (i - 1) ∈ C₁
      · simp only [hpred, ↓reduceIte] at hti
        subst hti
        have h1 : i = (i - 1) + 1 := by ring
        rw [h1, hshift]
        exact hpred
      · simp only [hpred, ↓reduceIte] at hti
        subst hti
        have h1 : i - 1 = (i - 2) + 1 := by ring
        rw [h1, hshift]
        have h2 : i - 2 = (i - 1) - 1 := by ring
        rw [h2]
        exact hcov_pred (i - 1) hpred
    · intro ht
      have hpred_mem : H.cycle (t - 1) ∈ C₁ := by
        have h1 : t = (t - 1) + 1 := by ring
        rw [h1, hshift] at ht
        exact ht
      by_cases ht1 : H.cycle t ∈ C₁
      · refine ⟨t, ht1, ?_⟩
        simp [hpred_mem]
      · refine ⟨t + 1, hcov t ht1, ?_⟩
        have h1 : t + 1 - 1 = t := by ring
        simp [h1, ht1]

/-- **Observation `obs:fullcyclemove` (Part 2, clockwise shift)**: starting from `C₂`, a
clockwise shift on the full cycle maps `C₂ ∩ V(C)` bijectively onto `C₁ ∩ V(C)`. -/
theorem fullcyclemove_clockwise (H : HalinGraph V) {C₁ C₂ : Set V}
    (hshift : ∀ i : ZMod H.cycleLen, H.cycle (i + 1) ∈ C₂ ↔ H.cycle i ∈ C₁) :
    Set.InjOn (clockwiseShift (Set.univ : Set (ZMod H.cycleLen)))
      { i | H.cycle i ∈ C₂ } ∧
    clockwiseShift (Set.univ : Set (ZMod H.cycleLen)) '' { i | H.cycle i ∈ C₂ } =
      { i | H.cycle i ∈ C₁ } := by
  refine ⟨fun a _ b _ h ↦ ?_, ?_⟩
  · simp only [clockwiseShift_univ] at h
    have := congrArg (· + 1) h; simpa using this
  · ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, clockwiseShift_univ]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h1 : i = (i - 1) + 1 := by ring
      exact (hshift (i - 1)).mp (h1 ▸ hi)
    · intro hj
      exact ⟨j + 1, (hshift j).mpr hj, by ring⟩

/-- **Observation `obs:fullcyclemove` (Part 2, restricted anticlockwise shift)**: starting from
a vertex cover `C₂`, a restricted anticlockwise shift on the full cycle maps `C₂ ∩ V(C)`
bijectively onto `C₁ ∩ V(C)`. -/
theorem fullcyclemove_restrictedAnticlockwise (H : HalinGraph V) {C₁ C₂ : Set V}
    (hvc₂ : H.graph.IsVertexCover C₂)
    (hshift : ∀ i : ZMod H.cycleLen, H.cycle (i + 1) ∈ C₂ ↔ H.cycle i ∈ C₁) :
    Set.InjOn (restrictedAnticlockwiseShift H C₂ Set.univ) { i | H.cycle i ∈ C₂ } ∧
    restrictedAnticlockwiseShift H C₂ Set.univ '' { i | H.cycle i ∈ C₂ } =
      { i | H.cycle i ∈ C₁ } := by
  classical
  have hcov : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₂ → H.cycle (t + 1) ∈ C₂ := by
    intro t ht
    rcases hvc₂ (H.graph_adj_cycle_succ t) with h | h
    · exact absurd h ht
    · exact h
  have hcov_pred : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₂ → H.cycle (t - 1) ∈ C₂ := by
    intro t ht
    have h := hvc₂ (H.graph_adj_cycle_succ (t - 1))
    rw [sub_add_cancel] at h
    rcases h with h1 | h2
    · exact h1
    · exact absurd h2 ht
  refine ⟨fun a ha b hb heq ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq] at ha hb
    simp only [restrictedAnticlockwiseShift_univ] at heq
    by_cases h1 : H.cycle (a + 1) ∈ C₂ <;> by_cases h2 : H.cycle (b + 1) ∈ C₂
    · simp only [h1, h2, ↓reduceIte] at heq; exact heq
    · simp only [h1, h2, ↓reduceIte] at heq; exact absurd (heq ▸ ha) h2
    · simp only [h1, h2, ↓reduceIte] at heq; exact absurd (heq.symm ▸ hb) h1
    · simp only [h1, h2, ↓reduceIte] at heq
      have := congrArg (· - 1) heq; simpa using this
  · ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, restrictedAnticlockwiseShift_univ]
    constructor
    · rintro ⟨i, hi, hti⟩
      by_cases hsucc : H.cycle (i + 1) ∈ C₂
      · simp only [hsucc, ↓reduceIte] at hti
        subst hti
        exact (hshift i).mp hsucc
      · simp only [hsucc, ↓reduceIte] at hti
        subst hti
        exact (hshift (i + 1)).mp (hcov (i + 1) hsucc)
    · intro ht
      have hsucc_mem : H.cycle (t + 1) ∈ C₂ := (hshift t).mpr ht
      by_cases ht2 : H.cycle t ∈ C₂
      · refine ⟨t, ht2, ?_⟩
        simp [hsucc_mem]
      · refine ⟨t - 1, hcov_pred t ht2, ?_⟩
        have h1 : t - 1 + 1 = t := by ring
        simp [h1, ht2]

end CycleMovements

/-! ### 2. Algorithm 1 (`algo:evchalin11`, `clm:evc<k`, `clm:nbound`, `thm:bound1`) -/

section Algorithm1

variable {V : Type*}

/-- Configuration `C₁` produced by Algorithm 1 (`algo:evchalin11`, `main.tex:586`):
`int(T) ∪ { cᵢ | 0 ≤ i ≤ l - 1, i even }`. -/
def algo1C1 (H : HalinGraph V) : Set V :=
  { v | IsTreeInternal H.tree v } ∪
    { v | ∃ i : ZMod H.cycleLen, i.val % 2 = 0 ∧ v = H.cycle i }

/-- Configuration `C₂` produced by Algorithm 1 (`algo:evchalin11`, `main.tex:587`):
`int(T) ∪ { c_{i+1} | 0 ≤ i ≤ l - 1, i even }`. -/
def algo1C2 (H : HalinGraph V) : Set V :=
  { v | IsTreeInternal H.tree v } ∪
    { v | ∃ i : ZMod H.cycleLen, i.val % 2 = 0 ∧ v = H.cycle (i + 1) }

/-- The two-configuration class `𝒞 = {C₁, C₂}` returned by Algorithm 1. -/
def algo1Class (H : HalinGraph V) : Set (Set V) :=
  { algo1C1 H, algo1C2 H }

/-- The guard count `k = ⌈l/2⌉ + |int(T)|` returned by Algorithm 1 (`main.tex:589`). -/
noncomputable def algo1Size [Fintype V] (H : HalinGraph V) : ℕ :=
  (H.cycleLen + 1) / 2 + H.internalFinset.card

/-- Membership of an internal vertex in `algo1C1 H`. -/
theorem mem_algo1C1_of_internal (H : HalinGraph V) {v : V} (hv : IsTreeInternal H.tree v) :
    v ∈ algo1C1 H := Or.inl hv

/-- Membership of an internal vertex in `algo1C2 H`. -/
theorem mem_algo1C2_of_internal (H : HalinGraph V) {v : V} (hv : IsTreeInternal H.tree v) :
    v ∈ algo1C2 H := Or.inl hv

/-- Membership of a cycle vertex `H.cycle i` in `algo1C1 H`. -/
theorem cycle_mem_algo1C1_iff (H : HalinGraph V) (i : ZMod H.cycleLen) :
    H.cycle i ∈ algo1C1 H ↔ i.val % 2 = 0 := by
  constructor
  · rintro (hi | ⟨j, hj, heq⟩)
    · exact absurd hi (not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle i))
    · rw [H.cycle_injective heq]; exact hj
  · intro hi
    exact Or.inr ⟨i, hi, rfl⟩

/-- `algo1C2 H` on the cycle is the `+1` anticlockwise shift of `algo1C1 H`. -/
theorem cycle_mem_algo1C2_iff (H : HalinGraph V) (i : ZMod H.cycleLen) :
    H.cycle (i + 1) ∈ algo1C2 H ↔ H.cycle i ∈ algo1C1 H := by
  rw [cycle_mem_algo1C1_iff H]
  constructor
  · rintro (hi | ⟨j, hj, heq⟩)
    · exact absurd hi (not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle (i + 1)))
    · have hij : i + 1 = j + 1 := H.cycle_injective heq
      have h : i = j := by
        have := congrArg (· - 1) hij; simpa using this
      rw [h]; exact hj
  · intro hi
    exact Or.inr ⟨i, hi, rfl⟩

/-- `algo1C1 H` is a vertex cover of `H.graph`. -/
theorem algo1C1_isVertexCover (H : HalinGraph V) : H.graph.IsVertexCover (algo1C1 H) := by
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  have _ : Fact (1 < H.cycleLen) := ⟨by have := H.three_le_cycleLen; omega⟩
  have heven_step : ∀ i : ZMod H.cycleLen, i.val % 2 = 0 ∨ (i + 1).val % 2 = 0 := by
    intro i
    by_cases hpar : i.val % 2 = 0
    · exact Or.inl hpar
    · right
      have hlt : i.val < H.cycleLen := ZMod.val_lt i
      by_cases hlast : i.val + 1 = H.cycleLen
      · have hi1 : i + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast,
            ZMod.natCast_self]
        simp [hi1]
      · have hval : (i + 1).val = i.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
        omega
  intro u v hadj
  rcases H.graph_adj.mp hadj with ht | hc
  · rcases H.isTreeLeaf_or_isTreeInternal u with hlu | hiu
    · rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · exact absurd ht (H.not_tree_adj_of_isTreeLeaf hlu hlv)
      · exact Or.inr (mem_algo1C1_of_internal H hiv)
    · exact Or.inl (mem_algo1C1_of_internal H hiu)
  · rcases cycleAdj_iff.mp hc with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [cycle_mem_algo1C1_iff, cycle_mem_algo1C1_iff]
      exact heven_step i
    · rw [cycle_mem_algo1C1_iff, cycle_mem_algo1C1_iff]
      exact (heven_step i).symm

/-- `algo1C2 H` is a vertex cover of `H.graph`. -/
theorem algo1C2_isVertexCover (H : HalinGraph V) : H.graph.IsVertexCover (algo1C2 H) := by
  intro u v hadj
  rcases H.graph_adj.mp hadj with ht | hc
  · rcases H.isTreeLeaf_or_isTreeInternal u with hlu | hiu
    · rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · exact absurd ht (H.not_tree_adj_of_isTreeLeaf hlu hlv)
      · exact Or.inr (mem_algo1C2_of_internal H hiv)
    · exact Or.inl (mem_algo1C2_of_internal H hiu)
  · rcases cycleAdj_iff.mp hc with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hcov := algo1C1_isVertexCover H (H.graph_adj_cycle_succ (i - 1))
      rw [sub_add_cancel] at hcov
      rcases hcov with h1 | h2
      · left
        have hsub : i = (i - 1) + 1 := by ring
        rw [hsub, cycle_mem_algo1C2_iff]
        exact h1
      · right
        rw [cycle_mem_algo1C2_iff]
        exact h2
    · have hcov := algo1C1_isVertexCover H (H.graph_adj_cycle_succ (i - 1))
      rw [sub_add_cancel] at hcov
      rcases hcov with h1 | h2
      · right
        have hsub : i = (i - 1) + 1 := by ring
        rw [hsub, cycle_mem_algo1C2_iff]
        exact h1
      · left
        rw [cycle_mem_algo1C2_iff]
        exact h2

/-- Count of even numbers in `{0, …, l - 1}` equals `(l + 1) / 2`. -/
private lemma card_even_range (l : ℕ) :
    ((Finset.range l).filter fun k ↦ k % 2 = 0).card = (l + 1) / 2 := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

/-- Count of even indices in `ZMod l` equals `⌈l/2⌉ = (l + 1) / 2`. -/
private lemma card_even_zmod (l : ℕ) [NeZero l] :
    (Finset.univ.filter fun i : ZMod l ↦ i.val % 2 = 0).card = (l + 1) / 2 := by
  rw [← card_even_range l]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt i),
      (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ hab
    exact ZMod.val_injective l hab
  · intro k hk
    refine ⟨(k : ZMod l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)]
      exact (Finset.mem_filter.mp hk).2
    · exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

/-- Both `algo1C1 H` and `algo1C2 H` have cardinality `algo1Size H = ⌈l/2⌉ + |int(T)|`. -/
theorem algo1C1_encard [Fintype V] (H : HalinGraph V) :
    (algo1C1 H).encard = algo1Size H := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  let Q₁ : Finset V := (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i.val % 2 = 0).image H.cycle
  have hset : algo1C1 H = ((H.internalFinset ∪ Q₁ : Finset V) : Set V) := by
    ext v
    simp only [algo1C1, Q₁, Set.mem_union, Set.mem_ofPred_eq, Finset.coe_union, Finset.mem_coe,
      H.mem_internalFinset_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hi | ⟨i, hpar, rfl⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨i, hpar, rfl⟩
    · rintro (hi | ⟨i, hpar, rfl⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨i, hpar, rfl⟩
  have hdisj : Disjoint H.internalFinset Q₁ := by
    rw [Finset.disjoint_left]
    intro v hvI hvQ
    rcases Finset.mem_image.mp hvQ with ⟨i, _, rfl⟩
    exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle i)
      ((H.mem_internalFinset_iff _).mp hvI)
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ H.cycle_injective, card_even_zmod, algo1Size, add_comm]

/-- `algo1C2 H` also has cardinality `algo1Size H`. -/
theorem algo1C2_encard [Fintype V] (H : HalinGraph V) :
    (algo1C2 H).encard = algo1Size H := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  let Q₂ : Finset V :=
    (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i.val % 2 = 0).image (fun i ↦ H.cycle (i + 1))
  have hset : algo1C2 H = ((H.internalFinset ∪ Q₂ : Finset V) : Set V) := by
    ext v
    simp only [algo1C2, Q₂, Set.mem_union, Set.mem_ofPred_eq, Finset.coe_union, Finset.mem_coe,
      H.mem_internalFinset_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hi | ⟨i, hpar, rfl⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨i, hpar, rfl⟩
    · rintro (hi | ⟨i, hpar, rfl⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨i, hpar, rfl⟩
  have hdisj : Disjoint H.internalFinset Q₂ := by
    rw [Finset.disjoint_left]
    intro v hvI hvQ
    rcases Finset.mem_image.mp hvQ with ⟨i, _, rfl⟩
    exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle (i + 1))
      ((H.mem_internalFinset_iff _).mp hvI)
  have hinj : Function.Injective (fun i : ZMod H.cycleLen ↦ H.cycle (i + 1)) := by
    intro a b h
    have := congrArg (· - 1) (H.cycle_injective h); simpa using this
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, card_even_zmod, algo1Size, add_comm]

/-- Helper: lift a cycle-index shift `g : ZMod l → ZMod l` (fixing all internal vertices) to a
full `CanDefend` witness when `C₁, C₂` contain all internal vertices. -/
private lemma canDefend_of_cycle_shift (H : HalinGraph V) {C₁ C₂ : Set V}
    (hint₁ : ∀ v, IsTreeInternal H.tree v → v ∈ C₁)
    (hint₂ : ∀ v, IsTreeInternal H.tree v → v ∈ C₂)
    (g : ZMod H.cycleLen → ZMod H.cycleLen)
    (hinj : Set.InjOn g { i | H.cycle i ∈ C₁ })
    (himg : g '' { i | H.cycle i ∈ C₁ } = { i | H.cycle i ∈ C₂ })
    (hstep : ∀ i, H.cycle i ∈ C₁ → g i = i ∨ H.graph.Adj (H.cycle i) (H.cycle (g i)))
    {i₀ j₀ : ZMod H.cycleLen} (hi₀ : H.cycle i₀ ∈ C₁) (hdef : g i₀ = j₀) :
    CanDefend H.graph C₁ C₂ (H.cycle i₀) (H.cycle j₀) := by
  classical
  let f : V → V := fun w ↦
    if hw : ∃ i : ZMod H.cycleLen, H.cycle i = w then H.cycle (g hw.choose) else w
  have hf_cycle : ∀ i : ZMod H.cycleLen, f (H.cycle i) = H.cycle (g i) := by
    intro i
    have hex : ∃ j : ZMod H.cycleLen, H.cycle j = H.cycle i := ⟨i, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    rw [H.cycle_injective hex.choose_spec]
  have hf_int : ∀ w : V, IsTreeInternal H.tree w → f w = w := by
    intro w hw
    have hnot : ¬ ∃ i : ZMod H.cycleLen, H.cycle i = w := by
      rintro ⟨i, rfl⟩
      exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle i) hw
    simp [f, hnot]
  rw [canDefend_iff]
  refine ⟨f, ?_, ?_, ?_, Or.inl ⟨hi₀, by rw [hf_cycle, hdef]⟩⟩
  · intro a ha b hb hab
    rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia
    · obtain ⟨ia, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
      · obtain ⟨ib, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
        rw [hf_cycle, hf_cycle] at hab
        exact congrArg H.cycle (hinj ha hb (H.cycle_injective hab))
      · rw [hf_cycle, hf_int b hib] at hab
        exact absurd (hab ▸ H.isTreeLeaf_cycle (g ia)) (not_isTreeInternal_of_isTreeLeaf · hib)
    · rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
      · obtain ⟨ib, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
        rw [hf_int a hia, hf_cycle] at hab
        exact absurd (hab.symm ▸ H.isTreeLeaf_cycle (g ib)) (not_isTreeInternal_of_isTreeLeaf · hia)
      · rw [hf_int a hia, hf_int b hib] at hab
        exact hab
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases H.isTreeLeaf_or_isTreeInternal x with hlx | hix
      · obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range x).mp hlx
        rw [hf_cycle]
        have hmem : g i ∈ g '' { j | H.cycle j ∈ C₁ } := ⟨i, hx, rfl⟩
        rw [himg] at hmem
        exact hmem
      · rw [hf_int x hix]
        exact hint₂ x hix
    · intro hw
      rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨j, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        have hmem : j ∈ g '' { i | H.cycle i ∈ C₁ } := by rw [himg]; exact hw
        rcases hmem with ⟨i, hi, rfl⟩
        exact ⟨H.cycle i, hi, hf_cycle i⟩
      · exact ⟨w, hint₁ w hiw, hf_int w hiw⟩
  · intro w hw
    rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
    · obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
      rw [hf_cycle]
      rcases hstep i hw with h | h
      · exact Or.inl (congrArg H.cycle h)
      · exact Or.inr h
    · exact Or.inl (hf_int w hiw)

/-- Helper for Claim `clm:evc<k`: defending a tree-to-cycle edge `u v` (`u ∈ int(T)`,
`v = H.cycle i ∉ C₁`) by shifting guards along the unique tree path from `y = H.cycle (i - δ)`
to `v` and shifting the remaining cycle vertices by `+δ` (`δ = ±1`). -/
private lemma canDefend_tree_cycle_edge [Finite V] (H : HalinGraph V)
    {C₁ C₂ : Set V}
    (hint₁ : ∀ w, IsTreeInternal H.tree w → w ∈ C₁)
    (hint₂ : ∀ w, IsTreeInternal H.tree w → w ∈ C₂)
    (hcard : C₁.encard = C₂.encard)
    (δ : ZMod H.cycleLen)
    (hδ : δ = 1 ∨ δ = -1)
    (hshift : ∀ j : ZMod H.cycleLen, H.cycle (j + δ) ∈ C₂ ↔ H.cycle j ∈ C₁)
    {u : V} {i : ZMod H.cycleLen}
    (hu : IsTreeInternal H.tree u) (hadj : H.tree.Adj u (H.cycle i))
    (hi_not : H.cycle i ∉ C₁) (hy_in : H.cycle (i - δ) ∈ C₁) :
    CanDefend H.graph C₁ C₂ u (H.cycle i) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let y := H.cycle (i - δ)
  let v := H.cycle i
  have hδ_ne0 : δ ≠ 0 := by
    rcases hδ with rfl | rfl
    · exact H.one_ne_zero_zmod
    · intro h; exact H.one_ne_zero_zmod (neg_eq_zero.mp h)
  have hyv_ne : y ≠ v := by
    intro h
    have := congrArg (fun t ↦ i - t) (H.cycle_injective h)
    simp only [sub_sub_cancel, sub_self] at this
    exact hδ_ne0 this
  have hcyc_adj : ∀ j : ZMod H.cycleLen, H.graph.Adj (H.cycle j) (H.cycle (j + δ)) := by
    intro j
    rcases hδ with rfl | rfl
    · exact H.graph_adj_cycle_succ j
    · have h := (H.graph_adj_cycle_succ (j - 1)).symm
      simpa [sub_eq_add_neg] using h
  obtain ⟨p, hp_path⟩ := H.isTree.existsUnique_path y v
  let L := p.support
  have hL_nodup : L.Nodup := hp_path.1.support_nodup
  have hp_sup : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hL_len_eq : L.length = p.length + 1 := hp_sup
  have hL_len : 2 ≤ L.length := by
    have hne : p.length ≠ 0 := fun h0 ↦ hyv_ne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    omega
  have hL_int : ∀ (k : ℕ) (hk0 : 0 < k) (hklt : k + 1 < L.length),
      IsTreeInternal H.tree (L[k]'(by omega)) := by
    intro k hk0 hklt
    have hk_lt_len : k < p.length := by omega
    have hget_prev : L[k - 1]'(by omega) = p.getVert (k - 1) :=
      SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)
    have hget_cur : L[k]'(by omega) = p.getVert k :=
      SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)
    have hget_next : L[k + 1]'(by omega) = p.getVert (k + 1) :=
      SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)
    have ha1 : H.tree.Adj (p.getVert (k - 1)) (p.getVert k) := by
      have := SimpleGraph.Walk.adj_getVert_succ p (i := k - 1) (by omega)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using this
    have ha2 : H.tree.Adj (p.getVert k) (p.getVert (k + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ p hk_lt_len
    have hne12 : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
      rw [← hget_prev, ← hget_next]
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
      omega
    rw [hget_cur, isTreeInternal_iff]
    exact ⟨p.getVert (k - 1), p.getVert (k + 1), hne12, ha1.symm, ha2⟩
  have hL_last : L[L.length - 1]'(by omega) = v := by
    have h1 := SimpleGraph.Walk.support_getElem_eq_getVert p (n := L.length - 1) (by omega)
    have hl : L.length - 1 = p.length := by omega
    rw [h1, hl, SimpleGraph.Walk.getVert_length]
  have hL_first : L[0]'(by omega) = y := by
    have h1 := SimpleGraph.Walk.support_getElem_eq_getVert p (n := 0) (by omega)
    exact h1.trans (SimpleGraph.Walk.getVert_zero p)
  have hL_penult : L[L.length - 2]'(by omega) = u := by
    have hadj_last : H.tree.Adj (L[L.length - 2]'(by omega)) (L[L.length - 1]'(by omega)) := by
      rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by omega),
        SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)]
      have h := SimpleGraph.Walk.adj_getVert_succ p (i := p.length - 1) (by omega)
      have h1 : L.length - 2 = p.length - 1 := by omega
      have h2 : L.length - 1 = p.length - 1 + 1 := by omega
      rwa [h1, h2]
    rw [hL_last] at hadj_last
    exact (H.isTreeLeaf_cycle i).unique hadj_last.symm hadj.symm
  have hL_len3 : 3 ≤ L.length := by
    by_contra hlt
    have h2 : L.length = 2 := by omega
    have hu_eq_y : u = y := by
      rw [← hL_penult, ← hL_first]
      congr 1; omega
    have hy_int : IsTreeInternal H.tree (H.cycle (i - δ)) := by
      change IsTreeInternal H.tree y
      rw [← hu_eq_y]
      exact hu
    exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle (i - δ)) hy_int
  let f : V → V := fun w ↦
    if hw : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = w then
      L[hw.choose + 1]'(by have := hw.choose_spec.choose; omega)
    else if hcy : ∃ j : ZMod H.cycleLen, H.cycle j = w ∧ j ≠ i - δ ∧ j ≠ i then
      H.cycle (hcy.choose + δ)
    else w
  have hf_path : ∀ (k : ℕ) (hk : k + 1 < L.length), f (L[k]'(by omega)) = L[k + 1]'(hk) := by
    intro k hk
    have hex : ∃ (k' : ℕ) (hk' : k' + 1 < L.length), L[k']'(by omega) = L[k]'(by omega) :=
      ⟨k, hk, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hk_eq : hex.choose = k :=
      (List.Nodup.getElem_inj_iff hL_nodup).mp hex.choose_spec.choose_spec
    congr 1
    exact congrArg (· + 1) hk_eq
  have hnot_path_cycle : ∀ j : ZMod H.cycleLen, j ≠ i - δ → j ≠ i →
      ¬ ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = H.cycle j := by
    rintro j hj1 hj2 ⟨k, hk, heq⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [hL_first] at heq
      exact hj1 (H.cycle_injective heq).symm
    · exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle j)
        (heq ▸ hL_int k (by omega) hk)
  have hf_cycle : ∀ j : ZMod H.cycleLen, j ≠ i - δ → j ≠ i →
      f (H.cycle j) = H.cycle (j + δ) := by
    intro j hj1 hj2
    have hnp := hnot_path_cycle j hj1 hj2
    have hcy : ∃ j' : ZMod H.cycleLen, H.cycle j' = H.cycle j ∧ j' ≠ i - δ ∧ j' ≠ i :=
      ⟨j, rfl, hj1, hj2⟩
    simp only [f, hnp, ↓reduceDIte, hcy]
    rw [H.cycle_injective hcy.choose_spec.1]
  have hf_int_off : ∀ w : V, IsTreeInternal H.tree w →
      (¬ ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = w) → f w = w := by
    intro w hw hnp
    have hncy : ¬ ∃ j : ZMod H.cycleLen, H.cycle j = w ∧ j ≠ i - δ ∧ j ≠ i := by
      rintro ⟨j, rfl, _, _⟩
      exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle j) hw
    simp [f, hnp, hncy]
  have hf_maps : Set.MapsTo f C₁ C₂ := by
    intro w hw
    by_cases hpi : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = w
    · rcases hpi with ⟨k, hk, rfl⟩
      rw [hf_path k hk]
      by_cases hlast : k + 1 = L.length - 1
      · have h1 : L[k + 1]'hk = v := by convert hL_last using 2
        rw [h1]
        have hi_eq : i = (i - δ) + δ := by ring
        change H.cycle i ∈ C₂
        rw [hi_eq, hshift]
        exact hy_in
      · exact hint₂ _ (hL_int (k + 1) (by omega) (by omega))
    · rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨j, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        have hj1 : j ≠ i - δ := by
          intro hjeq
          apply hpi
          refine ⟨0, by omega, ?_⟩
          rw [hL_first, hjeq]
        have hj2 : j ≠ i := fun hjeq ↦ hi_not (hjeq ▸ hw)
        rw [hf_cycle j hj1 hj2, hshift]
        exact hw
      · rw [hf_int_off w hiw hpi]
        exact hint₂ w hiw
  have hf_inj : Set.InjOn f C₁ := by
    have hL_succ_mem : ∀ (k : ℕ) (hk : k + 1 < L.length),
        L[k + 1]'hk = v ∨ (IsTreeInternal H.tree (L[k + 1]'hk) ∧
          ∃ (k' : ℕ) (hk' : k' + 1 < L.length), L[k']'(by omega) = L[k + 1]'hk) := by
      intro k hk
      by_cases hlast : k + 1 = L.length - 1
      · left; convert hL_last using 2
      · right
        exact ⟨hL_int (k + 1) (by omega) (by omega), k + 1, by omega, rfl⟩
    intro a ha b hb hab
    by_cases hpa : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = a
    · rcases hpa with ⟨ka, hka, rfl⟩
      rw [hf_path ka hka] at hab
      by_cases hpb : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = b
      · rcases hpb with ⟨kb, hkb, rfl⟩
        rw [hf_path kb hkb] at hab
        have hkeq : ka + 1 = kb + 1 := (List.Nodup.getElem_inj_iff hL_nodup).mp hab
        congr 1; omega
      · rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
        · obtain ⟨jb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
          have hjb1 : jb ≠ i - δ := fun h ↦ hpb ⟨0, by omega, by rw [hL_first, h]⟩
          have hjb2 : jb ≠ i := fun h ↦ hi_not (h ▸ hb)
          rw [hf_cycle jb hjb1 hjb2] at hab
          rcases hL_succ_mem ka hka with hv_eq | ⟨hint_a, _⟩
          · rw [hv_eq] at hab
            have hjeq := H.cycle_injective hab
            exact absurd (by have := congrArg (· - δ) hjeq; simpa using this.symm) hjb1
          · exact absurd (hab ▸ H.isTreeLeaf_cycle (jb + δ))
              (not_isTreeInternal_of_isTreeLeaf · hint_a)
        · rw [hf_int_off b hib hpb] at hab
          rcases hL_succ_mem ka hka with hv_eq | ⟨_, k', hk', heq'⟩
          · rw [hv_eq] at hab
            exact absurd (hab ▸ H.isTreeLeaf_cycle i) (not_isTreeInternal_of_isTreeLeaf · hib)
          · exact absurd ⟨k', hk', heq'.trans hab⟩ hpb
    · by_cases hpb : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = b
      · rcases hpb with ⟨kb, hkb, rfl⟩
        rw [hf_path kb hkb] at hab
        rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia
        · obtain ⟨ja, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
          have hja1 : ja ≠ i - δ := fun h ↦ hpa ⟨0, by omega, by rw [hL_first, h]⟩
          have hja2 : ja ≠ i := fun h ↦ hi_not (h ▸ ha)
          rw [hf_cycle ja hja1 hja2] at hab
          rcases hL_succ_mem kb hkb with hv_eq | ⟨hint_b, _⟩
          · rw [hv_eq] at hab
            have hjeq := H.cycle_injective hab
            exact absurd (by have := congrArg (· - δ) hjeq; simpa using this) hja1
          · exact absurd (hab.symm ▸ H.isTreeLeaf_cycle (ja + δ))
              (not_isTreeInternal_of_isTreeLeaf · hint_b)
        · rw [hf_int_off a hia hpa] at hab
          rcases hL_succ_mem kb hkb with hv_eq | ⟨_, k', hk', heq'⟩
          · rw [hv_eq] at hab
            exact absurd (hab.symm ▸ H.isTreeLeaf_cycle i) (not_isTreeInternal_of_isTreeLeaf · hia)
          · exact absurd ⟨k', hk', heq'.trans hab.symm⟩ hpa
      · rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia
        · obtain ⟨ja, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
          have hja1 : ja ≠ i - δ := fun h ↦ hpa ⟨0, by omega, by rw [hL_first, h]⟩
          have hja2 : ja ≠ i := fun h ↦ hi_not (h ▸ ha)
          rw [hf_cycle ja hja1 hja2] at hab
          rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
          · obtain ⟨jb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
            have hjb1 : jb ≠ i - δ := fun h ↦ hpb ⟨0, by omega, by rw [hL_first, h]⟩
            have hjb2 : jb ≠ i := fun h ↦ hi_not (h ▸ hb)
            rw [hf_cycle jb hjb1 hjb2] at hab
            have hjeq := H.cycle_injective hab
            exact congrArg H.cycle (by have := congrArg (· - δ) hjeq; simpa using this)
          · rw [hf_int_off b hib hpb] at hab
            exact absurd (hab ▸ H.isTreeLeaf_cycle (ja + δ))
              (not_isTreeInternal_of_isTreeLeaf · hib)
        · rw [hf_int_off a hia hpa] at hab
          rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
          · obtain ⟨jb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
            have hjb1 : jb ≠ i - δ := fun h ↦ hpb ⟨0, by omega, by rw [hL_first, h]⟩
            have hjb2 : jb ≠ i := fun h ↦ hi_not (h ▸ hb)
            rw [hf_cycle jb hjb1 hjb2] at hab
            exact absurd (hab.symm ▸ H.isTreeLeaf_cycle (jb + δ))
              (not_isTreeInternal_of_isTreeLeaf · hia)
          · rw [hf_int_off b hib hpb] at hab
            exact hab
  have hf_img : f '' C₁ = C₂ := by
    have hsub : (f '' C₁).toFinset ⊆ C₂.toFinset := by
      intro w hw
      rw [Set.mem_toFinset] at hw ⊢
      rcases hw with ⟨x, hx, rfl⟩
      exact hf_maps hx
    have hcard_eq : (f '' C₁).toFinset.card = C₂.toFinset.card := by
      have h1 : ((f '' C₁).toFinset.card : ℕ∞) = (f '' C₁).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      have h2 : (C₂.toFinset.card : ℕ∞) = C₂.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      exact Nat.cast_injective (h1.trans (hf_inj.encard_image.trans (hcard.trans h2.symm)))
    have hfeq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    exact Set.toFinset_inj.mp hfeq
  have hf_move : ∀ w ∈ C₁, f w = w ∨ H.graph.Adj w (f w) := by
    intro w hw
    by_cases hpi : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(by omega) = w
    · rcases hpi with ⟨k, hk, rfl⟩
      rw [hf_path k hk]
      right
      apply H.graph_adj_of_tree
      rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by omega),
        SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)]
      exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
    · rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨j, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        have hj1 : j ≠ i - δ := fun h ↦ hpi ⟨0, by omega, by rw [hL_first, h]⟩
        have hj2 : j ≠ i := fun h ↦ hi_not (h ▸ hw)
        rw [hf_cycle j hj1 hj2]
        exact Or.inr (hcyc_adj j)
      · exact Or.inl (hf_int_off w hiw hpi)
  have hfu : f u = v := by
    rw [← hL_penult, hf_path (L.length - 2) (by omega)]
    convert hL_last using 2
    omega
  rw [canDefend_iff]
  exact ⟨f, hf_inj, hf_img, hf_move, Or.inl ⟨hint₁ u hu, hfu⟩⟩

/-- **Claim `clm:evc<k`** (`main.tex:625-645`): The class `𝒞 = {C₁, C₂}` returned by Algorithm 1
is an eternal vertex cover class of `G` of size `k = ⌈l/2⌉ + |int(T)|`. -/
theorem algo1_isEternalVertexCoverClass [Fintype V] (H : HalinGraph V) :
    IsEternalVertexCoverClassOfSize H.graph (algo1Size H) (algo1Class H) := by
  have hvc₁ : H.graph.IsVertexCover (algo1C1 H) := algo1C1_isVertexCover H
  have hvc₂ : H.graph.IsVertexCover (algo1C2 H) := algo1C2_isVertexCover H
  have hc₁ : (algo1C1 H).encard = algo1Size H := algo1C1_encard H
  have hc₂ : (algo1C2 H).encard = algo1Size H := algo1C2_encard H
  have hint₁ : ∀ w, IsTreeInternal H.tree w → w ∈ algo1C1 H :=
    fun _ hw ↦ mem_algo1C1_of_internal H hw
  have hint₂ : ∀ w, IsTreeInternal H.tree w → w ∈ algo1C2 H :=
    fun _ hw ↦ mem_algo1C2_of_internal H hw
  have hshift : ∀ i : ZMod H.cycleLen, H.cycle (i + 1) ∈ algo1C2 H ↔ H.cycle i ∈ algo1C1 H :=
    cycle_mem_algo1C2_iff H
  have hshift_neg : ∀ i : ZMod H.cycleLen,
      H.cycle (i + (-1)) ∈ algo1C1 H ↔ H.cycle i ∈ algo1C2 H := by
    intro i
    have h1 : i = (i + (-1)) + 1 := by ring
    conv_rhs => rw [h1, hshift]
  have hdef₁ : ∀ u v, H.graph.Adj u v → (u ∉ algo1C1 H ∨ v ∉ algo1C1 H) →
      CanDefend H.graph (algo1C1 H) (algo1C2 H) u v := by
    have haux : ∀ u v, H.graph.Adj u v → v ∉ algo1C1 H →
        CanDefend H.graph (algo1C1 H) (algo1C2 H) u v := by
      intro u v hadj hv_not
      have hv_leaf : IsTreeLeaf H.tree v := by
        rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
        · exact hl
        · exact absurd (hint₁ v hi) hv_not
      obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hv_leaf
      have hu_in : u ∈ algo1C1 H := by
        rcases hvc₁ hadj with h | h
        · exact h
        · exact absurd h hv_not
      rcases (H.graph_adj_cycle_iff i u).mp hadj.symm with rfl | rfl | rfl
      · have hy_in : H.cycle (i - 1) ∈ algo1C1 H := by
          have h := hvc₁ (H.graph_adj_cycle_succ (i - 1))
          rw [sub_add_cancel] at h
          rcases h with h1 | h2
          · exact h1
          · exact absurd h2 hv_not
        exact canDefend_tree_cycle_edge H hint₁ hint₂ (hc₁.trans hc₂.symm) 1 (Or.inl rfl) hshift
          (H.isTreeInternal_cycleNeighbor i) (H.tree_adj_cycleNeighbor i).symm hv_not hy_in
      · obtain ⟨hinj, himg⟩ := fullcyclemove_anticlockwise H hshift
        exact canDefend_of_cycle_shift H hint₁ hint₂ (anticlockwiseShift Set.univ) hinj himg
          (fun j _ ↦ Or.inr (by rw [anticlockwiseShift_univ]; exact H.graph_adj_cycle_succ j))
          hu_in (by rw [anticlockwiseShift_univ]; ring)
      · obtain ⟨hinj, himg⟩ := fullcyclemove_restrictedClockwise H hvc₁ hshift
        refine canDefend_of_cycle_shift H hint₁ hint₂
          (restrictedClockwiseShift H (algo1C1 H) Set.univ) hinj himg ?_ hu_in ?_
        · intro j _
          rw [restrictedClockwiseShift_univ]
          by_cases hpred : H.cycle (j - 1) ∈ algo1C1 H
          · simp [hpred]
          · simp only [hpred, ↓reduceIte]
            right
            have h := (H.graph_adj_cycle_succ (j - 1)).symm
            simpa using h
        · rw [restrictedClockwiseShift_univ]
          have h1 : i + 1 - 1 = i := by ring
          simp [h1, hv_not]
    intro u v hadj hunocc
    rcases hunocc with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  have hdef₂ : ∀ u v, H.graph.Adj u v → (u ∉ algo1C2 H ∨ v ∉ algo1C2 H) →
      CanDefend H.graph (algo1C2 H) (algo1C1 H) u v := by
    have haux : ∀ u v, H.graph.Adj u v → v ∉ algo1C2 H →
        CanDefend H.graph (algo1C2 H) (algo1C1 H) u v := by
      intro u v hadj hv_not
      have hv_leaf : IsTreeLeaf H.tree v := by
        rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
        · exact hl
        · exact absurd (hint₂ v hi) hv_not
      obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hv_leaf
      have hu_in : u ∈ algo1C2 H := by
        rcases hvc₂ hadj with h | h
        · exact h
        · exact absurd h hv_not
      rcases (H.graph_adj_cycle_iff i u).mp hadj.symm with rfl | rfl | rfl
      · have hy_in : H.cycle (i - (-1)) ∈ algo1C2 H := by
          have h := hvc₂ (H.graph_adj_cycle_succ i)
          rcases h with h1 | h2
          · exact absurd h1 hv_not
          · simpa [sub_neg_eq_add] using h2
        exact canDefend_tree_cycle_edge H hint₂ hint₁ (hc₂.trans hc₁.symm) (-1) (Or.inr rfl)
          hshift_neg (H.isTreeInternal_cycleNeighbor i) (H.tree_adj_cycleNeighbor i).symm
          hv_not hy_in
      · obtain ⟨hinj, himg⟩ := fullcyclemove_restrictedAnticlockwise H hvc₂ hshift
        refine canDefend_of_cycle_shift H hint₂ hint₁
          (restrictedAnticlockwiseShift H (algo1C2 H) Set.univ) hinj himg ?_ hu_in ?_
        · intro j _
          rw [restrictedAnticlockwiseShift_univ]
          by_cases hsucc : H.cycle (j + 1) ∈ algo1C2 H
          · simp [hsucc]
          · simp only [hsucc, ↓reduceIte]
            exact Or.inr (H.graph_adj_cycle_succ j)
        · rw [restrictedAnticlockwiseShift_univ]
          have h1 : i - 1 + 1 = i := by ring
          simp [h1, hv_not]
      · obtain ⟨hinj, himg⟩ := fullcyclemove_clockwise H hshift
        exact canDefend_of_cycle_shift H hint₂ hint₁ (clockwiseShift Set.univ) hinj himg
          (fun j _ ↦ Or.inr (by
            rw [clockwiseShift_univ]
            have h := (H.graph_adj_cycle_succ (j - 1)).symm
            simpa using h))
          hu_in (by rw [clockwiseShift_univ]; ring)
    intro u v hadj hunocc
    rcases hunocc with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  rw [isEternalVertexCoverClassOfSize_iff]
  refine ⟨isEternalVertexCoverClass_pair hvc₁ hvc₂ (hc₁.trans hc₂.symm) hdef₁ hdef₂, ?_⟩
  rintro C (hC | hC)
  · rw [hC]; exact hc₁
  · rw [Set.mem_singleton_iff.mp hC]; exact hc₂

/-- **Claim `clm:evc<k` (bound)**: `evc(G) ≤ algo1Size H`. -/
theorem evcNat_le_algo1Size [Fintype V] (H : HalinGraph V) :
    evcNat H.graph ≤ algo1Size H :=
  evcNat_le_of_class (algo1_isEternalVertexCoverClass H)

/-- Sharp arithmetic bound for Algorithm 1: `4 * algo1Size H ≤ 3 * n`. -/
theorem four_mul_algo1Size_le_three_mul_card [Fintype V] (H : HalinGraph V) :
    4 * algo1Size H ≤ 3 * Fintype.card V := by
  have h1 := H.two_mul_cycleLen_ge_card_add_two
  have h2 := H.card_internalFinset_add_cycleLen
  dsimp only [algo1Size]
  omega

/-- **Claim `clm:nbound`** (`main.tex:648-662`): `algo1Size H ≤ ⌈3n/4⌉`. -/
theorem algo1Size_le_three_quarters_ceil [Fintype V] (H : HalinGraph V) :
    algo1Size H ≤ (3 * Fintype.card V + 3) / 4 := by
  have h := four_mul_algo1Size_le_three_mul_card H
  omega

/-- **Theorem `thm:bound1`** (`main.tex:665-670`): For every Halin graph `G` on `n` vertices,
`⌈n/2⌉ ≤ mvc(G) ≤ evc(G) ≤ ⌈3n/4⌉` and Algorithm 1 produces an eternal vertex cover class of
size `k ≤ (3/2) * mvc(G)`. -/
theorem halin_general_bounds [Fintype V] (H : HalinGraph V) :
    (Fintype.card V + 1) / 2 ≤ mvc H.graph ∧
    mvc H.graph ≤ evcNat H.graph ∧
    evcNat H.graph ≤ (3 * Fintype.card V + 3) / 4 ∧
    2 * algo1Size H ≤ 3 * mvc H.graph := by
  have h1 := H.half_ceil_le_mvc
  have h2 := mvc_le_evcNat H.graph
  have h3 := (evcNat_le_algo1Size H).trans (algo1Size_le_three_quarters_ceil H)
  have h4 := four_mul_algo1Size_le_three_mul_card H
  have h5 := H.card_add_one_le_two_mul_mvc
  exact ⟨h1, h2, h3, by omega⟩

/-- Upper bound on the asymptotic parameter `ρ(ℋ) ≤ 3/2` (`main.tex:130, 152, 158`). -/
theorem rho_halin_le_three_halves : rho HalinFamily ≤ 3 / 2 := by
  refine rho_le_of_forall_ratio_le (by norm_num) ?_
  intro q hq _
  induction q using Quotient.ind with
  | _ G =>
    rcases isHalin_iff.mp ((mem_halinFamily_mk G).mp hq) with ⟨H, hG⟩
    have hmvc_eq : UnlabeledGraph.mvc (Quotient.mk finGraphIsoSetoid G) = mvc H.graph := by
      rw [UnlabeledGraph.mvc_mk, hG]
    have hevc_eq : UnlabeledGraph.evc (Quotient.mk finGraphIsoSetoid G) = evcNat H.graph := by
      rw [UnlabeledGraph.evc_mk, hG]
    change (UnlabeledGraph.evc (Quotient.mk finGraphIsoSetoid G) : ℝ) /
      (UnlabeledGraph.mvc (Quotient.mk finGraphIsoSetoid G) : ℝ) ≤ 3 / 2
    rw [hmvc_eq, hevc_eq]
    have hbound := (halin_general_bounds H).2.2.2
    have hevc_le := evcNat_le_algo1Size H
    have h23 : 2 * evcNat H.graph ≤ 3 * mvc H.graph := by omega
    have hmvc_pos : (0 : ℝ) < (mvc H.graph : ℝ) := by
      have h2 := H.two_le_mvc; positivity
    rw [div_le_iff₀ hmvc_pos]
    have hcast : (2 : ℝ) * (evcNat H.graph : ℝ) ≤ (3 : ℝ) * (mvc H.graph : ℝ) := by
      exact_mod_cast h23
    linarith

/-- Wheel exactness (`main.tex:860-862`): if a Halin graph is a wheel (`|int(T)| = 1`),
Algorithm 1 outputs a two-configuration eternal vertex cover class of size `mvc(G)`, so
`evc(G) = mvc(G)`. -/
theorem evcNat_eq_mvc_of_wheel [Fintype V] (H : HalinGraph V)
    (hwheel : H.internalFinset.card = 1) :
    algo1Size H = mvc H.graph ∧ evcNat H.graph = mvc H.graph := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  obtain ⟨S, hSvc, hScard⟩ := exists_isVertexCover_card_eq_mvc H.graph
  obtain ⟨r, hr_int⟩ := H.exists_internal
  have hr_mem : r ∈ H.internalFinset := (H.mem_internalFinset_iff r).mpr hr_int
  have huniq : ∀ w, IsTreeInternal H.tree w → w = r := by
    intro w hw
    exact Finset.card_le_one.mp (le_of_eq hwheel) w ((H.mem_internalFinset_iff w).mpr hw) r hr_mem
  have hradj : ∀ i : ZMod H.cycleLen, H.tree.Adj r (H.cycle i) := by
    intro i
    have h := H.tree_adj_cycleNeighbor i
    rw [huniq _ (H.isTreeInternal_cycleNeighbor i)] at h
    exact h.symm
  have hle : algo1Size H ≤ S.card := by
    rw [algo1Size, hwheel]
    by_cases hrS : r ∈ S
    · let B : Finset (ZMod H.cycleLen) := Finset.univ.filter fun i ↦ H.cycle i ∉ S
      have hB_disj : Disjoint B (B.image (· + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_image.mp hj2 with ⟨i, hi, rfl⟩
        have h1 : H.cycle i ∉ S := (Finset.mem_filter.mp hi).2
        have h2 : H.cycle (i + 1) ∉ S := (Finset.mem_filter.mp hj1).2
        rcases hSvc (H.graph_adj_cycle_succ i) with ha | hb
        · exact h1 ha
        · exact h2 hb
      have h2B : 2 * B.card ≤ H.cycleLen := by
        have h1 : (B ∪ B.image (· + 1)).card ≤ H.cycleLen := by
          calc (B ∪ B.image (· + 1)).card ≤ (Finset.univ : Finset (ZMod H.cycleLen)).card :=
                Finset.card_le_univ _
            _ = H.cycleLen := by rw [Finset.card_univ, ZMod.card]
        rw [Finset.card_union_of_disjoint hB_disj,
          Finset.card_image_of_injective _ (fun a b h ↦ by
            have := congrArg (· - 1) h; simpa using this)] at h1
        omega
      let SL := Finset.univ.filter fun i : ZMod H.cycleLen ↦ H.cycle i ∈ S
      have hSL_B : SL.card + B.card = H.cycleLen := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod H.cycleLen))) (p := fun i ↦ H.cycle i ∈ S)
        simpa [SL, B, ZMod.card] using this
      have hsub : insert r (SL.image H.cycle) ⊆ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hrS
        · rcases Finset.mem_image.mp hw' with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
      have hr_not_img : r ∉ SL.image H.cycle := by
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle i) (hi ▸ hr_int)
      have hcard_le : SL.card + 1 ≤ S.card := by
        calc SL.card + 1 = (SL.image H.cycle).card + 1 := by
              rw [Finset.card_image_of_injective _ H.cycle_injective]
          _ = (insert r (SL.image H.cycle)).card :=
              (Finset.card_insert_of_notMem hr_not_img).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
    · have hsub : H.leafFinset ⊆ S := by
        intro w hw
        obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp ((H.mem_leafFinset_iff w).mp hw)
        rcases hSvc (H.graph_adj_of_tree (hradj i)) with hr | hi
        · exact absurd hr hrS
        · exact hi
      have hcard_le : H.cycleLen ≤ S.card := by
        rw [← H.card_leafFinset]
        exact Finset.card_le_card hsub
      have h3 := H.three_le_cycleLen
      omega
  have h1 : algo1Size H = mvc H.graph :=
    le_antisymm (hle.trans_eq hScard) ((mvc_le_evcNat H.graph).trans (evcNat_le_algo1Size H))
  have h2 : evcNat H.graph = mvc H.graph :=
    le_antisymm ((evcNat_le_algo1Size H).trans_eq h1) (mvc_le_evcNat H.graph)
  exact ⟨h1, h2⟩

/-- **Theorem `thm:improvedboundalgo1`** (`main.tex:689-695`): If a Halin graph `G` on `n`
vertices satisfies (i) `mvc(G) ≥ 9n/16` or (ii) `l ≥ 2n/3`, then Algorithm 1 outputs an eternal
vertex cover class of size `k ≤ (4/3) * mvc(G)` and `evc(G) ≤ (4/3) * mvc(G)`. -/
theorem algo1_four_thirds_of_high_mvc_or_many_leaves [Fintype V] (H : HalinGraph V)
    (hcond : 9 * Fintype.card V ≤ 16 * mvc H.graph ∨ 2 * Fintype.card V ≤ 3 * H.cycleLen) :
    3 * algo1Size H ≤ 4 * mvc H.graph ∧ 3 * evcNat H.graph ≤ 4 * mvc H.graph := by
  have hevc := evcNat_le_algo1Size H
  have hmain : 3 * algo1Size H ≤ 4 * mvc H.graph := by
    rcases hcond with hmvc | hleaves
    · have h43 := four_mul_algo1Size_le_three_mul_card H
      omega
    · have hmvc_lb := H.card_add_one_le_two_mul_mvc
      have hsplit := H.card_internalFinset_add_cycleLen
      dsimp only [algo1Size]
      omega
  exact ⟨hmain, by omega⟩

/-- **Corollary (`main.tex:697-701`)**: If every internal vertex of the underlying tree of a Halin
graph `G` has degree at least `4`, then Algorithm 1 yields an eternal vertex cover class of size
at most `(4/3) * mvc(G)` and `evc(G) ≤ (4/3) * mvc(G)`. -/
theorem algo1_four_thirds_of_internal_deg_ge_four [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj]
    (hdeg : ∀ v : V, IsTreeInternal H.tree v → 4 ≤ H.tree.degree v) :
    3 * algo1Size H ≤ 4 * mvc H.graph ∧ 3 * evcNat H.graph ≤ 4 * mvc H.graph := by
  have hleaves : 2 * Fintype.card V ≤ 3 * H.cycleLen := by
    have h := H.three_mul_cycleLen_ge_two_mul_card_add_two hdeg
    omega
  exact algo1_four_thirds_of_high_mvc_or_many_leaves H (Or.inr hleaves)

end Algorithm1

/-! ### 3. Tightness Remark on `K₄` (`main.tex:672-674`) -/

section CompleteGraphFour

/-- Underlying star tree `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def starTreeFour : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- Adjacency characterization for `starTreeFour`. -/
theorem starTreeFour_adj (u v : Fin 4) :
    starTreeFour.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by rfl

/-- Decidability of adjacency in `starTreeFour`. -/
instance instDecidableRelStarTreeFourAdj : DecidableRel starTreeFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

private def starRotFun : starTreeFour.Dart → starTreeFour.Dart
  | ⟨(0, 1), _⟩ => ⟨(0, 2), Or.inl ⟨rfl, by decide⟩⟩
  | ⟨(0, 2), _⟩ => ⟨(0, 3), Or.inl ⟨rfl, by decide⟩⟩
  | ⟨(0, 3), _⟩ => ⟨(0, 1), Or.inl ⟨rfl, by decide⟩⟩
  | d => d

private def starRotInvFun : starTreeFour.Dart → starTreeFour.Dart
  | ⟨(0, 2), _⟩ => ⟨(0, 1), Or.inl ⟨rfl, by decide⟩⟩
  | ⟨(0, 3), _⟩ => ⟨(0, 2), Or.inl ⟨rfl, by decide⟩⟩
  | ⟨(0, 1), _⟩ => ⟨(0, 3), Or.inl ⟨rfl, by decide⟩⟩
  | d => d

private def starRotPerm : Equiv.Perm starTreeFour.Dart where
  toFun := starRotFun
  invFun := starRotInvFun
  left_inv d := by
    rcases d with ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
      first | (exfalso; rw [starTreeFour_adj] at h; exact absurd h (by decide)) | rfl
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
      first | (exfalso; rw [starTreeFour_adj] at h; exact absurd h (by decide)) | rfl

private lemma starTreeFour_isTree : starTreeFour.IsTree := by
  have hconn : starTreeFour.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; exact ⟨Walk.nil⟩
      · exact ⟨Walk.cons (Or.inl ⟨rfl, hb⟩) Walk.nil⟩
    · by_cases hb : b = 0
      · subst hb; exact ⟨Walk.cons (Or.inr ⟨rfl, ha⟩) Walk.nil⟩
      · exact ⟨Walk.cons (Or.inr ⟨rfl, ha⟩) (Walk.cons (Or.inl ⟨rfl, hb⟩) Walk.nil)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedges : starTreeFour.edgeFinset = {s((0 : Fin 4), 1), s(0, 2), s(0, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starTreeFour_adj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    hedges, Fintype.card_fin]
  decide

private lemma starRotPerm_sameCycle_of_fst_eq (d₁ d₂ : starTreeFour.Dart)
    (hfst : d₁.fst = d₂.fst) : starRotPerm.SameCycle d₁ d₂ := by
  have hstep : ∀ (k : ℕ) (d : starTreeFour.Dart),
      (starRotPerm ^ (k : ℤ)) d = starRotFun^[k] d := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Nat.cast_succ, add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih,
        Function.iterate_succ_apply']
      rfl
  suffices ∃ k : ℕ, starRotFun^[k] d₁ = d₂ by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hstep k, hk]⟩
  rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
  rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
  dsimp only at hfst
  subst hfst
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp only at h₁ h₂ ⊢ <;>
    first
    | (exfalso; rw [starTreeFour_adj] at h₁; exact absurd h₁ (by decide))
    | (exfalso; rw [starTreeFour_adj] at h₂; exact absurd h₂ (by decide))
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩

private lemma starFacePerm_sameCycle (d₁ d₂ : starTreeFour.Dart) :
    (dartRev starTreeFour * starRotPerm).SameCycle d₁ d₂ := by
  let fp := dartRev starTreeFour * starRotPerm
  let fpFun : starTreeFour.Dart → starTreeFour.Dart := fun d ↦ (starRotFun d).symm
  have hstep : ∀ (k : ℕ) (d : starTreeFour.Dart), (fp ^ (k : ℤ)) d = fpFun^[k] d := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Nat.cast_succ, add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih,
        Function.iterate_succ_apply']
      rfl
  let d01 : starTreeFour.Dart := ⟨(0, 1), Or.inl ⟨rfl, by decide⟩⟩
  have hreach : ∀ d : starTreeFour.Dart, fp.SameCycle d01 d := by
    intro d
    suffices ∃ k : ℕ, fpFun^[k] d01 = d by
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by rw [hstep k, hk]⟩
    rcases d with ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
      first
      | (exfalso; rw [starTreeFour_adj] at h; exact absurd h (by decide))
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
  exact (hreach d₁).symm.trans (hreach d₂)

/-- Explicit `HalinGraph (Fin 4)` witness realizing `K₄ = ⊤` (Remark at `main.tex:672-674`). -/
def halinK4 : HalinGraph (Fin 4) where
  tree := starTreeFour
  isTree := starTreeFour_isTree
  no_deg_two v hv := by
    have hv0 : v = 0 := by
      rcases isTreeInternal_iff.mp hv with ⟨w₁, w₂, hne, h1, h2⟩
      by_contra hv0
      have hw₁ : w₁ = 0 := by
        rcases h1 with ⟨h, _⟩ | ⟨rfl, _⟩
        · exact absurd h hv0
        · rfl
      have hw₂ : w₂ = 0 := by
        rcases h2 with ⟨h, _⟩ | ⟨rfl, _⟩
        · exact absurd h hv0
        · rfl
      exact hne (hw₁.trans hw₂.symm)
    subst hv0
    exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exists_internal := ⟨0, isTreeInternal_iff.mpr ⟨1, 2, by decide, by decide, by decide⟩⟩
  rot := mkTreePlanarRotation starTreeFour_isTree starRotPerm
    (fun d ↦ by
      rcases d with ⟨⟨a, b⟩, h⟩
      fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
        first | (exfalso; rw [starTreeFour_adj] at h; exact absurd h (by decide)) | rfl)
    starRotPerm_sameCycle_of_fst_eq
    starFacePerm_sameCycle
  cycleLen := 3
  three_le_cycleLen := le_rfl
  cycle i := ⟨i.val + 1, by have := ZMod.val_lt i; omega⟩
  cycle_injective := by
    intro a b h
    have hval : a.val = b.val := by
      have := congrArg Fin.val h
      dsimp only at this
      omega
    exact ZMod.val_injective 3 hval
  isTreeLeaf_iff_mem_range v := by
    fin_cases v
    · constructor
      · intro hl
        exact absurd (isTreeInternal_iff.mpr ⟨1, 2, by decide, by decide, by decide⟩)
          (not_isTreeInternal_of_isTreeLeaf hl)
      · rintro ⟨i, hi⟩
        have hval := congrArg Fin.val hi
        dsimp only at hval
        omega
    · constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; exact isTreeLeaf_iff.mpr ⟨0, by decide, fun y hy ↦ by
          fin_cases y <;> first | rfl | exact absurd hy (by decide)⟩
    · constructor
      · intro _; exact ⟨1, rfl⟩
      · intro _; exact isTreeLeaf_iff.mpr ⟨0, by decide, fun y hy ↦ by
          fin_cases y <;> first | rfl | exact absurd hy (by decide)⟩
    · constructor
      · intro _; exact ⟨2, rfl⟩
      · intro _; exact isTreeLeaf_iff.mpr ⟨0, by decide, fun y hy ↦ by
          fin_cases y <;> first | rfl | exact absurd hy (by decide)⟩
  cycle_respects_rot i d hd := by
    rw [mkTreePlanarRotation_facePerm]
    let fpFun : starTreeFour.Dart → starTreeFour.Dart := fun x ↦ (starRotFun x).symm
    have hstep1 : ∀ x : starTreeFour.Dart, (dartRev starTreeFour * starRotPerm) x = fpFun x :=
      fun _ ↦ rfl
    have hstep2 : ∀ x : starTreeFour.Dart,
        ((dartRev starTreeFour * starRotPerm) ^ 2) x = fpFun (fpFun x) := fun x ↦ by
      rw [pow_two, Equiv.Perm.mul_apply, hstep1, hstep1]
    rcases d with ⟨⟨a, b⟩, h⟩
    dsimp only at hd
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp only at h hd ⊢ <;>
      first
      | (exfalso; rw [starTreeFour_adj] at h; exact absurd h (by decide))
      | (exfalso; exact absurd hd (by decide))
      | (refine ⟨2, by omega, ?_, fun m hm0 hm2 hleaf ↦ ?_⟩
         · rw [hstep2]; rfl
         · have hm1 : m = 1 := by omega
           subst hm1
           rw [pow_one, hstep1] at hleaf
           change IsTreeLeaf starTreeFour 0 at hleaf
           exact not_isTreeInternal_of_isTreeLeaf hleaf
             (isTreeInternal_iff.mpr ⟨1, 2, by decide, by decide, by decide⟩))

/-- `halinK4.graph` is the complete graph `K₄ = ⊤` on `Fin 4`. -/
theorem halinK4_graph_eq_top : halinK4.graph = (⊤ : SimpleGraph (Fin 4)) := by
  ext u v
  rw [HalinGraph.graph_adj, SimpleGraph.top_adj]
  constructor
  · intro h; exact halinK4.graph.ne_of_adj ((HalinGraph.graph_adj halinK4).mpr h)
  · intro hne
    dsimp only [halinK4]
    fin_cases u <;> fin_cases v
    · exact absurd rfl hne
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact absurd rfl hne
    · exact Or.inr (cycleAdj_iff.mpr ⟨0, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (cycleAdj_iff.mpr ⟨2, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inl (by decide)
    · exact Or.inr (cycleAdj_iff.mpr ⟨0, Or.inr ⟨rfl, rfl⟩⟩)
    · exact absurd rfl hne
    · exact Or.inr (cycleAdj_iff.mpr ⟨1, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl (by decide)
    · exact Or.inr (cycleAdj_iff.mpr ⟨2, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (cycleAdj_iff.mpr ⟨1, Or.inr ⟨rfl, rfl⟩⟩)
    · exact absurd rfl hne

/-- **Remark (`main.tex:672-674`)**: `K₄` is a Halin graph with `mvc(K₄) = evc(K₄) = 3 = 3n/4`,
showing tightness of the `⌈3n/4⌉` upper bound in Theorem `thm:bound1`. -/
theorem isHalin_completeGraph_four_and_evc :
    IsHalin (⊤ : SimpleGraph (Fin 4)) ∧
    mvc (⊤ : SimpleGraph (Fin 4)) = 3 ∧
    evcNat (⊤ : SimpleGraph (Fin 4)) = 3 := by
  have hhalin : IsHalin (⊤ : SimpleGraph (Fin 4)) :=
    isHalin_iff.mpr ⟨halinK4, halinK4_graph_eq_top⟩
  have hmvc : mvc (⊤ : SimpleGraph (Fin 4)) = 3 := by
    have h : (mvc (⊤ : SimpleGraph (Fin 4)) : ℕ∞) = 3 := by
      rw [coe_mvc, SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    exact Nat.cast_injective h
  have hwheel : halinK4.internalFinset.card = 1 := by
    have h := halinK4.card_internalFinset_add_cycleLen
    have hc : halinK4.cycleLen = 3 := rfl
    have hf : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  have hevc : evcNat (⊤ : SimpleGraph (Fin 4)) = 3 := by
    rw [← halinK4_graph_eq_top, (evcNat_eq_mvc_of_wheel halinK4 hwheel).2,
      halinK4_graph_eq_top, hmvc]
  exact ⟨hhalin, hmvc, hevc⟩

end CompleteGraphFour

end Papers.arxiv_2607_23155
