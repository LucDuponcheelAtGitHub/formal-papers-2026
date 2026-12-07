module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "A 910-block
   explicit construction guaranteeing a triple intersection with every $6$-subset of $[60]$",
   arXiv:2602.04867v1, https://arxiv.org/abs/2602.04867v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.Combinatorics.Partition.Restricted
public import Papers.arxiv_2602_04867.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum

/-!
# Three-Group Stars-and-Bars and $(3, 3, 4)$ Split Failure (Section 6)

Formalizes Section 6 (`\label{sec:solutions-x123}`) of Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- Stars-and-bars count `28` for $x_1 + x_2 + x_3 = 6$ via `Combinatorics.weakCompositions 3 6` and
  `Nat.Partition.ncard_weakCompositions_fin`, explicit list `solutionsThreeSixList` of all `28`
  solutions, uniqueness of `[2, 2, 2]` among solutions with all parts `≤ 2`, and the composition
  fraction `27 / 28`.
- The `(3, 3, 4)` split of the `10` base blocks into `part334One` (`18` elements, `9` pairs),
  `part334Two` (`18` elements, `9` pairs), and `part334Three` (`24` elements, `12` pairs).
- The within-group recombined family `blockFamily388` of size `C(9,3) + C(9,3) + C(12,3) = 388`,
  partial coverage whenever some group receives `≥ 3` elements, and explicit failure on
  balanced `(2, 2, 2)` subsets (`not_isInterCovering_blockFamily388`).

## Main declarations

- `solutionsThreeSixList`, `weakCompositions_three_six_eq`, `card_weakCompositions_three_six`,
  `ncard_weakCompositions_three_six`, `mem_weakCompositions_three_six_all_le_two_iff`,
  `compositionSuccessFraction_eq_27_28`
- `part334One`, `part334Two`, `part334Three`, `pair30`, `pairsInBlock`,
  `pairFam334One`, `pairFam334Two`, `pairFam334Three`
- `blockFamily388`, `card_blockFamily388`, `subset_parts_of_mem_blockFamily388`,
  `exists_mem_blockFamily388_of_three_le`, `not_isInterCovering_blockFamily388`

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 6 (`sec:solutions-x123`): all declarations above.

## Formalization notes

None in this module (Section 6's `28` solutions and `388`-block failure are verified accurately).
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Stars-and-Bars Solutions to $x_1 + x_2 + x_3 = 6$ (Section 6) -/

section StarsAndBarsThree

/-- The explicit `28` nonnegative integer solutions to `x₁ + x₂ + x₃ = 6`. -/
def solutionsThreeSixList : Finset (List ℕ) :=
  { [0, 0, 6], [0, 1, 5], [0, 2, 4], [0, 3, 3], [0, 4, 2], [0, 5, 1], [0, 6, 0],
    [1, 0, 5], [1, 1, 4], [1, 2, 3], [1, 3, 2], [1, 4, 1], [1, 5, 0],
    [2, 0, 4], [2, 1, 3], [2, 2, 2], [2, 3, 1], [2, 4, 0],
    [3, 0, 3], [3, 1, 2], [3, 2, 1], [3, 3, 0],
    [4, 0, 2], [4, 1, 1], [4, 2, 0],
    [5, 0, 1], [5, 1, 0],
    [6, 0, 0] }

/-- Definitional unfolding of `solutionsThreeSixList`. -/
theorem solutionsThreeSixList_def :
    solutionsThreeSixList =
      { [0, 0, 6], [0, 1, 5], [0, 2, 4], [0, 3, 3], [0, 4, 2], [0, 5, 1], [0, 6, 0],
        [1, 0, 5], [1, 1, 4], [1, 2, 3], [1, 3, 2], [1, 4, 1], [1, 5, 0],
        [2, 0, 4], [2, 1, 3], [2, 2, 2], [2, 3, 1], [2, 4, 0],
        [3, 0, 3], [3, 1, 2], [3, 2, 1], [3, 3, 0],
        [4, 0, 2], [4, 1, 1], [4, 2, 0],
        [5, 0, 1], [5, 1, 0],
        [6, 0, 0] } := by rfl

/-- Exact equality between `Combinatorics.weakCompositions 3 6` and `solutionsThreeSixList`. -/
theorem weakCompositions_three_six_eq :
    Combinatorics.weakCompositions 3 6 = solutionsThreeSixList := by
  decide

/-- There are `(6 + 3 - 1).choose (3 - 1) = 28` weak compositions of `6` into `3` parts. -/
theorem card_weakCompositions_three_six :
    #(Combinatorics.weakCompositions 3 6) = 28 ∧ (6 + 3 - 1).choose (3 - 1) = 28 := by
  decide

/-- Stars-and-bars count via `Nat.Partition.ncard_weakCompositions_fin`. -/
theorem ncard_weakCompositions_three_six :
    {x : Fin 3 → ℕ | ∑ i, x i = 6}.ncard = 28 := by
  rw [Nat.Partition.ncard_weakCompositions_fin (by omega) 6]
  decide

/-- `[2, 2, 2]` is the unique weak composition in `weakCompositions 3 6` with every part `≤ 2`. -/
theorem mem_weakCompositions_three_six_all_le_two_iff {K : List ℕ}
    (hK : K ∈ Combinatorics.weakCompositions 3 6) :
    (∀ x ∈ K, x ≤ 2) ↔ K = [2, 2, 2] := by
  rw [weakCompositions_three_six_eq, solutionsThreeSixList_def] at hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

/-- Composition fraction: `27` out of `28` solutions to `x₁ + x₂ + x₃ = 6` have a part `≥ 3`. -/
theorem compositionSuccessFraction_eq_27_28 :
    (#((Combinatorics.weakCompositions 3 6).filter fun K ↦ ∃ x ∈ K, 3 ≤ x) : ℚ) /
        #(Combinatorics.weakCompositions 3 6) = 27 / 28 := by
  have hnum : #((Combinatorics.weakCompositions 3 6).filter fun K ↦ ∃ x ∈ K, 3 ≤ x) = 27 := by
    decide
  rw [hnum, card_weakCompositions_three_six.1]
  norm_num

end StarsAndBarsThree

/-! ### 2. The $(3, 3, 4)$ Partition and $388$-Block Failure (Section 6) -/

section Split334

/-- First group of `3` base blocks (`G₁, G₂, G₃`), covering `{1, ..., 18}`. -/
def part334One : Finset ℕ := Finset.Icc 1 18

/-- Second group of `3` base blocks (`G₄, G₅, G₆`), covering `{19, ..., 36}`. -/
def part334Two : Finset ℕ := Finset.Icc 19 36

/-- Third group of `4` base blocks (`G₇, ..., G₁₀`), covering `{37, ..., 60}`. -/
def part334Three : Finset ℕ := Finset.Icc 37 60

/-- Definitional unfolding of `part334One`. -/
theorem part334One_def : part334One = Finset.Icc 1 18 := by rfl

/-- Definitional unfolding of `part334Two`. -/
theorem part334Two_def : part334Two = Finset.Icc 19 36 := by rfl

/-- Definitional unfolding of `part334Three`. -/
theorem part334Three_def : part334Three = Finset.Icc 37 60 := by rfl

@[simp, grind =]
theorem mem_part334One_iff {x : ℕ} : x ∈ part334One ↔ 1 ≤ x ∧ x ≤ 18 := by
  rw [part334One_def, Finset.mem_Icc]

@[simp, grind =]
theorem mem_part334Two_iff {x : ℕ} : x ∈ part334Two ↔ 19 ≤ x ∧ x ≤ 36 := by
  rw [part334Two_def, Finset.mem_Icc]

@[simp, grind =]
theorem mem_part334Three_iff {x : ℕ} : x ∈ part334Three ↔ 37 ≤ x ∧ x ≤ 60 := by
  rw [part334Three_def, Finset.mem_Icc]

@[simp] theorem card_part334One : #part334One = 18 := by decide
@[simp] theorem card_part334Two : #part334Two = 18 := by decide
@[simp] theorem card_part334Three : #part334Three = 24 := by decide

theorem part334One_eq_biUnion_baseBlock :
    part334One = (Finset.univ.filter fun i : Fin 10 ↦ i.1 < 3).biUnion baseBlock := by
  ext x
  simp only [mem_part334One_iff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_baseBlock_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(x - 1) / 6, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩,
    fun ⟨i, hi, h1, h2⟩ ↦ by omega⟩

theorem part334Two_eq_biUnion_baseBlock :
    part334Two = (Finset.univ.filter fun i : Fin 10 ↦ 3 ≤ i.1 ∧ i.1 < 6).biUnion baseBlock := by
  ext x
  simp only [mem_part334Two_iff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_baseBlock_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(x - 1) / 6, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩,
    fun ⟨i, hi, h1, h2⟩ ↦ by omega⟩

theorem part334Three_eq_biUnion_baseBlock :
    part334Three = (Finset.univ.filter fun i : Fin 10 ↦ 6 ≤ i.1).biUnion baseBlock := by
  ext x
  simp only [mem_part334Three_iff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_baseBlock_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(x - 1) / 6, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩,
    fun ⟨i, hi, h1, h2⟩ ↦ by omega⟩

theorem disjoint_part334One_part334Two : Disjoint part334One part334Two := by decide
theorem disjoint_part334One_part334Three : Disjoint part334One part334Three := by decide
theorem disjoint_part334Two_part334Three : Disjoint part334Two part334Three := by decide

theorem part334_union_eq_groundSet :
    part334One ∪ (part334Two ∪ part334Three) = groundSet 60 := by
  rw [part334One_def, part334Two_def, part334Three_def, groundSet_def]
  decide

/-- Pair `{2*i + 1, 2*i + 2}` for `i : Fin 30`, matching the `3` pairs inside each base block. -/
def pair30 (i : Fin 30) : Finset ℕ := {2 * i.1 + 1, 2 * i.1 + 2}

/-- Definitional unfolding of `pair30`. -/
theorem pair30_def (i : Fin 30) : pair30 i = {2 * i.1 + 1, 2 * i.1 + 2} := by rfl

@[simp, grind =]
theorem mem_pair30_iff {i : Fin 30} {x : ℕ} :
    x ∈ pair30 i ↔ x = 2 * i.1 + 1 ∨ x = 2 * i.1 + 2 := by
  simp [pair30_def]

@[simp]
theorem card_pair30 (i : Fin 30) : #(pair30 i) = 2 := by
  rw [pair30_def, Finset.card_pair (by omega)]

theorem pair30_injective : Function.Injective pair30 := by
  intro i j hij
  have hi : 2 * i.1 + 1 ∈ pair30 j := hij ▸ by simp [pair30_def]
  rw [mem_pair30_iff] at hi
  ext; omega

/-- Pair partition of `G_{k+1}` (`k : Fin 10`) into its three pairs. -/
def pairsInBlock (k : Fin 10) : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 30 ↦ i.1 / 3 = k.1).image pair30

/-- Definitional unfolding of `pairsInBlock`. -/
theorem pairsInBlock_def (k : Fin 10) :
    pairsInBlock k = (Finset.univ.filter fun i : Fin 30 ↦ i.1 / 3 = k.1).image pair30 := by rfl

/-- The `9` pairs inside Group 1 (`G₁, G₂, G₃`). -/
def pairFam334One : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 30 ↦ i.1 < 9).image pair30

/-- The `9` pairs inside Group 2 (`G₄, G₅, G₆`). -/
def pairFam334Two : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 30 ↦ 9 ≤ i.1 ∧ i.1 < 18).image pair30

/-- The `12` pairs inside Group 3 (`G₇, ..., G₁₀`). -/
def pairFam334Three : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 30 ↦ 18 ≤ i.1).image pair30

/-- Definitional unfolding of `pairFam334One`. -/
theorem pairFam334One_def :
    pairFam334One = (Finset.univ.filter fun i : Fin 30 ↦ i.1 < 9).image pair30 := by rfl

/-- Definitional unfolding of `pairFam334Two`. -/
theorem pairFam334Two_def :
    pairFam334Two = (Finset.univ.filter fun i : Fin 30 ↦ 9 ≤ i.1 ∧ i.1 < 18).image pair30 :=
  by rfl

/-- Definitional unfolding of `pairFam334Three`. -/
theorem pairFam334Three_def :
    pairFam334Three = (Finset.univ.filter fun i : Fin 30 ↦ 18 ≤ i.1).image pair30 := by rfl

theorem pairwiseDisjoint_pair30_image (s : Finset (Fin 30)) :
    (s.image pair30 : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro P hP Q hQ hPQ
  rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨j, _, rfl⟩
  have hne : i ≠ j := fun h ↦ hPQ (congrArg pair30 h)
  change Disjoint (pair30 i) (pair30 j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_pair30_iff] at hxi hxj
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  omega

theorem card_eq_two_of_mem_pair30_image {s : Finset (Fin 30)} {P : Finset ℕ}
    (hP : P ∈ s.image pair30) : #P = 2 := by
  rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
  exact card_pair30 i

@[simp]
theorem card_pairFam334One : #pairFam334One = 9 := by
  rw [pairFam334One_def, Finset.card_image_of_injective _ pair30_injective]
  decide

@[simp]
theorem card_pairFam334Two : #pairFam334Two = 9 := by
  rw [pairFam334Two_def, Finset.card_image_of_injective _ pair30_injective]
  decide

@[simp]
theorem card_pairFam334Three : #pairFam334Three = 12 := by
  rw [pairFam334Three_def, Finset.card_image_of_injective _ pair30_injective]
  decide

theorem pairwiseDisjoint_pairFam334One :
    (pairFam334One : Set (Finset ℕ)).PairwiseDisjoint id :=
  pairwiseDisjoint_pair30_image _

theorem pairwiseDisjoint_pairFam334Two :
    (pairFam334Two : Set (Finset ℕ)).PairwiseDisjoint id :=
  pairwiseDisjoint_pair30_image _

theorem pairwiseDisjoint_pairFam334Three :
    (pairFam334Three : Set (Finset ℕ)).PairwiseDisjoint id :=
  pairwiseDisjoint_pair30_image _

theorem card_eq_two_of_mem_pairFam334One {P : Finset ℕ} (hP : P ∈ pairFam334One) : #P = 2 :=
  card_eq_two_of_mem_pair30_image hP

theorem card_eq_two_of_mem_pairFam334Two {P : Finset ℕ} (hP : P ∈ pairFam334Two) : #P = 2 :=
  card_eq_two_of_mem_pair30_image hP

theorem card_eq_two_of_mem_pairFam334Three {P : Finset ℕ} (hP : P ∈ pairFam334Three) : #P = 2 :=
  card_eq_two_of_mem_pair30_image hP

private lemma biUnion_image_pair30_eq_Icc {a b : ℕ} (hab : a < b) (hb : b ≤ 30)
    (s : Finset (Fin 30)) (hs : ∀ i : Fin 30, i ∈ s ↔ a ≤ i.1 ∧ i.1 < b) :
    (s.image pair30).biUnion id = Finset.Icc (2 * a + 1) (2 * b) := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, hs, Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    rw [mem_pair30_iff] at hx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨pair30 ⟨(x - 1) / 2, by omega⟩,
      ⟨⟨(x - 1) / 2, by omega⟩, by dsimp only; omega, rfl⟩, ?_⟩
    rw [mem_pair30_iff]
    dsimp only; omega

theorem biUnion_pairFam334One_eq : pairFam334One.biUnion id = part334One := by
  rw [pairFam334One_def, part334One_def]
  exact biUnion_image_pair30_eq_Icc (a := 0) (b := 9) (by decide) (by decide) _ fun i ↦ by
    simp

theorem biUnion_pairFam334Two_eq : pairFam334Two.biUnion id = part334Two := by
  rw [pairFam334Two_def, part334Two_def]
  exact biUnion_image_pair30_eq_Icc (a := 9) (b := 18) (by decide) (by decide) _ fun i ↦ by
    simp

theorem biUnion_pairFam334Three_eq : pairFam334Three.biUnion id = part334Three := by
  rw [pairFam334Three_def, part334Three_def]
  exact biUnion_image_pair30_eq_Icc (a := 18) (b := 30) (by decide) (by decide) _ fun i ↦ by
    simp [i.2]

theorem biUnion_pairsInBlock_eq (k : Fin 10) : (pairsInBlock k).biUnion id = baseBlock k := by
  rw [pairsInBlock_def, baseBlock_def]
  have h6 : 6 * k.1 + 6 = 2 * (3 * k.1 + 3) := by omega
  have h1 : 6 * k.1 + 1 = 2 * (3 * k.1) + 1 := by omega
  rw [h1, h6]
  exact biUnion_image_pair30_eq_Icc (a := 3 * k.1) (b := 3 * k.1 + 3) (by omega) (by omega) _
    fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega

/-- The `388`-block family obtained by within-group `3`-pair recombinations under the `(3,3,4)`
split of the `10` base blocks. -/
def blockFamily388 : Finset (Finset ℕ) :=
  Finset.pairTriples pairFam334One ∪
    (Finset.pairTriples pairFam334Two ∪ Finset.pairTriples pairFam334Three)

/-- Definitional unfolding of `blockFamily388`. -/
theorem blockFamily388_def :
    blockFamily388 =
      Finset.pairTriples pairFam334One ∪
        (Finset.pairTriples pairFam334Two ∪ Finset.pairTriples pairFam334Three) := by rfl

theorem blockFamily388_subset_powersetCard :
    blockFamily388 ⊆ (groundSet 60).powersetCard 6 := by
  have h1 : Finset.pairTriples pairFam334One ⊆ part334One.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334One_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334One hQ⟩)
      pairwiseDisjoint_pairFam334One
  have h2 : Finset.pairTriples pairFam334Two ⊆ part334Two.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Two_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Two hQ⟩)
      pairwiseDisjoint_pairFam334Two
  have h3 : Finset.pairTriples pairFam334Three ⊆ part334Three.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Three_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Three hQ⟩)
      pairwiseDisjoint_pairFam334Three
  rw [blockFamily388_def, ← part334_union_eq_groundSet]
  exact Finset.union_subset
    (h1.trans (Finset.powersetCard_mono Finset.subset_union_left))
    (Finset.union_subset
      (h2.trans (Finset.powersetCard_mono
        (Finset.subset_union_left.trans Finset.subset_union_right)))
      (h3.trans (Finset.powersetCard_mono
        (Finset.subset_union_right.trans Finset.subset_union_right))))

/-- Cardinality of the `(3,3,4)` within-group construction:
`C(9, 3) + C(9, 3) + C(12, 3) = 84 + 84 + 220 = 388`. -/
theorem card_blockFamily388 : #blockFamily388 = 388 := by
  have h1 : Finset.pairTriples pairFam334One ⊆ part334One.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334One_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334One hQ⟩)
      pairwiseDisjoint_pairFam334One
  have h2 : Finset.pairTriples pairFam334Two ⊆ part334Two.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Two_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Two hQ⟩)
      pairwiseDisjoint_pairFam334Two
  have h3 : Finset.pairTriples pairFam334Three ⊆ part334Three.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Three_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Three hQ⟩)
      pairwiseDisjoint_pairFam334Three
  have hd23 : Disjoint (Finset.pairTriples pairFam334Two) (Finset.pairTriples pairFam334Three) := by
    rw [Finset.disjoint_left]
    intro B hB₂ hB₃
    have hs₂ := (Finset.mem_powersetCard.mp (h2 hB₂)).1
    have hs₃ := (Finset.mem_powersetCard.mp (h3 hB₃)).1
    have hc := (Finset.mem_powersetCard.mp (h2 hB₂)).2
    have hemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp disjoint_part334Two_part334Three (hs₂ hx) (hs₃ hx)).elim
    rw [hemp, Finset.card_empty] at hc
    omega
  have hd12 : Disjoint (Finset.pairTriples pairFam334One) (Finset.pairTriples pairFam334Two) := by
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    have hs₁ := (Finset.mem_powersetCard.mp (h1 hB₁)).1
    have hs₂ := (Finset.mem_powersetCard.mp (h2 hB₂)).1
    have hc := (Finset.mem_powersetCard.mp (h1 hB₁)).2
    have hemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp disjoint_part334One_part334Two (hs₁ hx) (hs₂ hx)).elim
    rw [hemp, Finset.card_empty] at hc
    omega
  have hd13 :
      Disjoint (Finset.pairTriples pairFam334One) (Finset.pairTriples pairFam334Three) := by
    rw [Finset.disjoint_left]
    intro B hB₁ hB₃
    have hs₁ := (Finset.mem_powersetCard.mp (h1 hB₁)).1
    have hs₃ := (Finset.mem_powersetCard.mp (h3 hB₃)).1
    have hc := (Finset.mem_powersetCard.mp (h1 hB₁)).2
    have hemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp disjoint_part334One_part334Three (hs₁ hx) (hs₃ hx)).elim
    rw [hemp, Finset.card_empty] at hc
    omega
  rw [blockFamily388_def,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
    Finset.card_union_of_disjoint hd23,
    Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFam334One h)
      pairwiseDisjoint_pairFam334One,
    Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFam334Two h)
      pairwiseDisjoint_pairFam334Two,
    Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFam334Three h)
      pairwiseDisjoint_pairFam334Three,
    card_pairFam334One, card_pairFam334Two, card_pairFam334Three]
  decide

/-- Every block in `blockFamily388` lies inside one of `part334One`, `part334Two`, or
`part334Three`. -/
theorem subset_parts_of_mem_blockFamily388 {B : Finset ℕ} (hB : B ∈ blockFamily388) :
    B ⊆ part334One ∨ B ⊆ part334Two ∨ B ⊆ part334Three := by
  rw [blockFamily388_def, Finset.mem_union, Finset.mem_union] at hB
  rcases hB with hB1 | hB2 | hB3
  · left
    exact (Finset.mem_powersetCard.mp (Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334One_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334One hQ⟩)
      pairwiseDisjoint_pairFam334One hB1)).1
  · right; left
    exact (Finset.mem_powersetCard.mp (Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Two_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Two hQ⟩)
      pairwiseDisjoint_pairFam334Two hB2)).1
  · right; right
    exact (Finset.mem_powersetCard.mp (Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨biUnion_pairFam334Three_eq ▸ Finset.subset_biUnion_of_mem id hQ,
        card_eq_two_of_mem_pairFam334Three hQ⟩)
      pairwiseDisjoint_pairFam334Three hB3)).1

/-- Any `6`-subset `S` placing at least `3` elements in one of `part334One`, `part334Two`, or
`part334Three` meets some block of `blockFamily388` in at least `3` elements. -/
theorem exists_mem_blockFamily388_of_three_le {S : Finset ℕ}
    (hpart : 3 ≤ #(S ∩ part334One) ∨ 3 ≤ #(S ∩ part334Two) ∨ 3 ≤ #(S ∩ part334Three)) :
    ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B) := by
  rcases hpart with h1 | h2 | h3
  · obtain ⟨T, hTS, hTcard⟩ := (S ∩ part334One).exists_subset_card_eq h1
    obtain ⟨B, hB, hTB⟩ := Finset.exists_mem_pairTriples_inter_ge_three
      pairwiseDisjoint_pairFam334One (by rw [card_pairFam334One]; decide)
      (biUnion_pairFam334One_eq ▸ hTS.trans Finset.inter_subset_right) hTcard.ge
    exact ⟨B, by rw [blockFamily388_def]; exact Finset.mem_union_left _ hB,
      hTB.trans (Finset.card_le_card
        (Finset.inter_subset_inter_right (hTS.trans Finset.inter_subset_left)))⟩
  · obtain ⟨T, hTS, hTcard⟩ := (S ∩ part334Two).exists_subset_card_eq h2
    obtain ⟨B, hB, hTB⟩ := Finset.exists_mem_pairTriples_inter_ge_three
      pairwiseDisjoint_pairFam334Two (by rw [card_pairFam334Two]; decide)
      (biUnion_pairFam334Two_eq ▸ hTS.trans Finset.inter_subset_right) hTcard.ge
    exact ⟨B,
      by rw [blockFamily388_def]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hB),
      hTB.trans (Finset.card_le_card
        (Finset.inter_subset_inter_right (hTS.trans Finset.inter_subset_left)))⟩
  · obtain ⟨T, hTS, hTcard⟩ := (S ∩ part334Three).exists_subset_card_eq h3
    obtain ⟨B, hB, hTB⟩ := Finset.exists_mem_pairTriples_inter_ge_three
      pairwiseDisjoint_pairFam334Three (by rw [card_pairFam334Three]; decide)
      (biUnion_pairFam334Three_eq ▸ hTS.trans Finset.inter_subset_right) hTcard.ge
    exact ⟨B,
      by rw [blockFamily388_def]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hB),
      hTB.trans (Finset.card_le_card
        (Finset.inter_subset_inter_right (hTS.trans Finset.inter_subset_left)))⟩

/-- Failure of the `388`-block `(3,3,4)` construction on balanced `(2,2,2)` subsets. -/
theorem not_isInterCovering_blockFamily388 :
    ∃ S ∈ (groundSet 60).powersetCard 6,
      #(S ∩ part334One) = 2 ∧ #(S ∩ part334Two) = 2 ∧ #(S ∩ part334Three) = 2 ∧
        (∀ B ∈ blockFamily388, #(S ∩ B) ≤ 2) ∧
        ¬ Finset.IsInterCovering (groundSet 60) 6 3 blockFamily388 := by
  let S : Finset ℕ := {1, 2, 19, 20, 37, 38}
  have hS : S ∈ (groundSet 60).powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by decide⟩
    rw [mem_groundSet_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h1 : #(S ∩ part334One) = 2 := by decide
  have h2 : #(S ∩ part334Two) = 2 := by decide
  have h3 : #(S ∩ part334Three) = 2 := by decide
  have hle : ∀ B ∈ blockFamily388, #(S ∩ B) ≤ 2 := by
    intro B hB
    rcases subset_parts_of_mem_blockFamily388 hB with hB1 | hB2 | hB3
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB1)).trans_eq h1
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB2)).trans_eq h2
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB3)).trans_eq h3
  refine ⟨S, hS, h1, h2, h3, hle, fun hcov ↦ ?_⟩
  obtain ⟨B, hB, hSB⟩ := (Finset.isInterCovering_iff.mp hcov).2 S hS
  have := hle B hB
  omega

end Split334

end Papers.arxiv_2602_04867
