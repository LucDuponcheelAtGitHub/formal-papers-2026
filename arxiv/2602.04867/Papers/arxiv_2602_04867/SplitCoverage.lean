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

public import Papers.arxiv_2602_04867.Split334

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-Group Augmentation Refutation, Repaired $793$-Block Cover, and Exact $388$-Block Probability

Formalizes the Visualization section (`(2,2,2)` and the $828$-block claim), the Conclusion /
Appendix B probability claim for `blockFamily388`, and the Introduction line 95 numerical
expressions in Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- **Visualization / $828$-block refutation**: general refutation showing that adding ANY two
  `4`-block (`12`-pair) recombinations to `blockFamily388` still fails `(6, 3)`-intersection
  covering on `groundSet 60` (`not_isInterCovering_aug334_any_two_fourBlocks`), deduced as special
  cases for both Group 1 + Group 2 (`not_isInterCovering_aug334_groupOne_two`) and Group 2 +
  Group 3 (`not_isInterCovering_aug334_groupTwo_groupThree`) readings, together with the repaired
  three-block augmentation combining Group 1 with all three Group 2 blocks
  (`isInterCovering_aug334_allThree`, having exact cardinality `793`).
- **Exact uniform success probability of `blockFamily388`**: characterization `coveredBy388_iff`,
  exact count `6,460,884` of uncovered `(2,2,2)` subsets (`card_uncoveredBy388`), `43,602,976`
  covered subsets (`card_coveredBy388`), and uniform probability `10900744 / 12515965 ≠ 27 / 28`
  (`successProb388_ne_27_28`).
- **Introduction line 95 arithmetic notes**: exact verification of `388 + 6 * C(9,3) = 892`,
  `388 + 2 * C(12,3) = 828`, and `C(15,3) + 388 = 843` alongside `6 * C(9,3) = 504 ≠ 892` and
  `2 * C(12,3) = 440 ≠ 828` (`intro_eq_arithmetic_notes`).

## Main declarations

- `not_isInterCovering_aug334_any_two_fourBlocks`, `not_isInterCovering_aug334_groupOne_two`,
  `not_isInterCovering_aug334_groupTwo_groupThree`, `isInterCovering_aug334_allThree`
- `coveredBy388_iff`, `card_uncoveredBy388`, `card_coveredBy388`, `successProb388_ne_27_28`
- `intro_eq_arithmetic_notes`

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 1, line 95: `intro_eq_arithmetic_notes`.
- Visualization (lines 375–420) & Section 8 / Appendix B (lines 488, 574):
  `not_isInterCovering_aug334_any_two_fourBlocks`, `not_isInterCovering_aug334_groupOne_two`,
  `not_isInterCovering_aug334_groupTwo_groupThree`, `isInterCovering_aug334_allThree`,
  `card_uncoveredBy388`, `card_coveredBy388`, `successProb388_ne_27_28`.

## Formalization notes

1. Lines 408–419 and line 488 claim that augmenting the `388`-block `(3,3,4)` family by twice
   forming `4`-block (`12`-pair) recombinations (`828` blocks) guarantees `(eq:triple)`. Every
   such two-recombination augmentation fails for a `(2,2,2)` subset meeting each chosen `4`-block
   subset in at most one base block; combining all three blocks of Group 2 with Group 1 succeeds
   with exact cardinality `388 + 3 * (220 - 85) = 793`.
2. Lines 488 and 574 state that the `388`-block construction has success probability `27/28`,
   confusing the composition fraction (`27` of `28`) with the uniform probability over `6`-subsets
   (`43,602,976 / 50,063,860 = 10,900,744 / 12,515,965 ≠ 27/28`).
3. Line 95 writes `6 * C(9,3) = 892` and `2 * C(12,3) = 828`, omitting the `388 +` summand
   (`6 * 84 = 504`, `2 * 220 = 440`).
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Visualization / 828-Block Refutation and Repaired 3-Augmentation -/

section Visualization828Refutation

private def grp334One : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ i.1 < 3
private def grp334Two : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ 3 ≤ i.1 ∧ i.1 < 6
private def grp334Three : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ 6 ≤ i.1
private lemma disjoint_grp334One_grp334Two : Disjoint grp334One grp334Two := by decide
private lemma disjoint_grp334One_grp334Three : Disjoint grp334One grp334Three := by decide
private lemma disjoint_grp334Two_grp334Three : Disjoint grp334Two grp334Three := by decide

private lemma ind_le_one (S : Finset (Fin 10)) (x : Fin 10) : (if x ∈ S then 1 else 0) ≤ 1 := by
  split_ifs <;> decide

private lemma exists_not_union_of_subset_inter {I J A B : Finset (Fin 10)}
    (hI : #I = 4) (hJ : #J = 4) (hAB : Disjoint A B) (hA : 3 ≤ #A) (hB : 3 ≤ #B)
    (hAIJ : A ⊆ I ∩ J) : ∃ y ∈ B, y ∉ I ∪ J := by
  by_contra h; push Not at h
  have hBsub : B ⊆ (I \ A) ∪ (J \ A) := fun y hy ↦ by
    rcases Finset.mem_union.mp (h y hy) with hyI | hyJ
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨hyI, fun hyA ↦ Finset.disjoint_left.mp hAB hyA hy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨hyJ, fun hyA ↦ Finset.disjoint_left.mp hAB hyA hy⟩)
  have hle : #B ≤ 2 := (Finset.card_le_card hBsub).trans ((Finset.card_union_le _ _).trans (by
    rw [Finset.card_sdiff_of_subset (hAIJ.trans Finset.inter_subset_left),
      Finset.card_sdiff_of_subset (hAIJ.trans Finset.inter_subset_right)]; omega))
  omega

private lemma exists_witness_of_sub_inter {I J G A B : Finset (Fin 10)}
    (hI : #I = 4) (hJ : #J = 4) (hGA : Disjoint G A) (hGB : Disjoint G B)
    (hG : 3 ≤ #G) (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hGIJ : G ⊆ I ∩ J) :
    ∃ g ∈ G, ∃ a ∈ A, ∃ b ∈ B,
      (if g ∈ I then 1 else 0) + (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 ∧
      (if g ∈ J then 1 else 0) + (if a ∈ J then 1 else 0) + (if b ∈ J then 1 else 0) ≤ 1 := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < #G)
  obtain ⟨a, ha, hau⟩ := exists_not_union_of_subset_inter hI hJ hGA hG hA hGIJ
  obtain ⟨b, hb, hbu⟩ := exists_not_union_of_subset_inter hI hJ hGB hG hB hGIJ
  exact ⟨g, hg, a, ha, b, hb,
    by simpa [show a ∉ I from fun h ↦ hau (Finset.mem_union_left _ h),
      show b ∉ I from fun h ↦ hbu (Finset.mem_union_left _ h)] using ind_le_one I g,
    by simpa [show a ∉ J from fun h ↦ hau (Finset.mem_union_right _ h),
      show b ∉ J from fun h ↦ hbu (Finset.mem_union_right _ h)] using ind_le_one J g⟩

private lemma exists_pair_in_two_groups {I J A B : Finset (Fin 10)}
    (hI : #I = 4) (hJ : #J = 4) (hAB : Disjoint A B) (hA : 3 ≤ #A) (hB : 3 ≤ #B)
    (hnotA : ¬ A ⊆ I ∩ J) (hnotB : ¬ B ⊆ I ∩ J) :
    ∃ a ∈ A, ∃ b ∈ B,
      (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 ∧
      (if a ∈ J then 1 else 0) + (if b ∈ J then 1 else 0) ≤ 1 := by
  obtain ⟨a₀, ha₀A, ha₀_ij⟩ := Finset.not_subset.mp hnotA
  obtain ⟨b₀, hb₀B, hb₀_ij⟩ := Finset.not_subset.mp hnotB
  by_cases hok : (if a₀ ∈ I then 1 else 0) + (if b₀ ∈ I then 1 else 0) ≤ 1 ∧
      (if a₀ ∈ J then 1 else 0) + (if b₀ ∈ J then 1 else 0) ≤ 1
  · exact ⟨a₀, ha₀A, b₀, hb₀B, hok⟩
  · have h6 : 6 ≤ #(A ∪ B) := by rw [Finset.card_union_of_disjoint hAB]; omega
    by_cases hbothI : a₀ ∈ I ∧ b₀ ∈ I
    · have hnotJ {u} (huI : u ∈ I) (hu_ij : u ∉ I ∩ J) : u ∉ J :=
        fun h ↦ hu_ij (Finset.mem_inter.mpr ⟨huI, h⟩)
      obtain ⟨x, hxAB, hxI⟩ := Finset.not_subset.mp
        (fun h : A ∪ B ⊆ I ↦ by have := (Finset.card_le_card h).trans_eq hI; omega)
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact ⟨x, hxA, b₀, hb₀B, by simp [hxI, hbothI.2],
          by simpa [hnotJ hbothI.2 hb₀_ij] using ind_le_one J x⟩
      · exact ⟨a₀, ha₀A, x, hxB, by simp [hbothI.1, hxI],
          by simpa [hnotJ hbothI.1 ha₀_ij] using ind_le_one J x⟩
    · have hbothJ : a₀ ∈ J ∧ b₀ ∈ J := by
        by_cases ha₀I : a₀ ∈ I <;> by_cases hb₀I : b₀ ∈ I <;>
          by_cases ha₀J : a₀ ∈ J <;> by_cases hb₀J : b₀ ∈ J <;> simp_all
      have hnotI {u} (huJ : u ∈ J) (hu_ij : u ∉ I ∩ J) : u ∉ I :=
        fun h ↦ hu_ij (Finset.mem_inter.mpr ⟨h, huJ⟩)
      obtain ⟨x, hxAB, hxJ⟩ := Finset.not_subset.mp
        (fun h : A ∪ B ⊆ J ↦ by have := (Finset.card_le_card h).trans_eq hJ; omega)
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact ⟨x, hxA, b₀, hb₀B, by simpa [hnotI hbothJ.2 hb₀_ij] using ind_le_one I x,
          by simp [hxJ, hbothJ.2]⟩
      · exact ⟨a₀, ha₀A, x, hxB, by simpa [hnotI hbothJ.1 ha₀_ij] using ind_le_one I x,
          by simp [hbothJ.1, hxJ]⟩

private lemma exists_witness_in_groups {I J : Finset (Fin 10)} (hI : #I = 4) (hJ : #J = 4) :
    ∃ w₁ ∈ grp334One, ∃ w₂ ∈ grp334Two, ∃ w₃ ∈ grp334Three,
      (if w₁ ∈ I then 1 else 0) + (if w₂ ∈ I then 1 else 0) + (if w₃ ∈ I then 1 else 0) ≤ 1 ∧
      (if w₁ ∈ J then 1 else 0) + (if w₂ ∈ J then 1 else 0) + (if w₃ ∈ J then 1 else 0) ≤ 1 := by
  by_cases h1 : grp334One ⊆ I ∩ J
  · exact exists_witness_of_sub_inter hI hJ disjoint_grp334One_grp334Two
      disjoint_grp334One_grp334Three (by decide) (by decide) (by decide) h1
  · by_cases h2 : grp334Two ⊆ I ∩ J
    · obtain ⟨w₂, hw₂, w₁, hw₁, w₃, hw₃, hI', hJ'⟩ := exists_witness_of_sub_inter hI hJ
        disjoint_grp334One_grp334Two.symm disjoint_grp334Two_grp334Three
        (by decide) (by decide) (by decide) h2
      exact ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, by omega, by omega⟩
    · by_cases h3 : grp334Three ⊆ I ∩ J
      · obtain ⟨w₃, hw₃, w₁, hw₁, w₂, hw₂, hI', hJ'⟩ := exists_witness_of_sub_inter hI hJ
          disjoint_grp334One_grp334Three.symm disjoint_grp334Two_grp334Three.symm
          (by decide) (by decide) (by decide) h3
        exact ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, by omega, by omega⟩
      · obtain ⟨w₀, _, hw₀u⟩ := Finset.not_subset.mp
          (fun hsub : (Finset.univ : Finset (Fin 10)) ⊆ I ∪ J ↦ by
            have h1' := Finset.card_le_card hsub
            have h2' := Finset.card_union_le I J
            have h3' : #(Finset.univ : Finset (Fin 10)) = 10 := by decide
            omega)
        have hw₀I : w₀ ∉ I := fun h ↦ hw₀u (Finset.mem_union_left _ h)
        have hw₀J : w₀ ∉ J := fun h ↦ hw₀u (Finset.mem_union_right _ h)
        have hw₀_grp : w₀ ∈ grp334One ∨ w₀ ∈ grp334Two ∨ w₀ ∈ grp334Three := by
          simp only [grp334One, grp334Two, grp334Three, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        rcases hw₀_grp with hw₀1 | hw₀2 | hw₀3
        · obtain ⟨w₂, hw₂, w₃, hw₃, _, _⟩ := exists_pair_in_two_groups hI hJ
            disjoint_grp334Two_grp334Three (by decide) (by decide) h2 h3
          exact ⟨w₀, hw₀1, w₂, hw₂, w₃, hw₃, by simp [hw₀I]; omega, by simp [hw₀J]; omega⟩
        · obtain ⟨w₁, hw₁, w₃, hw₃, _, _⟩ := exists_pair_in_two_groups hI hJ
            disjoint_grp334One_grp334Three (by decide) (by decide) h1 h3
          exact ⟨w₁, hw₁, w₀, hw₀2, w₃, hw₃, by simp [hw₀I]; omega, by simp [hw₀J]; omega⟩
        · obtain ⟨w₁, hw₁, w₂, hw₂, _, _⟩ := exists_pair_in_two_groups hI hJ
            disjoint_grp334One_grp334Two (by decide) (by decide) h1 h2
          exact ⟨w₁, hw₁, w₂, hw₂, w₀, hw₀3, by simp [hw₀I]; omega, by simp [hw₀J]; omega⟩

/-- General refutation of the Visualization $828$-block claim: for ANY two `4`-element subsets
`I, J` of `Fin 10` (`4` base blocks / `12` pairs each), augmenting `blockFamily388` by
`pairTriples (I.biUnion pairsInBlock)` and `pairTriples (J.biUnion pairsInBlock)` still fails to
guarantee a triple intersection with every `6`-subset of `groundSet 60`. -/
theorem not_isInterCovering_aug334_any_two_fourBlocks
    (I J : Finset (Fin 10)) (hI : #I = 4) (hJ : #J = 4) :
    let ℱ : Finset (Finset ℕ) :=
      blockFamily388 ∪
        Finset.pairTriples (I.biUnion pairsInBlock) ∪
        Finset.pairTriples (J.biUnion pairsInBlock)
    ¬ Finset.IsInterCovering (groundSet 60) 6 3 ℱ := by
  intro ℱ hcov
  obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hwI, hwJ⟩ := exists_witness_in_groups hI hJ
  simp only [grp334One, grp334Two, grp334Three, Finset.mem_filter, Finset.mem_univ,
    true_and] at hw₁ hw₂ hw₃
  let A (w : Fin 10) : Finset ℕ := {6 * w.1 + 1, 6 * w.1 + 2}
  have hAcard (w : Fin 10) : #(A w) = 2 := Finset.card_pair (by omega)
  let S : Finset ℕ := A w₁ ∪ (A w₂ ∪ A w₃)
  have hd23 : Disjoint (A w₂) (A w₃) := Finset.disjoint_left.mpr fun x h2 h3 ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at h2 h3; omega
  have hd1_23 : Disjoint (A w₁) (A w₂ ∪ A w₃) := Finset.disjoint_left.mpr fun x h1 h23 ↦ by
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h23; omega
  have hS : S ∈ (groundSet 60).powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [S, A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_groundSet_iff]; rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> omega
    · rw [Finset.card_union_of_disjoint hd1_23, Finset.card_union_of_disjoint hd23,
        hAcard, hAcard, hAcard]
  obtain ⟨B, hB, hSB⟩ := (Finset.isInterCovering_iff.mp hcov).2 S hS
  have hSG_eq (U : Finset ℕ) (w : Fin 10) (hiff : ∀ x, x ∈ S ∩ U ↔ x ∈ A w) : #(S ∩ U) = 2 := by
    rw [Finset.ext hiff, hAcard]
  have hS_G1 := hSG_eq part334One w₁ fun x ↦ by
    simp only [S, A, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_part334One_iff]; omega
  have hS_G2 := hSG_eq part334Two w₂ fun x ↦ by
    simp only [S, A, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_part334Two_iff]; omega
  have hS_G3 := hSG_eq part334Three w₃ fun x ↦ by
    simp only [S, A, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_part334Three_iff]; omega
  have hS_aug (X : Finset (Fin 10))
      (hwX : (if w₁ ∈ X then 1 else 0) + (if w₂ ∈ X then 1 else 0) +
        (if w₃ ∈ X then 1 else 0) ≤ 1)
      (hBX : B ∈ Finset.pairTriples (X.biUnion pairsInBlock)) : #(S ∩ B) ≤ 2 := by
    have hBsub : B ⊆ X.biUnion baseBlock := by
      rw [Finset.mem_pairTriples] at hBX; rcases hBX with ⟨T, hT, rfl⟩
      rw [Finset.biUnion_subset]; intro P hPT
      rcases Finset.mem_biUnion.mp ((Finset.mem_powersetCard.mp hT).1 hPT) with ⟨m, hmX, hPm⟩
      exact (biUnion_pairsInBlock_eq m ▸ Finset.subset_biUnion_of_mem id hPm).trans
        (Finset.subset_biUnion_of_mem baseBlock hmX)
    let C (w : Fin 10) : Finset ℕ := if w ∈ X then A w else ∅
    have hCcard (w : Fin 10) : #(C w) = if w ∈ X then 2 else 0 := by
      dsimp only [C]; split_ifs with hw <;> simp [hAcard]
    have hsubC : S ∩ X.biUnion baseBlock ⊆ C w₁ ∪ (C w₂ ∪ C w₃) := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxS, hxX⟩
      rcases Finset.mem_biUnion.mp hxX with ⟨m, hmX, hxm⟩; rw [mem_baseBlock_iff] at hxm
      simp only [S, Finset.mem_union] at hxS
      rcases hxS with h1 | h2 | h3
      · have h1' := h1; simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1'
        have hm : m = w₁ := Fin.ext (by omega); subst hm
        exact Finset.mem_union_left _ (by simp [C, hmX, h1])
      · have h2' := h2; simp only [A, Finset.mem_insert, Finset.mem_singleton] at h2'
        have hm : m = w₂ := Fin.ext (by omega); subst hm
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [C, hmX, h2]))
      · have h3' := h3; simp only [A, Finset.mem_insert, Finset.mem_singleton] at h3'
        have hm : m = w₃ := Fin.ext (by omega); subst hm
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [C, hmX, h3]))
    calc #(S ∩ B) ≤ #(S ∩ X.biUnion baseBlock) :=
          Finset.card_le_card (Finset.inter_subset_inter_left hBsub)
      _ ≤ #(C w₁ ∪ (C w₂ ∪ C w₃)) := Finset.card_le_card hsubC
      _ ≤ #(C w₁) + (#(C w₂) + #(C w₃)) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 2 := by
        rw [hCcard, hCcard, hCcard]
        by_cases h1 : w₁ ∈ X <;> by_cases h2 : w₂ ∈ X <;> by_cases h3 : w₃ ∈ X <;>
          simp [h1, h2, h3] at hwX ⊢
  have hle2 : #(S ∩ B) ≤ 2 := by
    simp only [ℱ, Finset.mem_union] at hB
    rcases hB with (hB388 | hBI) | hBJ
    · rcases subset_parts_of_mem_blockFamily388 hB388 with h1 | h2 | h3
      · exact (Finset.card_le_card (Finset.inter_subset_inter_left h1)).trans_eq hS_G1
      · exact (Finset.card_le_card (Finset.inter_subset_inter_left h2)).trans_eq hS_G2
      · exact (Finset.card_le_card (Finset.inter_subset_inter_left h3)).trans_eq hS_G3
    · exact hS_aug I hwI hBI
    · exact hS_aug J hwJ hBJ
  omega

private lemma grp334One_biUnion_pairsInBlock : grp334One.biUnion pairsInBlock = pairFam334One := by
  ext P; simp only [grp334One, pairsInBlock_def, pairFam334One_def, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨_, _, r, hr, h⟩ ↦ ⟨r, by omega, h⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨⟨r.1 / 3, by omega⟩, by dsimp only; omega, r, rfl, h⟩⟩

/-- For ANY two blocks `i, j` chosen from Group 2 (`{G₄, G₅, G₆}`) and combined separately with
`pairFam334One`, adding those two `pairTriples` families to `blockFamily388` still fails to
guarantee a triple intersection with every `6`-subset of `groundSet 60`. -/
theorem not_isInterCovering_aug334_groupOne_two (i j : Fin 10)
    (hi : 3 ≤ i.1 ∧ i.1 < 6) (hj : 3 ≤ j.1 ∧ j.1 < 6) :
    let ℱ : Finset (Finset ℕ) :=
      blockFamily388 ∪
        Finset.pairTriples (pairFam334One ∪ pairsInBlock i) ∪
        Finset.pairTriples (pairFam334One ∪ pairsInBlock j)
    ¬ Finset.IsInterCovering (groundSet 60) 6 3 ℱ := by
  have hcard4 (m : Fin 10) (hm : 3 ≤ m.1) : #(insert m grp334One) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [grp334One]; omega)]; decide
  have hbi (m : Fin 10) :
      (insert m grp334One).biUnion pairsInBlock = pairFam334One ∪ pairsInBlock m := by
    rw [Finset.biUnion_insert, grp334One_biUnion_pairsInBlock, Finset.union_comm]
  have h := not_isInterCovering_aug334_any_two_fourBlocks
    (insert i grp334One) (insert j grp334One) (hcard4 i hi.1) (hcard4 j hj.1)
  dsimp only at h ⊢; rwa [hbi i, hbi j] at h

/-- For ANY two choices of one block from Group 2 (`3 ≤ i, j < 6`) and three blocks from Group 3
(`12` pairs each), adding those two `pairTriples` families to `blockFamily388` still fails
`(6, 3)`-intersection covering on `groundSet 60`. -/
theorem not_isInterCovering_aug334_groupTwo_groupThree (i j : Fin 10)
    (hi : 3 ≤ i.1 ∧ i.1 < 6) (hj : 3 ≤ j.1 ∧ j.1 < 6)
    (a b : Fin 10) (ha : 6 ≤ a.1) (hb : 6 ≤ b.1) :
    let pairsExcept (m : Fin 10) : Finset (Finset ℕ) :=
      (Finset.univ.filter fun r : Fin 30 ↦ 18 ≤ r.1 ∧ r.1 / 3 ≠ m.1).image pair30
    let ℱ : Finset (Finset ℕ) :=
      blockFamily388 ∪
        Finset.pairTriples (pairsInBlock i ∪ pairsExcept a) ∪
        Finset.pairTriples (pairsInBlock j ∪ pairsExcept b)
    ¬ Finset.IsInterCovering (groundSet 60) 6 3 ℱ := by
  intro pairsExcept
  have hcard4 (m c : Fin 10) (hm : m.1 < 6) (hc : 6 ≤ c.1) :
      #(insert m (grp334Three.erase c)) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [grp334Three]; omega),
      Finset.card_erase_of_mem (by simp [grp334Three, hc])]; decide
  have hbi (m c : Fin 10) :
      (insert m (grp334Three.erase c)).biUnion pairsInBlock = pairsInBlock m ∪ pairsExcept c := by
    rw [Finset.biUnion_insert]; congr 1; ext P
    simp only [grp334Three, pairsInBlock_def, pairsExcept, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨hqc, _⟩, r, hr, h⟩ ↦ ⟨r, ⟨by omega, fun e ↦ hqc (Fin.ext (by omega))⟩, h⟩,
      fun ⟨r, ⟨hr18, hrc⟩, h⟩ ↦ ⟨⟨r.1 / 3, by omega⟩,
        ⟨fun e ↦ hrc (congrArg Fin.val e), by dsimp only; omega⟩, r, rfl, h⟩⟩
  have h := not_isInterCovering_aug334_any_two_fourBlocks
    (insert i (grp334Three.erase a)) (insert j (grp334Three.erase b))
    (hcard4 i a hi.2 ha) (hcard4 j b hj.2 hb)
  dsimp only at h ⊢; rwa [hbi i a, hbi j b] at h

/-- Combining `pairFam334One` separately with ALL THREE blocks of Group 2 (`G₄, G₅, G₆`) yields a
valid `(6, 3)`-intersection-covering family on `groundSet 60` of exact cardinality `793`
(`388 + 3 * (220 - 85)`). -/
theorem isInterCovering_aug334_allThree :
    let ℱ : Finset (Finset ℕ) :=
      blockFamily388 ∪
        Finset.pairTriples (pairFam334One ∪ pairsInBlock ⟨3, by decide⟩) ∪
        Finset.pairTriples (pairFam334One ∪ pairsInBlock ⟨4, by decide⟩) ∪
        Finset.pairTriples (pairFam334One ∪ pairsInBlock ⟨5, by decide⟩)
    Finset.IsInterCovering (groundSet 60) 6 3 ℱ ∧ #ℱ = 793 := by
  intro ℱ
  let aug (k : Fin 10) : Finset (Finset ℕ) := Finset.pairTriples (pairFam334One ∪ pairsInBlock k)
  let diff (k : Fin 10) : Finset (Finset ℕ) := aug k \ blockFamily388
  have hpw_aug (k : Fin 10) :
      ((pairFam334One ∪ pairsInBlock k : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
        id := by
    rw [pairFam334One_def, pairsInBlock_def, ← Finset.image_union]
    exact pairwiseDisjoint_pair30_image _
  have hcov_aug (k : Fin 10) :
      (pairFam334One ∪ pairsInBlock k).biUnion id = part334One ∪ baseBlock k := by
    rw [Finset.union_biUnion, biUnion_pairFam334One_eq, biUnion_pairsInBlock_eq]
  have hpart_aug (k : Fin 10) : aug k ⊆ (part334One ∪ baseBlock k).powersetCard 6 := by
    refine Finset.pairTriples_subset_powersetCard (fun Q hQ ↦ ?_) (hpw_aug k)
    rcases Finset.mem_union.mp hQ with hQ1 | hQk
    · exact ⟨(biUnion_pairFam334One_eq ▸ Finset.subset_biUnion_of_mem id hQ1).trans
        Finset.subset_union_left, card_eq_two_of_mem_pairFam334One hQ1⟩
    · refine ⟨(biUnion_pairsInBlock_eq k ▸ Finset.subset_biUnion_of_mem id hQk).trans
        Finset.subset_union_right, ?_⟩
      rw [pairsInBlock_def] at hQk; exact card_eq_two_of_mem_pair30_image hQk
  have hℱsub : ℱ ⊆ (groundSet 60).powersetCard 6 := by
    have hsub (k : Fin 10) : aug k ⊆ (groundSet 60).powersetCard 6 :=
      (hpart_aug k).trans (Finset.powersetCard_mono (Finset.union_subset
        (part334_union_eq_groundSet ▸ Finset.subset_union_left) (baseBlock_subset_groundSet k)))
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      blockFamily388_subset_powersetCard (hsub ⟨3, by decide⟩)) (hsub ⟨4, by decide⟩))
      (hsub ⟨5, by decide⟩)
  have hc_pairs (k : Fin 10) (hk : 3 ≤ k.1 ∧ k.1 < 6) : #(pairsInBlock k) = 3 := by
    rw [pairsInBlock_def, Finset.card_image_of_injective _ pair30_injective]
    fin_cases k <;> try omega
    all_goals decide
  have hcard_aug (k : Fin 10) (hk : 3 ≤ k.1 ∧ k.1 < 6) : #(aug k) = 220 := by
    have hdisj : Disjoint pairFam334One (pairsInBlock k) :=
      Finset.disjoint_left.mpr fun P hP1 hPk ↦ by
        rw [pairFam334One_def, Finset.mem_image] at hP1
        rw [pairsInBlock_def, Finset.mem_image] at hPk
        rcases hP1 with ⟨r1, hr1, rfl⟩; rcases hPk with ⟨r2, hr2, hr12⟩
        have := pair30_injective hr12; rw [Finset.mem_filter] at hr1 hr2; omega
    rw [Finset.card_pairTriples_eq (fun Q hQ ↦ ?_) (hpw_aug k),
      Finset.card_union_of_disjoint hdisj, card_pairFam334One, hc_pairs k hk]
    · decide
    · rcases Finset.mem_union.mp hQ with hQ1 | hQk
      · exact card_eq_two_of_mem_pairFam334One hQ1
      · rw [pairsInBlock_def] at hQk; exact card_eq_two_of_mem_pair30_image hQk
  have hmem_one_of_sub_one {k : Fin 10} (hk : 3 ≤ k.1 ∧ k.1 < 6) {B : Finset ℕ}
      (hB : B ∈ aug k) (hB1 : B ⊆ part334One) : B ∈ Finset.pairTriples pairFam334One := by
    rw [Finset.mem_pairTriples] at hB ⊢; rcases hB with ⟨T, hT, rfl⟩
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨fun P hPT ↦ ?_, hTcard⟩, rfl⟩
    rcases Finset.mem_union.mp (hTsub hPT) with hP1 | hPk
    · exact hP1
    · exfalso; have hPsub := (Finset.subset_biUnion_of_mem id hPT).trans hB1
      rw [pairsInBlock_def] at hPk; rcases Finset.mem_image.mp hPk with ⟨r, hr, rfl⟩
      have := mem_part334One_iff.mp (hPsub (mem_pair30_iff.mpr (Or.inl rfl)))
      rw [Finset.mem_filter] at hr; omega
  have hinter_eq (k : Fin 10) (hk : 3 ≤ k.1 ∧ k.1 < 6) :
      aug k ∩ blockFamily388 = insert (baseBlock k) (Finset.pairTriples pairFam334One) := by
    ext B; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
    · rintro ⟨hBaug, hB388⟩
      obtain ⟨hBpart, hBcard⟩ := Finset.mem_powersetCard.mp (hpart_aug k hBaug)
      rcases subset_parts_of_mem_blockFamily388 hB388 with h1 | h2 | h3
      · exact Or.inr (hmem_one_of_sub_one hk hBaug h1)
      · left; rw [Finset.mem_pairTriples] at hBaug; rcases hBaug with ⟨T, hT, rfl⟩
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have hTk : T ⊆ pairsInBlock k := fun P hPT ↦ by
          rcases Finset.mem_union.mp (hTsub hPT) with hP1 | hPk
          · exfalso; have hPsub := (Finset.subset_biUnion_of_mem id hPT).trans h2
            rw [pairFam334One_def, Finset.mem_image] at hP1; rcases hP1 with ⟨r, hr, rfl⟩
            have := mem_part334Two_iff.mp (hPsub (mem_pair30_iff.mpr (Or.inl rfl)))
            rw [Finset.mem_filter] at hr; omega
          · exact hPk
        rw [Finset.eq_of_subset_of_card_le hTk (by rw [hTcard, hc_pairs k hk]),
          biUnion_pairsInBlock_eq]
      · exfalso; have hemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦ by
          have := mem_part334Three_iff.mp (h3 hx)
          rcases Finset.mem_union.mp (hBpart hx) with hx1 | hxk
          · have := mem_part334One_iff.mp hx1; omega
          · have := mem_baseBlock_iff.mp hxk; omega
        rw [hemp, Finset.card_empty] at hBcard; omega
    · rintro (rfl | hB1)
      · refine ⟨Finset.mem_pairTriples.mpr ⟨pairsInBlock k, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_union_right, hc_pairs k hk⟩, biUnion_pairsInBlock_eq k⟩, ?_⟩
        rw [blockFamily388_def]
        refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_pairTriples.mpr ?_))
        have hsub2 : pairsInBlock k ⊆ pairFam334Two := fun P hP ↦ by
          rw [pairsInBlock_def] at hP; rcases Finset.mem_image.mp hP with ⟨r, hr, rfl⟩
          rw [Finset.mem_filter] at hr; rw [pairFam334Two_def, Finset.mem_image]
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩
        exact ⟨pairsInBlock k, Finset.mem_powersetCard.mpr ⟨hsub2, hc_pairs k hk⟩,
          biUnion_pairsInBlock_eq k⟩
      · refine ⟨?_, blockFamily388_def ▸ Finset.mem_union_left _ hB1⟩
        rw [Finset.mem_pairTriples] at hB1 ⊢; rcases hB1 with ⟨T, hT, rfl⟩
        exact ⟨T, Finset.powersetCard_mono Finset.subset_union_left hT, rfl⟩
  have hcard_diff (k : Fin 10) (hk : 3 ≤ k.1 ∧ k.1 < 6) : #(diff k) = 135 := by
    have hnot_mem : baseBlock k ∉ Finset.pairTriples pairFam334One := fun hmem ↦ by
      have hsub := (Finset.mem_powersetCard.mp (Finset.pairTriples_subset_powersetCard
        (fun Q hQ ↦ ⟨biUnion_pairFam334One_eq ▸ Finset.subset_biUnion_of_mem id hQ,
          card_eq_two_of_mem_pairFam334One hQ⟩) pairwiseDisjoint_pairFam334One hmem)).1
      have h1 : 6 * k.1 + 1 ∈ baseBlock k := mem_baseBlock_iff.mpr ⟨by omega, by omega⟩
      have := mem_part334One_iff.mp (hsub h1); omega
    have hc_inter : #(aug k ∩ blockFamily388) = 85 := by
      rw [hinter_eq k hk, Finset.card_insert_of_notMem hnot_mem,
        Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFam334One h)
          pairwiseDisjoint_pairFam334One, card_pairFam334One]; decide
    have hsum := Finset.card_sdiff_add_card_inter (aug k) blockFamily388
    change #(diff k) + #(aug k ∩ blockFamily388) = #(aug k) at hsum
    rw [hc_inter, hcard_aug k hk] at hsum; omega
  have hdisj_diff {k₁ k₂ : Fin 10} (hk₁ : 3 ≤ k₁.1 ∧ k₁.1 < 6) (hne : k₁ ≠ k₂) :
      Disjoint (diff k₁) (diff k₂) := Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ by
    rcases Finset.mem_sdiff.mp hB₁ with ⟨haug₁, hnot388⟩
    have hsub₁ := (Finset.mem_powersetCard.mp (hpart_aug k₁ haug₁)).1
    have hsub₂ := (Finset.mem_powersetCard.mp (hpart_aug k₂ (Finset.mem_sdiff.mp hB₂).1)).1
    have hB1 : B ⊆ part334One := fun x hx ↦ by
      rcases Finset.mem_union.mp (hsub₁ hx) with hx1 | hxk₁
      · exact hx1
      · rcases Finset.mem_union.mp (hsub₂ hx) with hx1 | hxk₂
        · exact hx1
        · exact (Finset.disjoint_left.mp (disjoint_baseBlock hne) hxk₁ hxk₂).elim
    exact hnot388 (blockFamily388_def ▸ Finset.mem_union_left _ (hmem_one_of_sub_one hk₁ haug₁ hB1))
  have card_u3 {α : Type} [DecidableEq α] {A B C : Finset α}
      (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
      #(A ∪ (B ∪ C)) = #A + #B + #C := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.card_union_of_disjoint hBC]; omega
  have hcard_eq : #ℱ = 793 := by
    have hdecomp : ℱ = blockFamily388 ∪
        (diff ⟨3, by decide⟩ ∪ (diff ⟨4, by decide⟩ ∪ diff ⟨5, by decide⟩)) := by
      ext B; simp only [ℱ, diff, aug, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hd388 : Disjoint blockFamily388
        (diff ⟨3, by decide⟩ ∪ (diff ⟨4, by decide⟩ ∪ diff ⟨5, by decide⟩)) :=
      Finset.disjoint_left.mpr fun B hB388 hBdiff ↦ by
        simp only [diff, Finset.mem_union, Finset.mem_sdiff] at hBdiff
        rcases hBdiff with ⟨_, hnot⟩ | ⟨_, hnot⟩ | ⟨_, hnot⟩ <;> exact hnot hB388
    rw [hdecomp, Finset.card_union_of_disjoint hd388,
      card_u3 (hdisj_diff (k₁ := ⟨3, by decide⟩) (k₂ := ⟨4, by decide⟩) (by decide) (by decide))
        (hdisj_diff (k₁ := ⟨3, by decide⟩) (k₂ := ⟨5, by decide⟩) (by decide) (by decide))
        (hdisj_diff (k₁ := ⟨4, by decide⟩) (k₂ := ⟨5, by decide⟩) (by decide) (by decide)),
      card_blockFamily388, hcard_diff ⟨3, by decide⟩ (by decide),
      hcard_diff ⟨4, by decide⟩ (by decide), hcard_diff ⟨5, by decide⟩ (by decide)]
  refine ⟨⟨hℱsub, fun S hS ↦ ?_⟩, hcard_eq⟩
  obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
  have card_iu3 {X Y Z : Finset ℕ} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
      #((S ∩ X) ∪ ((S ∩ Y) ∪ (S ∩ Z))) = #(S ∩ X) + #(S ∩ Y) + #(S ∩ Z) :=
    card_u3 (hXY.mono Finset.inter_subset_right Finset.inter_subset_right)
      (hXZ.mono Finset.inter_subset_right Finset.inter_subset_right)
      (hYZ.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hsum : #(S ∩ part334One) + #(S ∩ part334Two) + #(S ∩ part334Three) = 6 := by
    have hpart : S = (S ∩ part334One) ∪ ((S ∩ part334Two) ∪ (S ∩ part334Three)) := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        part334_union_eq_groundSet, Finset.inter_eq_left.mpr hSU]
    rw [← card_iu3 disjoint_part334One_part334Two disjoint_part334One_part334Three
      disjoint_part334Two_part334Three, ← hpart, hScard]
  by_cases h123 : 3 ≤ #(S ∩ part334One) ∨ 3 ≤ #(S ∩ part334Two) ∨ 3 ≤ #(S ∩ part334Three)
  · obtain ⟨B, hB388, hSB⟩ := exists_mem_blockFamily388_of_three_le h123
    exact ⟨B, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB388)),
      hSB⟩
  · have hS1 : #(S ∩ part334One) = 2 := by omega
    have hS2 : #(S ∩ part334Two) = 2 := by omega
    have hsum2 : #(S ∩ baseBlock ⟨3, by decide⟩) + #(S ∩ baseBlock ⟨4, by decide⟩) +
        #(S ∩ baseBlock ⟨5, by decide⟩) = 2 := by
      have hpart2 : S ∩ part334Two = (S ∩ baseBlock ⟨3, by decide⟩) ∪
          ((S ∩ baseBlock ⟨4, by decide⟩) ∪ (S ∩ baseBlock ⟨5, by decide⟩)) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]; congr 1; ext x
        simp only [mem_part334Two_iff, Finset.mem_union, mem_baseBlock_iff]; omega
      rw [← card_iu3 (disjoint_baseBlock (by decide)) (disjoint_baseBlock (by decide))
        (disjoint_baseBlock (by decide)), ← hpart2, hS2]
    have haug_cover (k : Fin 10) (hk : 3 ≤ k.1 ∧ k.1 < 6) (hsk : 1 ≤ #(S ∩ baseBlock k)) :
        ∃ B ∈ aug k, 3 ≤ #(S ∩ B) := by
      have hdisj1k : Disjoint (S ∩ part334One) (S ∩ baseBlock k) :=
        Finset.disjoint_left.mpr fun x hx1 hxk ↦ by
          have := mem_part334One_iff.mp (Finset.mem_inter.mp hx1).2
          have := mem_baseBlock_iff.mp (Finset.mem_inter.mp hxk).2; omega
      have hcardU : 3 ≤ #(S ∩ (part334One ∪ baseBlock k)) := by
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj1k, hS1]; omega
      obtain ⟨T, hTS, hTcard⟩ := (S ∩ (part334One ∪ baseBlock k)).exists_subset_card_eq hcardU
      obtain ⟨B, hB, hTB⟩ := Finset.exists_mem_pairTriples_inter_ge_three (hpw_aug k)
        ((by decide : 3 ≤ 9).trans (card_pairFam334One ▸
          Finset.card_le_card Finset.subset_union_left))
        ((hcov_aug k).symm ▸ hTS.trans Finset.inter_subset_right) hTcard.ge
      exact ⟨B, hB, hTB.trans (Finset.card_le_card
        (Finset.inter_subset_inter_right (hTS.trans Finset.inter_subset_left)))⟩
    rcases (by omega : 1 ≤ #(S ∩ baseBlock ⟨3, by decide⟩) ∨
        1 ≤ #(S ∩ baseBlock ⟨4, by decide⟩) ∨ 1 ≤ #(S ∩ baseBlock ⟨5, by decide⟩)) with
      hc3 | hc4 | hc5
    · obtain ⟨B, hB, hSB⟩ := haug_cover ⟨3, by decide⟩ (by decide) hc3
      exact ⟨B, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hB)),
        hSB⟩
    · obtain ⟨B, hB, hSB⟩ := haug_cover ⟨4, by decide⟩ (by decide) hc4
      exact ⟨B, Finset.mem_union_left _ (Finset.mem_union_right _ hB), hSB⟩
    · obtain ⟨B, hB, hSB⟩ := haug_cover ⟨5, by decide⟩ (by decide) hc5
      exact ⟨B, Finset.mem_union_right _ hB, hSB⟩

end Visualization828Refutation

/-! ### 2. Exact Uniform Success Probability of the 388-Block Family vs `27/28` -/

section Probability388

/-- A `6`-subset `S ∈ (groundSet 60).powersetCard 6` meets some block of `blockFamily388` in at
least `3` elements iff its intersection profile across `(U₁, U₂, U₃)` is NOT `(2, 2, 2)`. -/
theorem coveredBy388_iff {S : Finset ℕ} (hS : S ∈ (groundSet 60).powersetCard 6) :
    (∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) ↔
      ¬ (#(S ∩ part334One) = 2 ∧ #(S ∩ part334Two) = 2 ∧ #(S ∩ part334Three) = 2) := by
  obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hpart : S = (S ∩ part334One) ∪ ((S ∩ part334Two) ∪ (S ∩ part334Three)) := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
      part334_union_eq_groundSet, Finset.inter_eq_left.mpr hSU]
  have hd23 : Disjoint (S ∩ part334Two) (S ∩ part334Three) :=
    disjoint_part334Two_part334Three.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd12 : Disjoint (S ∩ part334One) (S ∩ part334Two) :=
    disjoint_part334One_part334Two.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd13 : Disjoint (S ∩ part334One) (S ∩ part334Three) :=
    disjoint_part334One_part334Three.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum : #(S ∩ part334One) + #(S ∩ part334Two) + #(S ∩ part334Three) = 6 := by
    rw [add_assoc, ← Finset.card_union_of_disjoint hd23,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      ← hpart, hScard]
  constructor
  · rintro ⟨B, hB, hSB⟩ ⟨h1, h2, h3⟩
    rcases subset_parts_of_mem_blockFamily388 hB with hB1 | hB2 | hB3
    · have := (Finset.card_le_card (Finset.inter_subset_inter_left hB1)).trans_eq h1; omega
    · have := (Finset.card_le_card (Finset.inter_subset_inter_left hB2)).trans_eq h2; omega
    · have := (Finset.card_le_card (Finset.inter_subset_inter_left hB3)).trans_eq h3; omega
  · intro hne
    have h123 :
        3 ≤ #(S ∩ part334One) ∨ 3 ≤ #(S ∩ part334Two) ∨ 3 ≤ #(S ∩ part334Three) := by
      omega
    exact exists_mem_blockFamily388_of_three_le h123

/-- Exact count of `6`-subsets of `[60]` NOT covered by `blockFamily388`:
`C(18, 2) * C(18, 2) * C(24, 2) = 6,460,884`. -/
theorem card_uncoveredBy388 :
    #(((groundSet 60).powersetCard 6).filter fun S ↦ ¬ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) =
      6460884 := by
  have heq_filt :
      (((groundSet 60).powersetCard 6).filter fun S ↦ ¬ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) =
      ((groundSet 60).powersetCard 6).filter
        (fun S ↦ #(S ∩ part334One) = 2 ∧ #(S ∩ part334Two) = 2 ∧ #(S ∩ part334Three) = 2) := by
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hS, huncov⟩
      refine ⟨hS, ?_⟩
      by_contra hnot
      exact huncov ((coveredBy388_iff hS).mpr hnot)
    · rintro ⟨hS, h222⟩
      exact ⟨hS, fun hcov ↦ (coveredBy388_iff hS).mp hcov h222⟩
  rw [heq_filt]
  have hbij :
      #(((groundSet 60).powersetCard 6).filter
          (fun S ↦ #(S ∩ part334One) = 2 ∧ #(S ∩ part334Two) = 2 ∧ #(S ∩ part334Three) = 2)) =
        #(part334One.powersetCard 2 ×ˢ
          (part334Two.powersetCard 2 ×ˢ part334Three.powersetCard 2)) := by
    refine Finset.card_bij
      (fun S _ ↦ (S ∩ part334One, (S ∩ part334Two, S ∩ part334Three))) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hS ⊢
      exact ⟨⟨Finset.inter_subset_right, hS.2.1⟩,
        ⟨⟨Finset.inter_subset_right, hS.2.2.1⟩, ⟨Finset.inter_subset_right, hS.2.2.2⟩⟩⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ∈ (groundSet 60).powersetCard 6 := (Finset.mem_filter.mp hS₁).1
      have h2 : S₂ ∈ (groundSet 60).powersetCard 6 := (Finset.mem_filter.mp hS₂).1
      have hS₁U := (Finset.mem_powersetCard.mp h1).1
      have hS₂U := (Finset.mem_powersetCard.mp h2).1
      obtain ⟨ha, hbc⟩ := Prod.mk.inj heq
      obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
      have hp1 : S₁ = (S₁ ∩ part334One) ∪ ((S₁ ∩ part334Two) ∪ (S₁ ∩ part334Three)) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
          part334_union_eq_groundSet, Finset.inter_eq_left.mpr hS₁U]
      have hp2 : S₂ = (S₂ ∩ part334One) ∪ ((S₂ ∩ part334Two) ∪ (S₂ ∩ part334Three)) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
          part334_union_eq_groundSet, Finset.inter_eq_left.mpr hS₂U]
      rw [hp1, hp2, ha, hb, hc]
    · rintro ⟨A, B, C⟩ hABC
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hABC
      rcases hABC with ⟨⟨hAU, hA2⟩, ⟨hBU, hB2⟩, ⟨hCU, hC2⟩⟩
      let S : Finset ℕ := A ∪ (B ∪ C)
      have hdBC : Disjoint B C :=
        disjoint_part334Two_part334Three.mono hBU hCU
      have hdAB : Disjoint A B :=
        disjoint_part334One_part334Two.mono hAU hBU
      have hdAC : Disjoint A C :=
        disjoint_part334One_part334Three.mono hAU hCU
      have hSU : S ⊆ groundSet 60 := by
        rw [← part334_union_eq_groundSet]
        exact Finset.union_subset (hAU.trans Finset.subset_union_left)
          (Finset.union_subset
            (hBU.trans (Finset.subset_union_left.trans Finset.subset_union_right))
            (hCU.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
      have hScard : #S = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩),
          Finset.card_union_of_disjoint hdBC, hA2, hB2, hC2]
      have hSA : S ∩ part334One = A := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hAU hx⟩⟩
        rintro ⟨hxA | hxB | hxC, hx1⟩
        · exact hxA
        · exact (Finset.disjoint_left.mp disjoint_part334One_part334Two hx1 (hBU hxB)).elim
        · exact (Finset.disjoint_left.mp disjoint_part334One_part334Three hx1 (hCU hxC)).elim
      have hSB : S ∩ part334Two = B := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inl hx), hBU hx⟩⟩
        rintro ⟨hxA | hxB | hxC, hx2⟩
        · exact (Finset.disjoint_left.mp disjoint_part334One_part334Two (hAU hxA) hx2).elim
        · exact hxB
        · exact (Finset.disjoint_left.mp disjoint_part334Two_part334Three hx2 (hCU hxC)).elim
      have hSC : S ∩ part334Three = C := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inr hx), hCU hx⟩⟩
        rintro ⟨hxA | hxB | hxC, hx3⟩
        · exact (Finset.disjoint_left.mp disjoint_part334One_part334Three (hAU hxA) hx3).elim
        · exact (Finset.disjoint_left.mp disjoint_part334Two_part334Three (hBU hxB) hx3).elim
        · exact hxC
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩,
        by rw [hSA, hA2], by rw [hSB, hB2], by rw [hSC, hC2]⟩, ?_⟩
      simp only [hSA, hSB, hSC]
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_powersetCard, card_part334One, card_part334Two,
    card_part334Three]
  decide

/-- Exact count of `6`-subsets of `[60]` covered by `blockFamily388`:
`50,063,860 - 6,460,884 = 43,602,976`. -/
theorem card_coveredBy388 :
    #(((groundSet 60).powersetCard 6).filter fun S ↦ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) =
      43602976 := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (groundSet 60).powersetCard 6) (p := fun S ↦ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B))
  rw [card_uncoveredBy388, Finset.card_powersetCard, card_groundSet] at hsum
  have h60 : (60).choose 6 = 50063860 := by decide
  rw [h60] at hsum
  exact Nat.add_right_cancel (hsum.trans (by decide))

/-- The exact uniform success probability of `blockFamily388` over `(groundSet 60).powersetCard 6`
is `43,602,976 / 50,063,860 = 10,900,744 / 12,515,965`, which is distinct from `27 / 28`. -/
theorem successProb388_ne_27_28 :
    (#(((groundSet 60).powersetCard 6).filter fun S ↦ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) : ℚ) /
        #((groundSet 60).powersetCard 6) = 10900744 / 12515965 ∧
      (#(((groundSet 60).powersetCard 6).filter fun S ↦ ∃ B ∈ blockFamily388, 3 ≤ #(S ∩ B)) : ℚ) /
          #((groundSet 60).powersetCard 6) ≠ 27 / 28 := by
  rw [card_coveredBy388, Finset.card_powersetCard, card_groundSet]
  have h60 : (60).choose 6 = 50063860 := by decide
  rw [h60]
  norm_num

/-- Exact binomial identities `6 * C(9,3) = 504 ≠ 892` (`388 + 6 * C(9,3) = 892`),
`2 * C(12,3) = 440 ≠ 828` (`388 + 2 * C(12,3) = 828`), and `C(15,3) + 388 = 843`. -/
theorem intro_eq_arithmetic_notes :
    6 * (9).choose 3 = 504 ∧ 6 * (9).choose 3 ≠ 892 ∧ 388 + 6 * (9).choose 3 = 892 ∧
      2 * (12).choose 3 = 440 ∧ 2 * (12).choose 3 ≠ 828 ∧ 388 + 2 * (12).choose 3 = 828 ∧
      (15).choose 3 + 388 = 843 := by
  decide

end Probability388

end Papers.arxiv_2602_04867
