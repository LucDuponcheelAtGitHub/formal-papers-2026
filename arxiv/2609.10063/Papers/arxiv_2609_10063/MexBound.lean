module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aksel Eruysal, S. Kaan Gürbüzer,
   "Asymptotic Bounds for Irredundant Covers of Square Grids by 2 x 2 Cards", arXiv:2609.10063
   (v2), https://arxiv.org/abs/2609.10063v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10063.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Mex-Level Decomposition and the `5 / 8` Layer-Counting Bound

This module formalizes Appendix A of Aksel Eruysal and S. Kaan Gürbüzer,
*"Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards"*
(`arXiv:2609.10063v2`), under standard Lean axioms. Given an irredundant cover `U` of the `m × m`
square grid `G_m` equipped with an arbitrary ordering of its cards, we define the positive
minimum excluded value `posMex` (`\mathrm{mex}_+`), the recursive card-level assignment `ℓ(C)`
and level classes `L_i`, the decomposition height `h`, and the overlapping-card neighborhood
`𝒩(C)`. We prove the local neighborhood bound `|𝒩(C)| ≤ 4`, deduce `h ≤ 5`, and establish the
resulting general layer-counting upper bound `F(m) ≤ ⌊5 m^2 / 8⌋` for all `m ≥ 2` together with
the specialization `F(10) ≤ 62`.

## Main declarations

- `Papers.arxiv_2609_10063.posMex`: the positive minimum excluded value `\mathrm{mex}_+(A)` of a
  finite set `A : Finset ℕ`, with `one_le_posMex`, `posMex_notMem`, `mem_of_pos_of_lt_posMex`,
  `isLeast_posMex`, and `posMex_empty`.
- `Papers.arxiv_2609_10063.cardLevelIndex`, `Papers.arxiv_2609_10063.cardLevel`,
  `Papers.arxiv_2609_10063.levelClass`, `Papers.arxiv_2609_10063.levelHeight`,
  `Papers.arxiv_2609_10063.overlapNeighbors`: the ordering-dependent mex-level decomposition,
  level classes `L_i`, height `h`, and overlapping-card neighborhoods `𝒩(C)`.
- `Papers.arxiv_2609_10063.cardLevel_ne_of_inter_nonempty`,
  `Papers.arxiv_2609_10063.pairwiseDisjoint_levelClass`: distinct overlapping selected cards
  receive distinct levels, so every level class consists of pairwise disjoint cards.
- `Papers.arxiv_2609_10063.card_overlapNeighbors_le_four`: every selected card in an irredundant
  cover overlaps at most four other selected cards.
- `Papers.arxiv_2609_10063.levelHeight_le_five`: the mex-level decomposition of any irredundant
  cover has height at most `5`.
- `Papers.arxiv_2609_10063.card_le_five_mul_sq_div_eight`,
  `Papers.arxiv_2609_10063.maxIrredundantCard_le_floor_five_mul_sq_div_eight`,
  `Papers.arxiv_2609_10063.maxIrredundantCard_le_five_mul_sq_div_eight`,
  `Papers.arxiv_2609_10063.maxIrredundantCard_ten_le_sixtyTwo`: the `⌊5 m^2 / 8⌋` global
  layer-counting bound for `m ≥ 2` and `F(10) ≤ 62`.

## Source correspondence

- `\label{app:mex}` (`arXiv:2609.10063v2`, lines 1266–1307, Definition A.1): `posMex`,
  `cardLevelIndex`, `cardLevel`, `levelClass`, `levelHeight`, `overlapNeighbors`.
- `\label{Local neighborhood bound}` (`arXiv:2609.10063v2`, lines 1309–1339, Lemma A.2 and
  Theorem A.3): `card_overlapNeighbors_le_four`, `levelHeight_le_five`.
- `\label{section_6}` (`arXiv:2609.10063v2`, lines 1341–1421, Theorem A.4):
  `sum_card_levelClass_Icc_five`, `card_biUnion_levelClass`,
  `three_mul_card_levelClass_add_card_le_sq`, `card_le_five_mul_sq_div_eight`,
  `maxIrredundantCard_le_floor_five_mul_sq_div_eight`,
  `maxIrredundantCard_le_five_mul_sq_div_eight`, `maxIrredundantCard_ten_le_sixtyTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-! ### Positive minimum excluded value -/

/-- Among `{1, …, |A| + 1}`, at least one positive integer does not belong to `A`. -/
theorem filter_notMem_Icc_nonempty (A : Finset ℕ) :
    ((Icc 1 (A.card + 1)).filter (· ∉ A)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
  have hsub : Icc 1 (A.card + 1) ⊆ A := fun x hx ↦ Decidable.byContradiction (h hx)
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

/-- The positive minimum excluded value `\mathrm{mex}_+(A) = \min \{k ∈ ℤ_{> 0} : k ∉ A\}` of a
finite set `A : Finset ℕ`. -/
def posMex (A : Finset ℕ) : ℕ :=
  ((Icc 1 (A.card + 1)).filter (· ∉ A)).min' (filter_notMem_Icc_nonempty A)

/-- Unfolding identity for `posMex`. -/
theorem posMex_def (A : Finset ℕ) :
    posMex A = ((Icc 1 (A.card + 1)).filter (· ∉ A)).min' (filter_notMem_Icc_nonempty A) := by
  rfl

/-- The positive minimum excluded value of any finite set is at least `1`. -/
theorem one_le_posMex (A : Finset ℕ) : 1 ≤ posMex A := by
  rw [posMex_def]
  have hmem := min'_mem ((Icc 1 (A.card + 1)).filter (· ∉ A)) (filter_notMem_Icc_nonempty A)
  exact (mem_Icc.mp (mem_filter.mp hmem).1).1

/-- Upper bound `\mathrm{mex}_+(A) ≤ |A| + 1` on the positive minimum excluded value. -/
theorem posMex_le_card_succ (A : Finset ℕ) : posMex A ≤ A.card + 1 := by
  rw [posMex_def]
  have hmem := min'_mem ((Icc 1 (A.card + 1)).filter (· ∉ A)) (filter_notMem_Icc_nonempty A)
  exact (mem_Icc.mp (mem_filter.mp hmem).1).2

/-- The positive minimum excluded value `\mathrm{mex}_+(A)` does not belong to `A`. -/
theorem posMex_notMem (A : Finset ℕ) : posMex A ∉ A := by
  rw [posMex_def]
  have hmem := min'_mem ((Icc 1 (A.card + 1)).filter (· ∉ A)) (filter_notMem_Icc_nonempty A)
  exact (mem_filter.mp hmem).2

/-- Every positive integer strictly smaller than `\mathrm{mex}_+(A)` belongs to `A`. -/
theorem mem_of_pos_of_lt_posMex {A : Finset ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < posMex A) :
    k ∈ A := by
  by_contra hkA
  have hbound := posMex_le_card_succ A
  have hk_mem : k ∈ (Icc 1 (A.card + 1)).filter (· ∉ A) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, by omega⟩, hkA⟩
  rw [posMex_def] at hk
  have hle := min'_le ((Icc 1 (A.card + 1)).filter (· ∉ A)) k hk_mem
  omega

/-- `\mathrm{mex}_+(A)` is the least positive integer outside `A`. -/
theorem isLeast_posMex (A : Finset ℕ) : IsLeast {k : ℕ | 1 ≤ k ∧ k ∉ A} (posMex A) := by
  refine ⟨⟨one_le_posMex A, posMex_notMem A⟩, fun k ⟨hk1, hkA⟩ ↦ ?_⟩
  by_contra! hlt
  exact hkA (mem_of_pos_of_lt_posMex hk1 hlt)

/-- The positive minimum excluded value of the empty set is `1`. -/
@[simp]
theorem posMex_empty : posMex ∅ = 1 := by
  have h₁ := one_le_posMex ∅
  have h₂ := posMex_le_card_succ ∅
  simp at h₂
  omega

/-! ### Card levels, level classes, height, and overlap neighborhoods -/

/-- Recursive mex-level `ℓ(C^k)` assigned to the `k`-th card under an ordering
`e : Fin U.card ≃ U` of a finite card family `U`. -/
def cardLevelIndex {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (k : Fin U.card) : ℕ :=
  posMex (((Finset.univ.filter fun i : Fin U.card ↦
    i < k ∧ ((e i).1 ∩ (e k).1).Nonempty).attach).image fun p ↦ cardLevelIndex e p.1)
termination_by k.val
decreasing_by
  exact (mem_filter.mp p.2).2.1

/-- Recursive characterization of `cardLevelIndex` in terms of `posMex` over earlier overlapping
cards in the ordering `e`. -/
theorem cardLevelIndex_eq_posMex {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    (k : Fin U.card) :
    cardLevelIndex e k =
      posMex ((Finset.univ.filter fun i : Fin U.card ↦
        i < k ∧ ((e i).1 ∩ (e k).1).Nonempty).image (cardLevelIndex e)) := by
  conv_lhs => rw [cardLevelIndex]
  congr 1
  ext m
  simp only [mem_image, mem_attach, true_and, Subtype.exists, exists_prop]

/-- The first card in any ordering `e : Fin U.card ≃ U` is assigned level `1`. -/
@[simp]
theorem cardLevelIndex_zero {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    (h : 0 < U.card) :
    cardLevelIndex e ⟨0, h⟩ = 1 := by
  rw [cardLevelIndex_eq_posMex]
  have hemp : (Finset.univ.filter fun i : Fin U.card ↦
      i < ⟨0, h⟩ ∧ ((e i).1 ∩ (e ⟨0, h⟩).1).Nonempty) = ∅ := by
    ext i
    simp [Fin.lt_def]
  rw [hemp, image_empty, posMex_empty]

/-- Every indexed card receives a positive level `ℓ(C^k) ≥ 1`. -/
theorem one_le_cardLevelIndex {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    (k : Fin U.card) :
    1 ≤ cardLevelIndex e k := by
  rw [cardLevelIndex_eq_posMex]
  exact one_le_posMex _

/-- Level `ℓ(C)` of a selected card `C ∈ U` under the ordering `e : Fin U.card ≃ U`. -/
def cardLevel {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (C : U) : ℕ :=
  cardLevelIndex e (e.symm C)

/-- Unfolding identity for `cardLevel`. -/
theorem cardLevel_def {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (C : U) :
    cardLevel e C = cardLevelIndex e (e.symm C) := by
  rfl

/-- Evaluating `cardLevel` on the `k`-th card `e k` recovers `cardLevelIndex e k`. -/
@[simp]
theorem cardLevel_apply_equiv {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    (k : Fin U.card) :
    cardLevel e (e k) = cardLevelIndex e k := by
  rw [cardLevel_def, Equiv.symm_apply_apply]

/-- Every card in `U` receives a positive level `ℓ(C) ≥ 1`. -/
theorem one_le_cardLevel {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (C : U) :
    1 ≤ cardLevel e C := by
  rw [cardLevel_def]
  exact one_le_cardLevelIndex e (e.symm C)

/-- The `i`-th level class `L_i = {C ∈ U : ℓ(C) = i}` of the mex-level decomposition. -/
def levelClass {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (i : ℕ) :
    Finset (Finset (ℤ × ℤ)) :=
  U.filter fun C ↦ ∃ hC : C ∈ U, cardLevel e ⟨C, hC⟩ = i

/-- Unfolding identity for `levelClass`. -/
theorem levelClass_def {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (i : ℕ) :
    levelClass e i = U.filter fun C ↦ ∃ hC : C ∈ U, cardLevel e ⟨C, hC⟩ = i := by
  rfl

/-- Membership characterization for the level class `L_i`. -/
@[simp]
theorem mem_levelClass {U : Finset (Finset (ℤ × ℤ))} {e : Fin U.card ≃ U} {i : ℕ}
    {C : Finset (ℤ × ℤ)} :
    C ∈ levelClass e i ↔ ∃ hC : C ∈ U, cardLevel e ⟨C, hC⟩ = i := by
  rw [levelClass_def, mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨hC, hi⟩ ↦ ⟨hC, hC, hi⟩⟩

/-- Every level class `L_i` is a subset of `U`. -/
theorem levelClass_subset {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (i : ℕ) :
    levelClass e i ⊆ U := by
  rw [levelClass_def]
  exact filter_subset _ _

/-- Level `0` is always empty because `posMex` only assigns positive levels. -/
@[simp]
theorem levelClass_zero {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) :
    levelClass e 0 = ∅ := by
  ext C
  simp only [mem_levelClass, notMem_empty, iff_false, not_exists]
  intro hC
  have hpos := one_le_cardLevel e ⟨C, hC⟩
  omega

/-- The maximum level `h = \max_{C ∈ U} ℓ(C)` of the mex-level decomposition. -/
def levelHeight {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) : ℕ :=
  Finset.univ.sup (cardLevelIndex e)

/-- Unfolding identity for `levelHeight`. -/
theorem levelHeight_def {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) :
    levelHeight e = Finset.univ.sup (cardLevelIndex e) := by
  rfl

/-- Every indexed card level is bounded above by `levelHeight e`. -/
theorem cardLevelIndex_le_levelHeight {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    (k : Fin U.card) :
    cardLevelIndex e k ≤ levelHeight e := by
  rw [levelHeight_def]
  exact le_sup (mem_univ k)

/-- Every card level `ℓ(C)` is bounded above by `levelHeight e`. -/
theorem cardLevel_le_levelHeight {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (C : U) :
    cardLevel e C ≤ levelHeight e := by
  rw [cardLevel_def]
  exact cardLevelIndex_le_levelHeight e (e.symm C)

/-- The overlapping-card neighborhood `𝒩(C) = {D ∈ U \ {C} : C ∩ D ≠ ∅}` of `C` in `U`. -/
def overlapNeighbors (U : Finset (Finset (ℤ × ℤ))) (C : Finset (ℤ × ℤ)) :
    Finset (Finset (ℤ × ℤ)) :=
  (U.erase C).filter fun D ↦ (C ∩ D).Nonempty

/-- Unfolding identity for `overlapNeighbors`. -/
theorem overlapNeighbors_def (U : Finset (Finset (ℤ × ℤ))) (C : Finset (ℤ × ℤ)) :
    overlapNeighbors U C = (U.erase C).filter fun D ↦ (C ∩ D).Nonempty := by
  rfl

/-- Membership characterization for `overlapNeighbors`. -/
@[simp]
theorem mem_overlapNeighbors {U : Finset (Finset (ℤ × ℤ))} {C D : Finset (ℤ × ℤ)} :
    D ∈ overlapNeighbors U C ↔ D ≠ C ∧ D ∈ U ∧ (C ∩ D).Nonempty := by
  rw [overlapNeighbors_def, mem_filter, mem_erase, and_assoc]

private theorem cardLevelIndex_ne_of_lt_of_inter_nonempty {U : Finset (Finset (ℤ × ℤ))}
    (e : Fin U.card ≃ U) {i j : Fin U.card} (hij : i < j)
    (hinter : ((e i).1 ∩ (e j).1).Nonempty) :
    cardLevelIndex e i ≠ cardLevelIndex e j := by
  intro heq
  have hmem : cardLevelIndex e j ∈
      (Finset.univ.filter fun t : Fin U.card ↦
        t < j ∧ ((e t).1 ∩ (e j).1).Nonempty).image (cardLevelIndex e) := by
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hij, hinter⟩, heq⟩
  have hnotMem : cardLevelIndex e j ∉
      (Finset.univ.filter fun t : Fin U.card ↦
        t < j ∧ ((e t).1 ∩ (e j).1).Nonempty).image (cardLevelIndex e) := by
    rw [cardLevelIndex_eq_posMex e j]
    exact posMex_notMem _
  exact hnotMem hmem

/-- Distinct overlapping cards in `U` receive distinct levels under the positive-mex rule. -/
theorem cardLevel_ne_of_inter_nonempty {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U)
    {C D : U} (hne : C ≠ D) (hinter : (C.1 ∩ D.1).Nonempty) :
    cardLevel e C ≠ cardLevel e D := by
  rw [cardLevel_def, cardLevel_def]
  have hsymm_ne : e.symm C ≠ e.symm D := fun h ↦ hne (e.symm.injective h)
  rcases lt_trichotomy (e.symm C) (e.symm D) with hlt | heq | hgt
  · refine cardLevelIndex_ne_of_lt_of_inter_nonempty e hlt ?_
    simpa [Equiv.apply_symm_apply] using hinter
  · exact absurd heq hsymm_ne
  · refine (cardLevelIndex_ne_of_lt_of_inter_nonempty e hgt ?_).symm
    rw [inter_comm]
    simpa [Equiv.apply_symm_apply] using hinter

/-- Cards belonging to the same level class `L_i` are pairwise disjoint. -/
theorem pairwiseDisjoint_levelClass {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) (i : ℕ) :
    (levelClass e i : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
  intro C hC D hD hne
  rw [mem_coe, mem_levelClass] at hC hD
  rcases hC with ⟨hCU, hCi⟩
  rcases hD with ⟨hDU, hDi⟩
  change Disjoint C D
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_emp
  have hinter : (C ∩ D).Nonempty := nonempty_iff_ne_empty.mpr hne_emp
  have hsub_ne : (⟨C, hCU⟩ : U) ≠ ⟨D, hDU⟩ := fun h ↦ hne (congrArg Subtype.val h)
  exact cardLevel_ne_of_inter_nonempty e hsub_ne hinter (hCi.trans hDi.symm)

/-- A card at level `ℓ(C^k)` overlaps at least `ℓ(C^k) - 1` other selected cards in `U`. -/
theorem cardLevelIndex_sub_one_le_card_overlapNeighbors {U : Finset (Finset (ℤ × ℤ))}
    (e : Fin U.card ≃ U) (k : Fin U.card) :
    cardLevelIndex e k - 1 ≤ (overlapNeighbors U (e k).1).card := by
  let S : Finset (Fin U.card) :=
    Finset.univ.filter fun j : Fin U.card ↦ j < k ∧ ((e j).1 ∩ (e k).1).Nonempty
  have hsub_levels : Icc 1 (cardLevelIndex e k - 1) ⊆ S.image (cardLevelIndex e) := by
    intro t ht
    rw [mem_Icc] at ht
    have hpos := one_le_cardLevelIndex e k
    have hlt : t < cardLevelIndex e k := by omega
    rw [cardLevelIndex_eq_posMex] at hlt
    exact mem_of_pos_of_lt_posMex ht.1 hlt
  have hle_S : cardLevelIndex e k - 1 ≤ S.card := by
    have h₁ := card_le_card hsub_levels
    rw [Nat.card_Icc] at h₁
    have h₂ : (S.image (cardLevelIndex e)).card ≤ S.card := card_image_le
    omega
  have hinj : Function.Injective fun j : Fin U.card ↦ (e j).1 :=
    Subtype.val_injective.comp e.injective
  have himg_sub : S.image (fun j : Fin U.card ↦ (e j).1) ⊆ overlapNeighbors U (e k).1 := by
    intro D hD
    rcases mem_image.mp hD with ⟨j, hj, rfl⟩
    rcases (mem_filter.mp hj).2 with ⟨hjk, hinter⟩
    rw [mem_overlapNeighbors]
    refine ⟨fun hval ↦ (ne_of_lt hjk) (hinj hval), (e j).2, ?_⟩
    rwa [inter_comm]
  have hS_le : S.card ≤ (overlapNeighbors U (e k).1).card := by
    rw [← card_image_of_injective S hinj]
    exact card_le_card himg_sub
  exact hle_S.trans hS_le

/-! ### Local neighborhood bound and five-level height bound -/

private def neighborOffsets : Finset (ℤ × ℤ) :=
  (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).erase (0, 0)

private theorem not_all_col_offsets_mem {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {a b s : ℤ} (hab : cardAt a b ∈ U) (hs : s = 1 ∨ s = -1) :
    ¬ (cardAt (a + -1) (b + s) ∈ U ∧ cardAt (a + 0) (b + s) ∈ U ∧
      cardAt (a + 1) (b + s) ∈ U) := by
  rintro ⟨hm1, h0, hp1⟩
  obtain ⟨y, hy⟩ := hU.exists_privateSquare h0
  rcases isPrivateSquare_iff_unique.mp hy with ⟨_, hy_mem, hy_uniq⟩
  have hcov : y ∈ cardAt a b ∨ y ∈ cardAt (a + -1) (b + s) ∨ y ∈ cardAt (a + 1) (b + s) := by
    simp only [mem_cardAt] at hy_mem ⊢
    omega
  rcases hcov with hy' | hy' | hy'
  · have heq := cardAt_eq_cardAt_iff.mp (hy_uniq (cardAt a b) hab hy')
    omega
  · have heq := cardAt_eq_cardAt_iff.mp (hy_uniq (cardAt (a + -1) (b + s)) hm1 hy')
    omega
  · have heq := cardAt_eq_cardAt_iff.mp (hy_uniq (cardAt (a + 1) (b + s)) hp1 hy')
    omega

private theorem card_le_four_of_subset_five_of_not_all_three {α : Type*} [DecidableEq α]
    {S : Finset α} (p₁ p₂ p₃ p₄ p₅ : α) (hsub : S ⊆ {p₁, p₂, p₃, p₄, p₅})
    (hnot : ¬ (p₁ ∈ S ∧ p₂ ∈ S ∧ p₃ ∈ S)) :
    S.card ≤ 4 := by
  let R : Finset α := {p₁, p₂, p₃, p₄, p₅}
  have hR : R.card ≤ 5 := by
    dsimp only [R]
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans ?_))
    refine Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    exact (card_insert_le _ _).trans (by simp)
  have hex : ∃ q ∈ R, q ∉ S := by
    by_cases h₁ : p₁ ∈ S
    · by_cases h₂ : p₂ ∈ S
      · exact ⟨p₃, by simp [R], fun h₃ ↦ hnot ⟨h₁, h₂, h₃⟩⟩
      · exact ⟨p₂, by simp [R], h₂⟩
    · exact ⟨p₁, by simp [R], h₁⟩
  rcases hex with ⟨q, hqR, hqS⟩
  have hle := card_le_card (s := S) (t := R.erase q) fun z hz ↦
    mem_erase.mpr ⟨fun hzq ↦ hqS (hzq ▸ hz), hsub hz⟩
  rw [card_erase_of_mem hqR] at hle
  have hpos : 1 ≤ R.card := card_pos.mpr ⟨q, hqR⟩
  omega

/-- Every selected card `C ∈ U` in an irredundant cover `U` overlaps at most four other selected
cards in `U`. -/
theorem card_overlapNeighbors_le_four {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {C : Finset (ℤ × ℤ)} (hC : C ∈ U) :
    (overlapNeighbors U C).card ≤ 4 := by
  rcases mem_allCards.mp (hU.subset_allCards hC) with ⟨a, b, _, _, rfl⟩
  let active : Finset (ℤ × ℤ) :=
    neighborOffsets.filter fun p ↦ cardAt (a + p.1) (b + p.2) ∈ U
  have hsub_img : overlapNeighbors U (cardAt a b) ⊆
      active.image fun p ↦ cardAt (a + p.1) (b + p.2) := by
    intro D hD
    rcases mem_overlapNeighbors.mp hD with ⟨hne, hDU, ⟨z, hz⟩⟩
    rcases mem_allCards.mp (hU.subset_allCards hDU) with ⟨c, d, _, _, rfl⟩
    rw [mem_inter, mem_cardAt, mem_cardAt] at hz
    have hne_off : (c - a, d - b) ≠ (0, 0) := fun hoff ↦
      hne (cardAt_eq_cardAt_iff.mpr ⟨by rw [Prod.mk.injEq] at hoff; omega,
        by rw [Prod.mk.injEq] at hoff; omega⟩)
    refine mem_image.mpr ⟨(c - a, d - b), mem_filter.mpr ⟨mem_erase.mpr ⟨hne_off, ?_⟩, ?_⟩,
      cardAt_eq_cardAt_iff.mpr ⟨by omega, by omega⟩⟩
    · rw [mem_product, mem_Icc, mem_Icc]
      omega
    · convert hDU using 2 <;> omega
  refine ((card_le_card hsub_img).trans card_image_le).trans ?_
  obtain ⟨x, hx⟩ := hU.exists_privateSquare hC
  rcases isPrivateSquare_iff_unique.mp hx with ⟨_, hx_mem, hx_uniq⟩
  have hpriv_off : ∀ p ∈ active, x ∉ cardAt (a + p.1) (b + p.2) := by
    intro p hp hxp
    rcases mem_filter.mp hp with ⟨hp_off, hpU⟩
    have heq := cardAt_eq_cardAt_iff.mp (hx_uniq (cardAt (a + p.1) (b + p.2)) hpU hxp)
    exact (mem_erase.mp hp_off).1 (Prod.ext (by omega) (by omega))
  have hnot_right : ¬ ((-1, 1) ∈ active ∧ (0, 1) ∈ active ∧ (1, 1) ∈ active) :=
    fun ⟨h₁, h₂, h₃⟩ ↦ not_all_col_offsets_mem hU hC (Or.inl rfl)
      ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, (mem_filter.mp h₃).2⟩
  have hnot_left : ¬ ((-1, -1) ∈ active ∧ (0, -1) ∈ active ∧ (1, -1) ∈ active) :=
    fun ⟨h₁, h₂, h₃⟩ ↦ not_all_col_offsets_mem hU hC (Or.inr rfl)
      ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, (mem_filter.mp h₃).2⟩
  rw [mem_cardAt] at hx_mem
  have hmem_off {α β : ℤ} (hp : (α, β) ∈ active) :
      ((-1 ≤ α ∧ α ≤ 1) ∧ (-1 ≤ β ∧ β ≤ 1)) ∧ ¬ (α = 0 ∧ β = 0) ∧
        ¬ ((x.1 = a + α ∨ x.1 = a + α + 1) ∧ (x.2 = b + β ∨ x.2 = b + β + 1)) := by
    have hno := hpriv_off (α, β) hp
    rcases mem_erase.mp (mem_filter.mp hp).1 with ⟨hne0, hbox⟩
    rw [mem_product, mem_Icc, mem_Icc] at hbox
    rw [mem_cardAt] at hno
    rw [ne_eq, Prod.mk.injEq] at hne0
    exact ⟨hbox, hne0, hno⟩
  rcases hx_mem with ⟨hx1 | hx1, hx2 | hx2⟩
  · refine card_le_four_of_subset_five_of_not_all_three
      (-1, 1) (0, 1) (1, 1) (1, -1) (1, 0) (fun ⟨α, β⟩ hp ↦ ?_) hnot_right
    have := hmem_off hp; simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  · refine card_le_four_of_subset_five_of_not_all_three
      (-1, -1) (0, -1) (1, -1) (1, 0) (1, 1) (fun ⟨α, β⟩ hp ↦ ?_) hnot_left
    have := hmem_off hp; simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  · refine card_le_four_of_subset_five_of_not_all_three
      (-1, 1) (0, 1) (1, 1) (-1, -1) (-1, 0) (fun ⟨α, β⟩ hp ↦ ?_) hnot_right
    have := hmem_off hp; simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  · refine card_le_four_of_subset_five_of_not_all_three
      (-1, -1) (0, -1) (1, -1) (-1, 0) (-1, 1) (fun ⟨α, β⟩ hp ↦ ?_) hnot_left
    have := hmem_off hp; simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega

/-- For every irredundant cover `U` and every card ordering `e : Fin U.card ≃ U`, the height `h`
of the mex-level decomposition satisfies `h ≤ 5`. -/
theorem levelHeight_le_five {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) :
    levelHeight e ≤ 5 := by
  rw [levelHeight_def]
  refine Finset.sup_le fun k _ ↦ ?_
  have h₁ := cardLevelIndex_sub_one_le_card_overlapNeighbors e k
  have h₂ := card_overlapNeighbors_le_four hU (e k).2
  omega

/-- Every selected card in an irredundant cover receives mex-level at most `5`. -/
theorem cardLevel_le_five {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) (C : U) :
    cardLevel e C ≤ 5 :=
  (cardLevel_le_levelHeight e C).trans (levelHeight_le_five hU e)

/-! ### First general layer-counting bound -/

/-- Distinct level classes `L_i` and `L_j` (`i ≠ j`) are disjoint families of cards. -/
theorem disjoint_levelClass {U : Finset (Finset (ℤ × ℤ))} (e : Fin U.card ≃ U) {i j : ℕ}
    (hij : i ≠ j) :
    Disjoint (levelClass e i) (levelClass e j) := by
  rw [disjoint_left]
  intro C hCi hCj
  rcases mem_levelClass.mp hCi with ⟨hCU, h₁⟩
  rcases mem_levelClass.mp hCj with ⟨_, h₂⟩
  exact hij (h₁.symm.trans h₂)

/-- The five level classes `L_1, …, L_5` partition any irredundant cover `U`. -/
theorem biUnion_levelClass_Icc_five {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) :
    (Icc 1 5).biUnion (levelClass e) = U := by
  ext C
  simp only [mem_biUnion, mem_Icc, mem_levelClass]
  constructor
  · rintro ⟨_, _, hCU, _⟩
    exact hCU
  · intro hCU
    refine ⟨cardLevel e ⟨C, hCU⟩, ⟨one_le_cardLevel e ⟨C, hCU⟩, cardLevel_le_five hU e ⟨C, hCU⟩⟩,
      hCU, rfl⟩

/-- The cardinalities `n_i = |L_i|` of the five level classes sum to `|U|`. -/
theorem sum_card_levelClass_Icc_five {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) :
    ∑ i ∈ Icc 1 5, (levelClass e i).card = U.card := by
  have hdisj : (Icc 1 5 : Set ℕ).PairwiseDisjoint (levelClass e) :=
    fun _ _ _ _ hij ↦ disjoint_levelClass e hij
  rw [← card_biUnion hdisj, biUnion_levelClass_Icc_five hU e]

/-- The union of all cards in a single level class `L_i` of an irredundant cover occupies
exactly `4 |L_i|` grid squares. -/
theorem card_biUnion_levelClass {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) (i : ℕ) :
    ((levelClass e i).biUnion id).card = 4 * (levelClass e i).card := by
  rw [card_biUnion (pairwiseDisjoint_levelClass e i)]
  have hfour : ∀ C ∈ levelClass e i, (id C).card = 4 := fun C hC ↦
    card_eq_four_of_mem_allCards (hU.subset_allCards (levelClass_subset e i hC))
  rw [sum_congr rfl hfour, sum_const, nsmul_eq_mul]
  simp [mul_comm]

/-- Layer-by-layer square-budget inequality: for any level class `L_i` and any family
`W ⊆ U \ L_i` of cards outside `L_i`, the `4 |L_i|` squares covered by `L_i` and the private
squares of `W` fit disjointly inside `G_m`, giving `4 |L_i| + |W| ≤ m^2`. -/
theorem four_mul_card_levelClass_add_card_le_sq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) (i : ℕ)
    {W : Finset (Finset (ℤ × ℤ))} (hW : W ⊆ U \ levelClass e i) :
    4 * (levelClass e i).card + W.card ≤ m ^ 2 := by
  classical
  let priv : Finset (ℤ × ℤ) → ℤ × ℤ := fun C ↦
    if hC : C ∈ U then (hU.exists_privateSquare hC).choose else (0, 0)
  have hpriv_spec : ∀ {C}, C ∈ U → IsPrivateSquare U C (priv C) := by
    intro C hC
    dsimp only [priv]
    split_ifs
    exact (hU.exists_privateSquare hC).choose_spec
  have hWU : ∀ {C}, C ∈ W → C ∈ U := fun hC ↦ (mem_sdiff.mp (hW hC)).1
  have hpriv_inj : Set.InjOn priv (W : Set (Finset (ℤ × ℤ))) := by
    intro C₁ hC₁ C₂ hC₂ heq
    have h₁ := (isPrivateSquare_iff_unique.mp (hpriv_spec (hWU hC₁))).2.2
    have h₂ := (isPrivateSquare_iff_unique.mp (hpriv_spec (hWU hC₂))).2.1
    exact (h₁ C₂ (hWU hC₂) (heq ▸ h₂)).symm
  let Lsq : Finset (ℤ × ℤ) := (levelClass e i).biUnion id
  let Psq : Finset (ℤ × ℤ) := W.image priv
  have hdisj : Disjoint Lsq Psq := by
    rw [disjoint_right]
    intro x hxP hxL
    rcases mem_image.mp hxP with ⟨C, hCW, rfl⟩
    rcases mem_biUnion.mp hxL with ⟨D, hDL, hxD⟩
    have huniq := (isPrivateSquare_iff_unique.mp (hpriv_spec (hWU hCW))).2.2
    exact (mem_sdiff.mp (hW hCW)).2 (huniq D (levelClass_subset e i hDL) hxD ▸ hDL)
  have hsub_grid : Lsq ∪ Psq ⊆ grid m := by
    refine union_subset (fun x hxL ↦ ?_) (fun x hxP ↦ ?_)
    · rcases mem_biUnion.mp hxL with ⟨D, hDL, hxD⟩
      exact subset_grid_of_mem_allCards (hU.subset_allCards (levelClass_subset e i hDL)) hxD
    · rcases mem_image.mp hxP with ⟨C, hCW, rfl⟩
      have hxC := (isPrivateSquare_iff_unique.mp (hpriv_spec (hWU hCW))).2.1
      exact subset_grid_of_mem_allCards (hU.subset_allCards (hWU hCW)) hxC
  have hcard_le := card_le_card hsub_grid
  rw [card_union_of_disjoint hdisj, card_grid, card_biUnion_levelClass hU e i,
    card_image_of_injOn hpriv_inj] at hcard_le
  exact hcard_le

/-- Specializing the layer-by-layer square-budget bound to `W = U \ L_i` gives
`3 |L_i| + |U| ≤ m^2`. -/
theorem three_mul_card_levelClass_add_card_le_sq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (e : Fin U.card ≃ U) (i : ℕ) :
    3 * (levelClass e i).card + U.card ≤ m ^ 2 := by
  have h := four_mul_card_levelClass_add_card_le_sq hU e i Subset.rfl
  have hsub : levelClass e i ⊆ U := levelClass_subset e i
  have hle : (levelClass e i).card ≤ U.card := card_le_card hsub
  rw [card_sdiff_of_subset hsub] at h
  omega

/-- Every irredundant cover `U` of `G_m` (`m ≥ 2`) satisfies `|U| ≤ 5 m^2 / 8`. -/
theorem card_le_five_mul_sq_div_eight {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 2 ≤ m) (hU : IsIrredundantCover m U) :
    U.card ≤ 5 * m ^ 2 / 8 := by
  have hx_grid : ((1 : ℤ), (1 : ℤ)) ∈ grid m := by
    rw [mem_grid]
    omega
  obtain ⟨C₀, hC₀, _⟩ := coverMult_pos_iff.mp (hU.one_le_coverMult hx_grid)
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  have hpos_h : 1 ≤ levelHeight e :=
    (one_le_cardLevel e ⟨C₀, hC₀⟩).trans (cardLevel_le_levelHeight e ⟨C₀, hC₀⟩)
  have hIcc_ne : (Icc 1 (levelHeight e)).Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, hpos_h⟩⟩
  obtain ⟨i₀, _, hmax⟩ :=
    (Icc 1 (levelHeight e)).exists_max_image (fun i ↦ (levelClass e i).card) hIcc_ne
  have hsum : U.card = ∑ i ∈ Icc 1 5, (levelClass e i).card :=
    (sum_card_levelClass_Icc_five hU e).symm
  have hsum_le : ∑ i ∈ Icc 1 5, (levelClass e i).card ≤ 5 * (levelClass e i₀).card := by
    have hbound : ∀ i ∈ Icc 1 5, (levelClass e i).card ≤ (levelClass e i₀).card := by
      intro i hi
      by_cases hih : i ≤ levelHeight e
      · exact hmax i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, hih⟩)
      · have hemp : levelClass e i = ∅ := by
          ext C
          simp only [mem_levelClass, notMem_empty, iff_false, not_exists]
          intro hCU hCi
          exact hih (hCi ▸ cardLevel_le_levelHeight e ⟨C, hCU⟩)
        rw [hemp, card_empty]
        exact Nat.zero_le _
    calc
      ∑ i ∈ Icc 1 5, (levelClass e i).card
          ≤ ∑ _i ∈ Icc 1 5, (levelClass e i₀).card := sum_le_sum hbound
      _ = 5 * (levelClass e i₀).card := by simp [Nat.card_Icc]
  have hlarge : U.card ≤ 5 * (levelClass e i₀).card := hsum.trans_le hsum_le
  have hbudget : 3 * (levelClass e i₀).card + U.card ≤ m ^ 2 :=
    three_mul_card_levelClass_add_card_le_sq hU e i₀
  omega

/-- For every `m ≥ 2`, the maximum irredundant cover size `F(m)` satisfies `F(m) ≤ 5 m^2 / 8` in
`ℕ`. -/
theorem maxIrredundantCard_le_five_mul_sq_div_eight {m : ℕ} (hm : 2 ≤ m) :
    maxIrredundantCard m ≤ 5 * m ^ 2 / 8 :=
  maxIrredundantCard_le_of_forall fun _ hU ↦ card_le_five_mul_sq_div_eight hm hU

/-- For every `m ≥ 2`, the maximum irredundant cover size `F(m)` satisfies
`F(m) ≤ ⌊5 m^2 / 8⌋`. -/
theorem maxIrredundantCard_le_floor_five_mul_sq_div_eight {m : ℕ} (hm : 2 ≤ m) :
    (maxIrredundantCard m : ℤ) ≤ Int.floor ((5 * (m : ℚ) ^ 2) / 8) := by
  have hnat := maxIrredundantCard_le_five_mul_sq_div_eight hm
  have hmul : 8 * maxIrredundantCard m ≤ 5 * m ^ 2 := by omega
  have hrat : (8 : ℚ) * (maxIrredundantCard m : ℚ) ≤ 5 * (m : ℚ) ^ 2 := by
    exact_mod_cast hmul
  rw [Int.le_floor]
  push_cast
  linarith

/-- Specialization of the general layer-counting bound to `m = 10`: `F(10) ≤ 62`. -/
theorem maxIrredundantCard_ten_le_sixtyTwo : maxIrredundantCard 10 ≤ 62 := by
  have h := maxIrredundantCard_le_five_mul_sq_div_eight (by decide : 2 ≤ 10)
  omega

end Papers.arxiv_2609_10063
