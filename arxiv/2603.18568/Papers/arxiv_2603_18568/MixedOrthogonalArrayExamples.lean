module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2603_18568.MixedOrthogonalArray

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming

/-!
# Concrete Section 3 Mixed Orthogonal Array Examples over `𝔽_4` and `𝔽_2`

This module formalizes the worked examples in Section 3 of Maryam Bajalan, Peter Boyvalenkov, and
Ferruh Özbudak, *Some structural properties of mixed orthogonal arrays and their irredundancy*
(`arXiv:2603.18568v1`), under standard Lean axioms.

## Main declarations

- `mixedAlphabet`, `gf4Alpha`, `gf4EquivFin4`, `zmod2EquivFin2`, `mixedAlphaEquivFin`: heterogeneous
  alphabet `(𝔽_4, 𝔽_2, ..., 𝔽_2)` and explicit coordinate equivalences to finite types.
- `exampleE1`, `exampleE1_isMOA`, `exampleE1_subarrayIndex`, `exampleE1_minHammingDist`,
  `exampleE1_isMOAMDS`, `exampleE1_minIndex`, `exampleE1_strict_last_singleton_ineq`:
  Examples 3.2 and 3.6, an MDS `MOA(8, 5, (2^2, 2, 2, 2, 2), 2)` with explicit
  subset indices `λ_{i_1, i_2} ∈ {1, 2}` and strict final Singleton inequality `8 < 16`.
- `exampleLh1`, `exampleLh2`: Example 3.9, separating `minIndex = 1` from the MDS
  property for `MOA(8, 3, (2^2, 2, 2), 2)` and `MOA(16, 3, (2^2, 2, 2), 2)`.
- `exampleNearMDS`, `exampleNearMDS_isMOA`, `exampleNearMDS_minHammingDist`,
  `exampleNearMDS_almostMDS`: Example 3.11, an almost-MDS
  `MOA(16, 4, (2^2, 2, 2, 2), 3)` with `d_H = 1`, `minIndex = 1`, and Singleton defect `1`.

## Source correspondence

- Example 3.2 and Example 3.6: `exampleE1`, `exampleE1_subarrayIndex`, and
  accompanying theorems.
- Example 3.9: `exampleLh1` and `exampleLh2`.
- Example 3.11: `exampleNearMDS` and accompanying theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18568

/-! ### Heterogeneous Alphabet `(𝔽_4, 𝔽_2, ..., 𝔽_2)` -/

/-- Heterogeneous alphabet `(𝔽_4, 𝔽_2, ..., 𝔽_2)` of length `s + 1`. -/
@[expose] def mixedAlphabet (s : ℕ) : Fin (s + 1) → Type :=
  Fin.cases (GaloisField 2 2) (fun _ ↦ ZMod 2)

/-- Local `Fintype` instance on `GaloisField 2 2`. -/
noncomputable local instance instFintypeGF4 : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- Local `DecidableEq` instance on `GaloisField 2 2`. -/
noncomputable local instance instDecidableEqGF4 : DecidableEq (GaloisField 2 2) :=
  Classical.decEq (GaloisField 2 2)

/-- Scoped `Fintype` instance on `mixedAlphabet s j`. -/
noncomputable scoped instance instFintypeMixedAlphabet (s : ℕ) :
    ∀ j : Fin (s + 1), Fintype (mixedAlphabet s j) :=
  Fin.cases (inferInstance : Fintype (GaloisField 2 2))
    (fun _ ↦ (inferInstance : Fintype (ZMod 2)))

/-- Scoped `DecidableEq` instance on `mixedAlphabet s j`. -/
noncomputable scoped instance instDecidableEqMixedAlphabet (s : ℕ) :
    ∀ j : Fin (s + 1), DecidableEq (mixedAlphabet s j) :=
  Fin.cases (inferInstance : DecidableEq (GaloisField 2 2))
    (fun _ ↦ (inferInstance : DecidableEq (ZMod 2)))

private lemma card_gf4 : Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  norm_num

lemma exists_gf4_alpha : ∃ x : GaloisField 2 2, x ≠ 0 ∧ x ≠ 1 := by
  have hsub : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
  have hsdiff : 0 < ((Finset.univ : Finset (GaloisField 2 2)) \ {0, 1}).card := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ({0, 1} : Finset (GaloisField 2 2)))
    rw [Finset.card_univ, card_gf4] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hsdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- A primitive element `α ∈ 𝔽_4 \ {0, 1}`. -/
@[expose] noncomputable def gf4Alpha : GaloisField 2 2 :=
  Classical.choose exists_gf4_alpha

lemma gf4Alpha_ne_zero : gf4Alpha ≠ 0 :=
  (Classical.choose_spec exists_gf4_alpha).1

lemma gf4Alpha_ne_one : gf4Alpha ≠ 1 :=
  (Classical.choose_spec exists_gf4_alpha).2

lemma gf4Alpha_add_one_ne_zero : gf4Alpha + 1 ≠ 0 := by
  intro h
  have h1 : gf4Alpha + 1 + 1 = 0 + 1 := congrArg (· + 1) h
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
  exact gf4Alpha_ne_one h1

lemma gf4Alpha_add_one_ne_one : gf4Alpha + 1 ≠ 1 := by
  intro h
  exact gf4Alpha_ne_zero (add_right_cancel (h.trans (zero_add (1 : GaloisField 2 2)).symm))

lemma gf4Alpha_add_one_ne_self : gf4Alpha + 1 ≠ gf4Alpha := by
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero gf4Alpha).symm))

/-- Bijection between `GaloisField 2 2` and `Fin 4` sending `0, 1, α, α + 1` to `0, 1, 2, 3`. -/
@[expose] noncomputable def gf4EquivFin4 : GaloisField 2 2 ≃ Fin 4 := by
  let f : Fin 4 → GaloisField 2 2 := ![0, 1, gf4Alpha, gf4Alpha + 1]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
    all_goals first
      | rfl
      | exact absurd hij zero_ne_one
      | exact absurd hij.symm zero_ne_one
      | exact absurd hij gf4Alpha_ne_zero.symm
      | exact absurd hij gf4Alpha_ne_zero
      | exact absurd hij gf4Alpha_add_one_ne_zero.symm
      | exact absurd hij gf4Alpha_add_one_ne_zero
      | exact absurd hij gf4Alpha_ne_one.symm
      | exact absurd hij gf4Alpha_ne_one
      | exact absurd hij gf4Alpha_add_one_ne_one.symm
      | exact absurd hij gf4Alpha_add_one_ne_one
      | exact absurd hij gf4Alpha_add_one_ne_self.symm
      | exact absurd hij gf4Alpha_add_one_ne_self
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, card_gf4]⟩)).symm

/-- Bijection between `ZMod 2` and `Fin 2`. -/
@[expose] noncomputable def zmod2EquivFin2 : ZMod 2 ≃ Fin 2 := by
  let f : Fin 2 → ZMod 2 := ![0, 1]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩)).symm

/-- Coordinatewise equivalence between `mixedAlphabet s j` and `Fin (if j = 0 then 4 else 2)`. -/
@[expose] noncomputable def mixedAlphaEquivFin (s : ℕ) (j : Fin (s + 1)) :
    mixedAlphabet s j ≃ Fin (if j = 0 then 4 else 2) :=
  Fin.cases gf4EquivFin4 (fun _ ↦ zmod2EquivFin2) j

private lemma mixedAlphabet_card (s : ℕ) (j : Fin (s + 1)) :
    Fintype.card (mixedAlphabet s j) = 2 ^ (if j = 0 then 2 else 1) := by
  rw [Fintype.card_congr (mixedAlphaEquivFin s j), Fintype.card_fin]
  split_ifs <;> decide

private lemma mixedAlphabet_card_antitone (s : ℕ) :
    Antitone (fun j : Fin (s + 1) ↦ Fintype.card (mixedAlphabet s j)) := by
  intro a b hab
  simp_rw [mixedAlphabet_card]
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte]; split_ifs <;> decide
  · have hb : b ≠ 0 := by intro hb; subst hb; exact ha (Fin.le_zero_iff.mp hab)
    simp [ha, hb]

private lemma moa_of_fin_equiv {M s t : ℕ}
    {α β : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    (e : ∀ j, α j ≃ β j) (A : Fin M → ∀ j, α j)
    (hB : IsMixedOrthogonalArray (fun r j ↦ e j (A r j)) t) :
    IsMixedOrthogonalArray A t := by
  classical
  refine ⟨hB.1, fun j ↦ Fintype.card_congr (e j) ▸ hB.2.1 j, fun cols u v ↦ ?_⟩
  let eTuple : (∀ k : Fin t, α (cols k)) ≃ (∀ k : Fin t, β (cols k)) :=
    Equiv.piCongrRight fun k ↦ e (cols k)
  have hfilter :
      ∀ w : ∀ k : Fin t, α (cols k),
        (Finset.univ.filter fun r : Fin M ↦ (fun k ↦ A r (cols k)) = w) =
          (Finset.univ.filter fun r : Fin M ↦ (fun k ↦ e (cols k) (A r (cols k))) = eTuple w) := by
    intro w
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eTuple]
    exact ⟨fun h ↦ funext fun k ↦ congrArg (e (cols k)) (congrFun h k),
      fun h ↦ funext fun k ↦ (e (cols k)).injective (congrFun h k)⟩
  rw [hfilter u, hfilter v]
  exact hB.2.2 cols (eTuple u) (eTuple v)

private lemma moa_two_of_pairwise {M s : ℕ} [NeZero M]
    {β : Fin s → Type*} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (B : Fin M → ∀ j, β j)
    (h : ∀ (j₀ j₁ : Fin s), j₀ ≠ j₁ → ∀ (a₀ : β j₀) (a₁ : β j₁) (b₀ : β j₀) (b₁ : β j₁),
      (Finset.univ.filter fun r : Fin M ↦ B r j₀ = a₀ ∧ B r j₁ = a₁).card =
        (Finset.univ.filter fun r : Fin M ↦ B r j₀ = b₀ ∧ B r j₁ = b₁).card) :
    IsMixedOrthogonalArray B 2 := by
  rw [isMixedOrthogonalArray_iff]
  intro cols u v
  have hne : cols 0 ≠ cols 1 := fun heq ↦ absurd (cols.injective heq) (by decide)
  have hfilt :
      ∀ w : ∀ k : Fin 2, β (cols k),
        (Finset.univ.filter fun r : Fin M ↦ (fun k ↦ B r (cols k)) = w) =
          (Finset.univ.filter fun r : Fin M ↦ B r (cols 0) = w 0 ∧ B r (cols 1) = w 1) := by
    intro w; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_fin_two]
  rw [hfilt u, hfilt v]
  exact h (cols 0) (cols 1) hne (u 0) (u 1) (v 0) (v 1)

private lemma moa_three_of_triplewise {M s : ℕ} [NeZero M]
    {β : Fin s → Type*} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (B : Fin M → ∀ j, β j)
    (h : ∀ (j₀ j₁ j₂ : Fin s), j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ →
      ∀ (a₀ : β j₀) (a₁ : β j₁) (a₂ : β j₂) (b₀ : β j₀) (b₁ : β j₁) (b₂ : β j₂),
        (Finset.univ.filter fun r : Fin M ↦
            B r j₀ = a₀ ∧ B r j₁ = a₁ ∧ B r j₂ = a₂).card =
          (Finset.univ.filter fun r : Fin M ↦
            B r j₀ = b₀ ∧ B r j₁ = b₁ ∧ B r j₂ = b₂).card) :
    IsMixedOrthogonalArray B 3 := by
  rw [isMixedOrthogonalArray_iff]
  intro cols u v
  have h01 : cols 0 ≠ cols 1 := fun heq ↦ absurd (cols.injective heq) (by decide)
  have h02 : cols 0 ≠ cols 2 := fun heq ↦ absurd (cols.injective heq) (by decide)
  have h12 : cols 1 ≠ cols 2 := fun heq ↦ absurd (cols.injective heq) (by decide)
  have hfilt :
      ∀ w : ∀ k : Fin 3, β (cols k),
        (Finset.univ.filter fun r : Fin M ↦ (fun k ↦ B r (cols k)) = w) =
          (Finset.univ.filter fun r : Fin M ↦
            B r (cols 0) = w 0 ∧ B r (cols 1) = w 1 ∧ B r (cols 2) = w 2) := by
    intro w; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    refine ⟨fun hall ↦ ⟨hall 0, hall 1, hall 2⟩, fun ⟨h0, h1, h2⟩ k ↦ ?_⟩
    fin_cases k <;> assumption
  rw [hfilt u, hfilt v]
  exact h (cols 0) (cols 1) (cols 2) h01 h02 h12 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

private lemma minHammingDist_of_fin_equiv {M s : ℕ}
    {α β : Fin s → Type*} [∀ j, DecidableEq (α j)] [∀ j, DecidableEq (β j)]
    (e : ∀ j, α j ≃ β j) (A : Fin M → ∀ j, α j) :
    arrayMinHammingDist A = arrayMinHammingDist (fun r j ↦ e j (A r j)) := by
  let φ : (∀ j, α j) → (∀ j, β j) := fun x j ↦ e j (x j)
  have hrange : Set.range (fun r j ↦ e j (A r j)) = φ '' Set.range A := by
    ext y; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, φ]
  rw [arrayMinHammingDist_def, arrayMinHammingDist_def, hrange]
  refine (Set.hammingMinDist_image φ fun x _ y _ _ ↦ ?_).symm
  simp only [hammingDist, φ, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma minHammingDist_eq_one_of_pair {M s : ℕ}
    {β : Fin s → Type*} [∀ j, DecidableEq (β j)]
    (B : Fin M → ∀ j, β j) {r₁ r₂ : Fin M}
    (hne : B r₁ ≠ B r₂) (hd : hammingDist (B r₁) (B r₂) = 1) :
    arrayMinHammingDist B = 1 := by
  apply le_antisymm
  · exact (Set.hammingMinDist_le (x := B r₁) (y := B r₂)
      (Set.mem_range_self r₁) (Set.mem_range_self r₂) hne).trans_eq hd
  · exact Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr
      ⟨B r₁, Set.mem_range_self r₁, B r₂, Set.mem_range_self r₂, hne⟩)

/-! ### Examples 3.2 and 3.6 -/

/-- Coordinate table for `exampleE1`. -/
@[expose] def tableE1 : Fin 8 → ∀ j : Fin 5, Fin (if j = 0 then 4 else 2) := fun r j ↦
  match r, j with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 0 | 4, 4 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0 | 5, 3 => 1 | 5, 4 => 0
  | 6, 0 => 3 | 6, 1 => 0 | 6, 2 => 1 | 6, 3 => 1 | 6, 4 => 0
  | 7, 0 => 3 | 7, 1 => 1 | 7, 2 => 0 | 7, 3 => 0 | 7, 4 => 1

/-- An `MOA(8, 5, (2^2, 2, 2, 2, 2), 2)` attaining the Singleton-type bound (`MDS`) with
`minIndex = 1` and strict final Singleton inequality `8 < 16`. -/
@[expose] noncomputable def exampleE1 : Fin 8 → ∀ j : Fin 5, mixedAlphabet 4 j := fun r j ↦
  (mixedAlphaEquivFin 4 j).symm (tableE1 r j)

theorem exampleE1_isMOA : IsMixedOrthogonalArray exampleE1 2 := by
  refine moa_of_fin_equiv (mixedAlphaEquivFin 4) exampleE1 ?_
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 4 j (exampleE1 r j)) = tableE1 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 4 j).apply_symm_apply _
  rw [hcomp]
  exact moa_two_of_pairwise tableE1 (by decide)

/-- Explicit subset indices `λ_{i_1, i_2}` for Example 3.2: `1` when column `0` is
selected and `2` when both selected columns lie in `{1, 2, 3, 4}`. -/
theorem exampleE1_subarrayIndex (cols : Fin 2 ↪ Fin 5) :
    subarrayIndex exampleE1 cols = if 0 ∈ Finset.univ.image cols then 1 else 2 := by
  rw [subarrayIndex_def, Fintype.card_fin, Fin.prod_univ_two]
  simp_rw [mixedAlphabet_card]
  have hmem : (0 ∈ Finset.univ.image cols) ↔ (cols 0 = 0 ∨ cols 1 = 0) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, eq_comm]
  rw [if_congr hmem rfl rfl]
  have hne : cols 0 ≠ cols 1 := fun h ↦ absurd (cols.injective h) (by decide)
  generalize hc₀ : cols 0 = c₀ at hne ⊢
  generalize hc₁ : cols 1 = c₁ at hne ⊢
  fin_cases c₀ <;> fin_cases c₁ <;> simp_all

theorem exampleE1_minHammingDist : arrayMinHammingDist exampleE1 = 3 := by
  rw [minHammingDist_of_fin_equiv (mixedAlphaEquivFin 4) exampleE1]
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 4 j (exampleE1 r j)) = tableE1 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 4 j).apply_symm_apply _
  rw [hcomp]
  apply le_antisymm
  · exact (Set.hammingMinDist_le (x := tableE1 0) (y := tableE1 2)
      (Set.mem_range_self 0) (Set.mem_range_self 2) (by decide)).trans (by decide)
  · rw [arrayMinHammingDist_def, Set.hammingMinDist_def]
    refine le_csInf ⟨3, tableE1 0, Set.mem_range_self 0,
      tableE1 2, Set.mem_range_self 2, by decide, rfl⟩ ?_
    rintro d ⟨_, ⟨r₁, rfl⟩, _, ⟨r₂, rfl⟩, hne, rfl⟩
    revert r₁ r₂; decide

theorem exampleE1_isMOAMDS : IsMOAMDS exampleE1 := by
  rw [isMOAMDS_iff, exampleE1_minHammingDist, Fintype.card_fin]
  simp_rw [mixedAlphabet_card]; decide

theorem exampleE1_minIndex : minIndex exampleE1 2 = 1 := by
  rw [minIndex_eq_div_prod_init exampleE1 (mixedAlphabet_card_antitone 4) (by decide),
    Fintype.card_fin]
  simp_rw [mixedAlphabet_card]; decide

theorem exampleE1_strict_last_singleton_ineq :
    (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ arrayMinHammingDist exampleE1 ≤ i.1 + 1),
        2 ^ (if i = 0 then 2 else 1)) <
      ∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 + 1 ≤ 5 - arrayMinHammingDist exampleE1 + 1),
        2 ^ (if i = 0 then 2 else 1) := by
  rw [exampleE1_minHammingDist]; decide

/-! ### Example 3.9 -/

/-- Coordinate table for `exampleLh1`. -/
@[expose] def tableLh1 : Fin 8 → ∀ j : Fin 3, Fin (if j = 0 then 4 else 2) := fun r j ↦
  match r, j with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0
  | 6, 0 => 3 | 6, 1 => 0 | 6, 2 => 1
  | 7, 0 => 3 | 7, 1 => 1 | 7, 2 => 0

/-- An `MOA(8, 3, (2^2, 2, 2), 2)` with `minIndex = 1` and `d_H = 1` that is not MDS. -/
@[expose] noncomputable def exampleLh1 : Fin 8 → ∀ j : Fin 3, mixedAlphabet 2 j := fun r j ↦
  (mixedAlphaEquivFin 2 j).symm (tableLh1 r j)

theorem exampleLh1_isMOA : IsMixedOrthogonalArray exampleLh1 2 := by
  refine moa_of_fin_equiv (mixedAlphaEquivFin 2) exampleLh1 ?_
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 2 j (exampleLh1 r j)) = tableLh1 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 2 j).apply_symm_apply _
  rw [hcomp]
  exact moa_two_of_pairwise tableLh1 (by decide)

theorem exampleLh1_minHammingDist : arrayMinHammingDist exampleLh1 = 1 := by
  rw [minHammingDist_of_fin_equiv (mixedAlphaEquivFin 2) exampleLh1]
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 2 j (exampleLh1 r j)) = tableLh1 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 2 j).apply_symm_apply _
  rw [hcomp]
  exact minHammingDist_eq_one_of_pair tableLh1 (r₁ := 0) (r₂ := 2) (by decide) (by decide)

theorem exampleLh1_minIndex_and_not_mds : minIndex exampleLh1 2 = 1 ∧ ¬ IsMOAMDS exampleLh1 := by
  rw [minIndex_eq_div_prod_init exampleLh1 (mixedAlphabet_card_antitone 2) (by decide),
    isMOAMDS_iff, exampleLh1_minHammingDist, Fintype.card_fin]
  simp_rw [mixedAlphabet_card]; decide

/-- Coordinate table for `exampleLh2`. -/
@[expose] def tableLh2 : Fin 16 → ∀ j : Fin 3, Fin (if j = 0 then 4 else 2) := fun r j ↦
  Fin.cases (⟨r.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4)
    (fun j' ↦ Fin.cases (⟨(r.1 / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
      (fun _ ↦ (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) j') j

/-- An `MOA(16, 3, (2^2, 2, 2), 2)` with `minIndex = 2` and `d_H = 1` that is MDS. -/
@[expose] noncomputable def exampleLh2 : Fin 16 → ∀ j : Fin 3, mixedAlphabet 2 j := fun r j ↦
  (mixedAlphaEquivFin 2 j).symm (tableLh2 r j)

theorem exampleLh2_isMOA : IsMixedOrthogonalArray exampleLh2 2 := by
  refine moa_of_fin_equiv (mixedAlphaEquivFin 2) exampleLh2 ?_
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 2 j (exampleLh2 r j)) = tableLh2 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 2 j).apply_symm_apply _
  rw [hcomp]
  exact moa_two_of_pairwise tableLh2 (by decide)

theorem exampleLh2_minHammingDist : arrayMinHammingDist exampleLh2 = 1 := by
  rw [minHammingDist_of_fin_equiv (mixedAlphaEquivFin 2) exampleLh2]
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 2 j (exampleLh2 r j)) = tableLh2 :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 2 j).apply_symm_apply _
  rw [hcomp]
  exact minHammingDist_eq_one_of_pair tableLh2 (r₁ := 0) (r₂ := 1) (by decide) (by decide)

theorem exampleLh2_minIndex_and_mds : minIndex exampleLh2 2 = 2 ∧ IsMOAMDS exampleLh2 := by
  rw [minIndex_eq_div_prod_init exampleLh2 (mixedAlphabet_card_antitone 2) (by decide),
    isMOAMDS_iff, exampleLh2_minHammingDist, Fintype.card_fin]
  simp_rw [mixedAlphabet_card]; decide

/-! ### Example 3.11 -/

/-- Coordinate table for `exampleNearMDS`. -/
@[expose] def tableNearMDS : Fin 16 → ∀ j : Fin 4, Fin (if j = 0 then 4 else 2) := fun r j ↦
  let b₀ := (r.1 / 8) % 2
  let b₁ := (r.1 / 4) % 2
  let b₂ := (r.1 / 2) % 2
  let b₃ := r.1 % 2
  let p := (b₁ + b₂ + b₃) % 2
  Fin.cases (⟨2 * p + b₀, by omega⟩ : Fin 4)
    (fun j₁ ↦ Fin.cases (⟨b₁, Nat.mod_lt _ (by decide)⟩ : Fin 2)
      (fun j₂ ↦ Fin.cases (⟨b₂, Nat.mod_lt _ (by decide)⟩ : Fin 2)
        (fun _ ↦ (⟨b₃, Nat.mod_lt _ (by decide)⟩ : Fin 2)) j₂) j₁) j

/-- An `MOA(16, 4, (2^2, 2, 2, 2), 3)` with `d_H = 1` and `minIndex = 1` that is almost-MDS. -/
@[expose] noncomputable def exampleNearMDS : Fin 16 → ∀ j : Fin 4, mixedAlphabet 3 j := fun r j ↦
  (mixedAlphaEquivFin 3 j).symm (tableNearMDS r j)

theorem exampleNearMDS_isMOA : IsMixedOrthogonalArray exampleNearMDS 3 := by
  refine moa_of_fin_equiv (mixedAlphaEquivFin 3) exampleNearMDS ?_
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 3 j (exampleNearMDS r j)) = tableNearMDS :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 3 j).apply_symm_apply _
  rw [hcomp]
  exact moa_three_of_triplewise tableNearMDS (by decide)

theorem exampleNearMDS_minHammingDist : arrayMinHammingDist exampleNearMDS = 1 := by
  rw [minHammingDist_of_fin_equiv (mixedAlphaEquivFin 3) exampleNearMDS]
  have hcomp : (fun r j ↦ mixedAlphaEquivFin 3 j (exampleNearMDS r j)) = tableNearMDS :=
    funext fun r ↦ funext fun j ↦ (mixedAlphaEquivFin 3 j).apply_symm_apply _
  rw [hcomp]
  exact minHammingDist_eq_one_of_pair tableNearMDS (r₁ := 0) (r₂ := 8) (by decide) (by decide)

theorem exampleNearMDS_almostMDS :
    minIndex exampleNearMDS 3 = 1 ∧
      singletonDefect exampleNearMDS 2 ![2, 1, 1, 1] = 1 ∧
      IsAlmostMDSMOA exampleNearMDS 2 ![2, 1, 1, 1] := by
  rw [minIndex_eq_div_prod_init exampleNearMDS (mixedAlphabet_card_antitone 3) (by decide),
    singletonDefect_def, isAlmostMDSMOA_iff, exampleNearMDS_minHammingDist, Fintype.card_fin]
  simp_rw [mixedAlphabet_card]; decide

end Papers.arxiv_2603_18568

end
