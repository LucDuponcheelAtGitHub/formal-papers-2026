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

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Irredundant `2 × 2` Card Covers of Square Grids

This module formalizes the foundational definitions of Aksel Eruysal and S. Kaan Gürbüzer,
*"Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards"*
(`arXiv:2609.10063v2`), under standard Lean axioms. It defines the `m × m` square grid `G_m`,
axis-aligned `2 × 2` cards `C_{a,b}`, boundary and interior grid squares and cards, configurations,
square covering multiplicities, private squares, irredundant covers, the extremal function `F(m)`,
multiplicity classes, private-square surplus, cover defect, and `3 × 3` footprints.

## Main declarations

- `Papers.arxiv_2609_10063.grid`, `Papers.arxiv_2609_10063.cardAt`,
  `Papers.arxiv_2609_10063.allCards`: the `m × m` grid `G_m`, `2 × 2` cards `C_{a,b}`, and the
  full card family `𝒞_m`.
- `Papers.arxiv_2609_10063.boundaryGrid`, `Papers.arxiv_2609_10063.interiorGrid`,
  `Papers.arxiv_2609_10063.IsBoundaryCard`, `Papers.arxiv_2609_10063.cornerCards`,
  `Papers.arxiv_2609_10063.nonCornerBoundaryCards`,
  `Papers.arxiv_2609_10063.interiorCards`, `Papers.arxiv_2609_10063.GridSide`,
  `Papers.arxiv_2609_10063.sideCard`: boundary/interior grid squares and card classes.
- `Papers.arxiv_2609_10063.IsConfiguration`, `Papers.arxiv_2609_10063.coverMult`,
  `Papers.arxiv_2609_10063.IsPrivateSquare`,
  `Papers.arxiv_2609_10063.IsIrredundantCover`,
  `Papers.arxiv_2609_10063.maxIrredundantCard`: configurations, multiplicities `μ(x)`, private
  squares, irredundant covers, and the maximum irredundant cover cardinality `F(m)`.
- `Papers.arxiv_2609_10063.multClass`, `Papers.arxiv_2609_10063.multCount`,
  `Papers.arxiv_2609_10063.privateSurplus`, `Papers.arxiv_2609_10063.interiorSurplus`,
  `Papers.arxiv_2609_10063.coverDefect`, `Papers.arxiv_2609_10063.footprint`: multiplicity
  classes `S_j`, counts `s_j`, surpluses `p_U` and `E`, defect `D_U`, and `3 × 3` footprints
  `Φ(x)`.

## Source correspondence

- `\label{sec:definitions}` (`arXiv:2609.10063v2`, lines 213–293, Definitions 2.1–2.5): `grid`,
  `cardAt`, `allCards`, `boundaryGrid`, `interiorGrid`, `IsBoundaryCard`, `IsConfiguration`,
  `coverMult`, `IsPrivateSquare`, `IsIrredundantCover`, `maxIrredundantCard`, `multClass`,
  `multCount`, `privateSurplus`, `coverDefect`, `footprint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-! ### Grid squares and `2 × 2` cards -/

/-- The `m × m` square grid `G_m = {1, …, m} × {1, …, m}` in `ℤ × ℤ`. -/
def grid (m : ℕ) : Finset (ℤ × ℤ) :=
  Icc (1 : ℤ) (m : ℤ) ×ˢ Icc (1 : ℤ) (m : ℤ)

theorem grid_def (m : ℕ) :
    grid m = Icc (1 : ℤ) (m : ℤ) ×ˢ Icc (1 : ℤ) (m : ℤ) := by rfl

@[simp]
theorem mem_grid {m : ℕ} {x : ℤ × ℤ} :
    x ∈ grid m ↔ (1 ≤ x.1 ∧ x.1 ≤ (m : ℤ)) ∧ (1 ≤ x.2 ∧ x.2 ≤ (m : ℤ)) := by
  simp [grid]

@[simp]
theorem card_grid (m : ℕ) : (grid m).card = m ^ 2 := by
  simp [grid, Int.card_Icc, sq]

theorem grid_nonempty {m : ℕ} (hm : 1 ≤ m) : (grid m).Nonempty := by
  refine ⟨(1, 1), ?_⟩
  simp
  omega

/-- The `2 × 2` card `C_{a,b} = {a, a + 1} × {b, b + 1}` with upper-left corner `(a, b) ∈ ℤ × ℤ`. -/
def cardAt (a b : ℤ) : Finset (ℤ × ℤ) :=
  Icc a (a + 1) ×ˢ Icc b (b + 1)

theorem cardAt_def (a b : ℤ) :
    cardAt a b = Icc a (a + 1) ×ˢ Icc b (b + 1) := by rfl

@[simp]
theorem mem_cardAt {a b : ℤ} {x : ℤ × ℤ} :
    x ∈ cardAt a b ↔ (x.1 = a ∨ x.1 = a + 1) ∧ (x.2 = b ∨ x.2 = b + 1) := by
  simp only [cardAt, mem_product, mem_Icc]
  omega

theorem mem_cardAt_iff_le {a b : ℤ} {x : ℤ × ℤ} :
    x ∈ cardAt a b ↔ (a ≤ x.1 ∧ x.1 ≤ a + 1) ∧ (b ≤ x.2 ∧ x.2 ≤ b + 1) := by
  simp [cardAt]

theorem cardAt_eq_insert (a b : ℤ) :
    cardAt a b = {(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)} := by
  ext ⟨x, y⟩
  simp only [mem_cardAt, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

@[simp]
theorem card_cardAt (a b : ℤ) : (cardAt a b).card = 4 := by
  rw [cardAt, card_product, Int.card_Icc, Int.card_Icc]
  have ha : (a + 1 + 1 - a).toNat = 2 := by omega
  have hb : (b + 1 + 1 - b).toNat = 2 := by omega
  rw [ha, hb]

theorem cardAt_nonempty (a b : ℤ) : (cardAt a b).Nonempty :=
  ⟨(a, b), by simp⟩

theorem cardAt_injective : Function.Injective2 cardAt := by
  intro a₁ a₂ b₁ b₂ h
  have h₁ : (a₁, b₁) ∈ cardAt a₂ b₂ := h ▸ by simp
  have h₂ : (a₂, b₂) ∈ cardAt a₁ b₁ := h.symm ▸ by simp
  simp only [mem_cardAt] at h₁ h₂
  omega

@[simp]
theorem cardAt_eq_cardAt_iff {a₁ b₁ a₂ b₂ : ℤ} :
    cardAt a₁ b₁ = cardAt a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ cardAt_injective h, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

@[simp]
theorem cardAt_subset_grid_iff {m : ℕ} {a b : ℤ} :
    cardAt a b ⊆ grid m ↔ (1 ≤ a ∧ a ≤ (m : ℤ) - 1) ∧ (1 ≤ b ∧ b ≤ (m : ℤ) - 1) := by
  constructor
  · intro h
    have h₁ := mem_grid.mp (h (by simp : (a, b) ∈ cardAt a b))
    have h₂ := mem_grid.mp (h (by simp : (a + 1, b + 1) ∈ cardAt a b))
    omega
  · rintro ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ ⟨x, y⟩ hxy
    rw [mem_cardAt] at hxy
    rw [mem_grid]
    omega

/-- The family `𝒞_m = {C_{a,b} : 1 ≤ a, b ≤ m - 1}` of all `2 × 2` cards inside `G_m`. -/
def allCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Icc (1 : ℤ) ((m : ℤ) - 1) ×ˢ Icc (1 : ℤ) ((m : ℤ) - 1)).image fun p ↦ cardAt p.1 p.2

theorem allCards_def (m : ℕ) :
    allCards m =
      (Icc (1 : ℤ) ((m : ℤ) - 1) ×ˢ Icc (1 : ℤ) ((m : ℤ) - 1)).image fun p ↦ cardAt p.1 p.2 := by
  rfl

@[simp]
theorem mem_allCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ allCards m ↔
      ∃ a b : ℤ, (1 ≤ a ∧ a ≤ (m : ℤ) - 1) ∧ (1 ≤ b ∧ b ≤ (m : ℤ) - 1) ∧ C = cardAt a b := by
  simp only [allCards, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem cardAt_mem_allCards {m : ℕ} {a b : ℤ} :
    cardAt a b ∈ allCards m ↔ (1 ≤ a ∧ a ≤ (m : ℤ) - 1) ∧ (1 ≤ b ∧ b ≤ (m : ℤ) - 1) := by
  simp only [mem_allCards, eq_comm (a := cardAt a b), cardAt_eq_cardAt_iff]
  constructor
  · rintro ⟨a', b', ha', hb', rfl, rfl⟩
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, ha, hb, rfl, rfl⟩

theorem subset_grid_of_mem_allCards {m : ℕ} {C : Finset (ℤ × ℤ)} (hC : C ∈ allCards m) :
    C ⊆ grid m := by
  rcases mem_allCards.mp hC with ⟨a, b, ha, hb, rfl⟩
  exact cardAt_subset_grid_iff.mpr ⟨ha, hb⟩

theorem card_eq_four_of_mem_allCards {m : ℕ} {C : Finset (ℤ × ℤ)} (hC : C ∈ allCards m) :
    C.card = 4 := by
  rcases mem_allCards.mp hC with ⟨a, b, _, _, rfl⟩
  exact card_cardAt a b

@[simp]
theorem card_allCards {m : ℕ} (hm : 1 ≤ m) : (allCards m).card = (m - 1) ^ 2 := by
  rw [allCards, card_image_of_injective]
  · simp only [card_product, Int.card_Icc]
    have hto : ((m : ℤ) - 1 + 1 - 1).toNat = m - 1 := by omega
    rw [hto, sq]
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨rfl, rfl⟩ := cardAt_injective h
    rfl

/-! ### Boundary and interior squares and cards -/

/-- The boundary squares `∂G_m = {(i, j) ∈ G_m : i ∈ {1, m} or j ∈ {1, m}}`. -/
def boundaryGrid (m : ℕ) : Finset (ℤ × ℤ) :=
  (grid m).filter fun x ↦ (x.1 = 1 ∨ x.1 = (m : ℤ)) ∨ (x.2 = 1 ∨ x.2 = (m : ℤ))

theorem boundaryGrid_def (m : ℕ) :
    boundaryGrid m =
      (grid m).filter fun x ↦ (x.1 = 1 ∨ x.1 = (m : ℤ)) ∨ (x.2 = 1 ∨ x.2 = (m : ℤ)) := by
  rfl

@[simp]
theorem mem_boundaryGrid {m : ℕ} {x : ℤ × ℤ} :
    x ∈ boundaryGrid m ↔
      x ∈ grid m ∧ ((x.1 = 1 ∨ x.1 = (m : ℤ)) ∨ (x.2 = 1 ∨ x.2 = (m : ℤ))) := by
  simp [boundaryGrid]

theorem boundaryGrid_subset_grid (m : ℕ) : boundaryGrid m ⊆ grid m :=
  filter_subset _ _

/-- The interior squares `I_m = G_m \ ∂G_m`. -/
def interiorGrid (m : ℕ) : Finset (ℤ × ℤ) :=
  grid m \ boundaryGrid m

theorem interiorGrid_def (m : ℕ) : interiorGrid m = grid m \ boundaryGrid m := by rfl

@[simp]
theorem mem_interiorGrid {m : ℕ} {x : ℤ × ℤ} :
    x ∈ interiorGrid m ↔ x ∈ grid m ∧ x ∉ boundaryGrid m := by
  simp [interiorGrid]

theorem mem_interiorGrid_iff_Icc {m : ℕ} {x : ℤ × ℤ} :
    x ∈ interiorGrid m ↔
      (2 ≤ x.1 ∧ x.1 ≤ (m : ℤ) - 1) ∧ (2 ≤ x.2 ∧ x.2 ≤ (m : ℤ) - 1) := by
  simp only [mem_interiorGrid, mem_boundaryGrid, mem_grid]
  omega

theorem interiorGrid_eq_product (m : ℕ) :
    interiorGrid m = Icc (2 : ℤ) ((m : ℤ) - 1) ×ˢ Icc (2 : ℤ) ((m : ℤ) - 1) := by
  ext x
  rw [mem_interiorGrid_iff_Icc]
  simp

theorem interiorGrid_subset_grid (m : ℕ) : interiorGrid m ⊆ grid m :=
  sdiff_subset

theorem disjoint_boundaryGrid_interiorGrid (m : ℕ) :
    Disjoint (boundaryGrid m) (interiorGrid m) :=
  disjoint_sdiff

theorem boundaryGrid_union_interiorGrid (m : ℕ) :
    boundaryGrid m ∪ interiorGrid m = grid m :=
  union_sdiff_of_subset (boundaryGrid_subset_grid m)

@[simp]
theorem card_interiorGrid (m : ℕ) : (interiorGrid m).card = (m - 2) ^ 2 := by
  rw [interiorGrid_eq_product, card_product, Int.card_Icc]
  have hto : ((m : ℤ) - 1 + 1 - 2).toNat = m - 2 := by omega
  rw [hto, sq]

@[simp]
theorem card_boundaryGrid {m : ℕ} (hm : 2 ≤ m) :
    (boundaryGrid m).card = 4 * m - 4 := by
  have hunion := card_union_of_disjoint (disjoint_boundaryGrid_interiorGrid m)
  rw [boundaryGrid_union_interiorGrid, card_grid, card_interiorGrid] at hunion
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hring : (2 + k) ^ 2 = (4 * (2 + k) - 4) + k ^ 2 := by
    have : 4 * (2 + k) - 4 = 4 + 4 * k := by omega
    rw [this]
    ring
  have hsub : 2 + k - 2 = k := by omega
  rw [hsub] at hunion
  omega

/-- A card `C ∈ 𝒞_m` is a boundary card if `C = C_{a,b}` with `a ∈ {1, m - 1}` or
`b ∈ {1, m - 1}`. -/
def IsBoundaryCard (m : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C ∈ allCards m ∧
    ∃ a b : ℤ, C = cardAt a b ∧ ((a = 1 ∨ a = (m : ℤ) - 1) ∨ (b = 1 ∨ b = (m : ℤ) - 1))

theorem isBoundaryCard_def (m : ℕ) (C : Finset (ℤ × ℤ)) :
    IsBoundaryCard m C ↔
      C ∈ allCards m ∧
        ∃ a b : ℤ, C = cardAt a b ∧
          ((a = 1 ∨ a = (m : ℤ) - 1) ∨ (b = 1 ∨ b = (m : ℤ) - 1)) := by
  rfl

@[simp]
theorem isBoundaryCard_cardAt_iff {m : ℕ} {a b : ℤ} :
    IsBoundaryCard m (cardAt a b) ↔
      ((1 ≤ a ∧ a ≤ (m : ℤ) - 1) ∧ (1 ≤ b ∧ b ≤ (m : ℤ) - 1)) ∧
        ((a = 1 ∨ a = (m : ℤ) - 1) ∨ (b = 1 ∨ b = (m : ℤ) - 1)) := by
  rw [isBoundaryCard_def]
  simp only [cardAt_mem_allCards, cardAt_eq_cardAt_iff]
  constructor
  · rintro ⟨hmem, a', b', ⟨rfl, rfl⟩, hbd⟩
    exact ⟨hmem, hbd⟩
  · rintro ⟨hmem, hbd⟩
    exact ⟨hmem, a, b, ⟨rfl, rfl⟩, hbd⟩

theorem isBoundaryCard_iff_inter_boundaryGrid_nonempty {m : ℕ} {C : Finset (ℤ × ℤ)}
    (hC : C ∈ allCards m) :
    IsBoundaryCard m C ↔ (C ∩ boundaryGrid m).Nonempty := by
  rcases mem_allCards.mp hC with ⟨a, b, ha, hb, rfl⟩
  rw [isBoundaryCard_cardAt_iff]
  constructor
  · rintro ⟨_, (rfl | rfl) | (rfl | rfl)⟩
    · exact ⟨(1, b), mem_inter.mpr ⟨by simp, mem_boundaryGrid.mpr ⟨by simp; omega, by omega⟩⟩⟩
    · refine ⟨((m : ℤ), b), mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp
      · exact mem_boundaryGrid.mpr ⟨by simp; omega, by omega⟩
    · exact ⟨(a, 1), mem_inter.mpr ⟨by simp, mem_boundaryGrid.mpr ⟨by simp; omega, by omega⟩⟩⟩
    · refine ⟨(a, (m : ℤ)), mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp
      · exact mem_boundaryGrid.mpr ⟨by simp; omega, by omega⟩
  · rintro ⟨x, hx⟩
    rw [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid] at hx
    refine ⟨⟨ha, hb⟩, ?_⟩
    omega

instance instDecidablePredIsBoundaryCard (m : ℕ) : DecidablePred (IsBoundaryCard m) := by
  intro C
  have heq : IsBoundaryCard m C ↔ C ∈ allCards m ∧ (C ∩ boundaryGrid m).Nonempty := by
    by_cases hC : C ∈ allCards m
    · simp [hC, isBoundaryCard_iff_inter_boundaryGrid_nonempty hC]
    · rw [isBoundaryCard_def]
      simp [hC]
  exact decidable_of_iff' _ heq

theorem subset_interiorGrid_of_not_isBoundaryCard {m : ℕ} {C : Finset (ℤ × ℤ)}
    (hC : C ∈ allCards m) (hnb : ¬ IsBoundaryCard m C) :
    C ⊆ interiorGrid m := by
  intro x hxC
  rw [mem_interiorGrid]
  refine ⟨subset_grid_of_mem_allCards hC hxC, fun hxb ↦ hnb ?_⟩
  exact (isBoundaryCard_iff_inter_boundaryGrid_nonempty hC).mpr ⟨x, mem_inter.mpr ⟨hxC, hxb⟩⟩

/-- The four corner cards `C_{1,1}, C_{1,m-1}, C_{m-1,1}, C_{m-1,m-1}` of `G_m`. -/
def cornerCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  {cardAt 1 1, cardAt 1 ((m : ℤ) - 1), cardAt ((m : ℤ) - 1) 1,
    cardAt ((m : ℤ) - 1) ((m : ℤ) - 1)}

theorem cornerCards_def (m : ℕ) :
    cornerCards m =
      {cardAt 1 1, cardAt 1 ((m : ℤ) - 1), cardAt ((m : ℤ) - 1) 1,
        cardAt ((m : ℤ) - 1) ((m : ℤ) - 1)} := by
  rfl

@[simp]
theorem mem_cornerCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ cornerCards m ↔
      C = cardAt 1 1 ∨ C = cardAt 1 ((m : ℤ) - 1) ∨
        C = cardAt ((m : ℤ) - 1) 1 ∨ C = cardAt ((m : ℤ) - 1) ((m : ℤ) - 1) := by
  simp [cornerCards]

theorem cornerCards_subset_allCards {m : ℕ} (hm : 2 ≤ m) :
    cornerCards m ⊆ allCards m := by
  intro C hC
  rcases mem_cornerCards.mp hC with rfl | rfl | rfl | rfl <;>
    · rw [cardAt_mem_allCards]; omega

@[simp]
theorem card_cornerCards {m : ℕ} (hm : 3 ≤ m) : (cornerCards m).card = 4 := by
  rw [cornerCards]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    · simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]; omega

/-- Selected boundary cards in a configuration `U`. -/
def boundaryCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  U.filter (IsBoundaryCard m)

theorem boundaryCards_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    boundaryCards m U = U.filter (IsBoundaryCard m) := by rfl

@[simp]
theorem mem_boundaryCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} {C : Finset (ℤ × ℤ)} :
    C ∈ boundaryCards m U ↔ C ∈ U ∧ IsBoundaryCard m C := by
  simp [boundaryCards]

/-- Selected non-corner boundary cards in `U`. -/
def nonCornerBoundaryCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  boundaryCards m U \ cornerCards m

theorem nonCornerBoundaryCards_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    nonCornerBoundaryCards m U = boundaryCards m U \ cornerCards m := by rfl

@[simp]
theorem mem_nonCornerBoundaryCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} {C : Finset (ℤ × ℤ)} :
    C ∈ nonCornerBoundaryCards m U ↔ C ∈ U ∧ IsBoundaryCard m C ∧ C ∉ cornerCards m := by
  simp [nonCornerBoundaryCards, and_assoc]

/-- Count `N_e` of selected non-corner boundary cards in `U`. -/
def nonCornerBoundaryCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : ℕ :=
  (nonCornerBoundaryCards m U).card

theorem nonCornerBoundaryCount_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    nonCornerBoundaryCount m U = (nonCornerBoundaryCards m U).card := by rfl

/-- Selected interior cards in `U` (cards in `U ∩ 𝒞_m` that are not boundary cards). -/
def interiorCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  U.filter fun C ↦ C ∈ allCards m ∧ ¬ IsBoundaryCard m C

theorem interiorCards_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    interiorCards m U = U.filter fun C ↦ C ∈ allCards m ∧ ¬ IsBoundaryCard m C := by rfl

@[simp]
theorem mem_interiorCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} {C : Finset (ℤ × ℤ)} :
    C ∈ interiorCards m U ↔ C ∈ U ∧ C ∈ allCards m ∧ ¬ IsBoundaryCard m C := by
  simp [interiorCards, and_assoc]

/-- Count `N_{int}` of selected interior cards in `U`. -/
def interiorCardCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : ℕ :=
  (interiorCards m U).card

theorem interiorCardCount_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    interiorCardCount m U = (interiorCards m U).card := by rfl

/-- The four boundary sides of the `m × m` square grid. -/
inductive GridSide : Type
  /-- Top side (`a = 1`). -/
  | top
  /-- Bottom side (`a = m - 1`). -/
  | bottom
  /-- Left side (`b = 1`). -/
  | left
  /-- Right side (`b = m - 1`). -/
  | right
  deriving DecidableEq

/-- The `t`-th side-card position along side `s` of `G_m`. -/
def sideCard (m : ℕ) : GridSide → ℤ → Finset (ℤ × ℤ)
  | .top, b => cardAt 1 b
  | .bottom, b => cardAt ((m : ℤ) - 1) b
  | .left, a => cardAt a 1
  | .right, a => cardAt a ((m : ℤ) - 1)

@[simp]
theorem sideCard_top (m : ℕ) (b : ℤ) : sideCard m .top b = cardAt 1 b := by rfl

@[simp]
theorem sideCard_bottom (m : ℕ) (b : ℤ) : sideCard m .bottom b = cardAt ((m : ℤ) - 1) b := by rfl

@[simp]
theorem sideCard_left (m : ℕ) (a : ℤ) : sideCard m .left a = cardAt a 1 := by rfl

@[simp]
theorem sideCard_right (m : ℕ) (a : ℤ) : sideCard m .right a = cardAt a ((m : ℤ) - 1) := by rfl

theorem sideCard_injective (m : ℕ) (s : GridSide) : Function.Injective (sideCard m s) := by
  intro t₁ t₂ h
  cases s <;> simpa [sideCard] using h

/-! ### Configurations, multiplicities, private squares, and irredundant covers -/

/-- A configuration is a nonempty subset `U ⊆ 𝒞_m`. -/
def IsConfiguration (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : Prop :=
  U ⊆ allCards m ∧ U.Nonempty

theorem isConfiguration_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    IsConfiguration m U ↔ U ⊆ allCards m ∧ U.Nonempty := by rfl

@[simp]
theorem isConfiguration_iff {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} :
    IsConfiguration m U ↔ U ⊆ allCards m ∧ U.Nonempty := by rfl

/-- Covering multiplicity `μ(x) = |{C ∈ U : x ∈ C}|` of a square `x` in `U`. -/
def coverMult (U : Finset (Finset (ℤ × ℤ))) (x : ℤ × ℤ) : ℕ :=
  (U.filter fun C ↦ x ∈ C).card

theorem coverMult_def (U : Finset (Finset (ℤ × ℤ))) (x : ℤ × ℤ) :
    coverMult U x = (U.filter fun C ↦ x ∈ C).card := by rfl

@[simp]
theorem coverMult_empty (x : ℤ × ℤ) : coverMult ∅ x = 0 := by rfl

theorem coverMult_pos_iff {U : Finset (Finset (ℤ × ℤ))} {x : ℤ × ℤ} :
    1 ≤ coverMult U x ↔ ∃ C ∈ U, x ∈ C := by
  rw [coverMult, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, filter_eq_empty_iff]
  push Not
  rfl

theorem coverMult_eq_one_iff {U : Finset (Finset (ℤ × ℤ))} {x : ℤ × ℤ} :
    coverMult U x = 1 ↔ ∃! C, C ∈ U ∧ x ∈ C := by
  rw [coverMult, card_eq_one]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_, fun D hD ↦ ?_⟩
    · have : C ∈ U.filter (fun D ↦ x ∈ D) := hC ▸ mem_singleton_self C
      simpa using this
    · have : D ∈ ({C} : Finset (Finset (ℤ × ℤ))) := hC ▸ mem_filter.mpr hD
      exact mem_singleton.mp this
  · rintro ⟨C, hC, huniq⟩
    refine ⟨C, ext fun D ↦ ?_⟩
    simp only [mem_filter, mem_singleton]
    exact ⟨fun hD ↦ huniq D hD, fun hDC ↦ hDC ▸ hC⟩

theorem two_le_coverMult_of_mem_of_ne {U : Finset (Finset (ℤ × ℤ))} {C₁ C₂ : Finset (ℤ × ℤ)}
    {x : ℤ × ℤ} (hC₁ : C₁ ∈ U) (hC₂ : C₂ ∈ U) (hne : C₁ ≠ C₂) (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) :
    2 ≤ coverMult U x := by
  rw [coverMult]
  exact one_lt_card_iff.mpr ⟨C₁, C₂, mem_filter.mpr ⟨hC₁, hx₁⟩, mem_filter.mpr ⟨hC₂, hx₂⟩, hne⟩

/-- A square `x` is private for a selected card `C ∈ U` if `x ∈ C` and `μ(x) = 1`. -/
def IsPrivateSquare (U : Finset (Finset (ℤ × ℤ))) (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : Prop :=
  C ∈ U ∧ x ∈ C ∧ coverMult U x = 1

theorem isPrivateSquare_def (U : Finset (Finset (ℤ × ℤ))) (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    IsPrivateSquare U C x ↔ C ∈ U ∧ x ∈ C ∧ coverMult U x = 1 := by rfl

@[simp]
theorem isPrivateSquare_iff {U : Finset (Finset (ℤ × ℤ))} {C : Finset (ℤ × ℤ)} {x : ℤ × ℤ} :
    IsPrivateSquare U C x ↔ C ∈ U ∧ x ∈ C ∧ coverMult U x = 1 := by rfl

theorem isPrivateSquare_iff_unique {U : Finset (Finset (ℤ × ℤ))} {C : Finset (ℤ × ℤ)}
    {x : ℤ × ℤ} :
    IsPrivateSquare U C x ↔ C ∈ U ∧ x ∈ C ∧ ∀ D ∈ U, x ∈ D → D = C := by
  rw [isPrivateSquare_iff]
  constructor
  · rintro ⟨hCU, hxC, h1⟩
    rcases coverMult_eq_one_iff.mp h1 with ⟨C₀, _, huniq⟩
    refine ⟨hCU, hxC, fun D hDU hxD ↦ ?_⟩
    exact (huniq D ⟨hDU, hxD⟩).trans (huniq C ⟨hCU, hxC⟩).symm
  · rintro ⟨hCU, hxC, huniq⟩
    refine ⟨hCU, hxC, coverMult_eq_one_iff.mpr ⟨C, ⟨hCU, hxC⟩, fun D ⟨hDU, hxD⟩ ↦ huniq D hDU hxD⟩⟩

/-- A configuration `U` is an irredundant cover of `G_m` if `μ(x) ≥ 1` for every `x ∈ G_m` and
every selected card `C ∈ U` contains at least one private square. -/
def IsIrredundantCover (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : Prop :=
  IsConfiguration m U ∧
    (∀ x ∈ grid m, 1 ≤ coverMult U x) ∧
    (∀ C ∈ U, ∃ x, IsPrivateSquare U C x)

theorem isIrredundantCover_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    IsIrredundantCover m U ↔
      IsConfiguration m U ∧
        (∀ x ∈ grid m, 1 ≤ coverMult U x) ∧
        (∀ C ∈ U, ∃ x, IsPrivateSquare U C x) := by
  rfl

theorem IsIrredundantCover.subset_allCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : U ⊆ allCards m :=
  hU.1.1

theorem IsIrredundantCover.nonempty {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : U.Nonempty :=
  hU.1.2

theorem IsIrredundantCover.one_le_coverMult {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {x : ℤ × ℤ} (hx : x ∈ grid m) : 1 ≤ coverMult U x :=
  hU.2.1 x hx

theorem IsIrredundantCover.exists_privateSquare {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {C : Finset (ℤ × ℤ)} (hC : C ∈ U) :
    ∃ x, IsPrivateSquare U C x :=
  hU.2.2 C hC

instance instDecidablePredIsIrredundantCover (m : ℕ) : DecidablePred (IsIrredundantCover m) := by
  intro U
  have heq : IsIrredundantCover m U ↔
      (U ⊆ allCards m ∧ U.Nonempty) ∧
        (∀ x ∈ grid m, 1 ≤ coverMult U x) ∧
        (∀ C ∈ U, ∃ x ∈ C, coverMult U x = 1) := by
    rw [isIrredundantCover_def, isConfiguration_def]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun C hCU ↦ ?_
    constructor
    · rintro ⟨x, hx⟩
      rw [isPrivateSquare_iff] at hx
      exact ⟨x, hx.2.1, hx.2.2⟩
    · rintro ⟨x, hxC, h1⟩
      exact ⟨x, isPrivateSquare_iff.mpr ⟨hCU, hxC, h1⟩⟩
  exact decidable_of_iff' _ heq

/-- The finite family of all irredundant covers of `G_m`. -/
def irredundantCovers (m : ℕ) : Finset (Finset (Finset (ℤ × ℤ))) :=
  (allCards m).powerset.filter (IsIrredundantCover m)

theorem irredundantCovers_def (m : ℕ) :
    irredundantCovers m = (allCards m).powerset.filter (IsIrredundantCover m) := by rfl

@[simp]
theorem mem_irredundantCovers {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} :
    U ∈ irredundantCovers m ↔ IsIrredundantCover m U := by
  simp only [irredundantCovers, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset_allCards, h⟩⟩

/-- The maximum cardinality `F(m)` of an irredundant cover of `G_m`. -/
def maxIrredundantCard (m : ℕ) : ℕ :=
  (irredundantCovers m).sup Finset.card

theorem maxIrredundantCard_def (m : ℕ) :
    maxIrredundantCard m = (irredundantCovers m).sup Finset.card := by rfl

theorem card_le_maxIrredundantCard {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : U.card ≤ maxIrredundantCard m :=
  le_sup (f := Finset.card) (mem_irredundantCovers.mpr hU)

theorem maxIrredundantCard_le_of_forall {m k : ℕ}
    (h : ∀ U, IsIrredundantCover m U → U.card ≤ k) :
    maxIrredundantCard m ≤ k := by
  rw [maxIrredundantCard]
  exact Finset.sup_le fun U hU ↦ h U (mem_irredundantCovers.mp hU)

theorem exists_irredundantCover_card_eq_maxIrredundantCard {m : ℕ}
    (hne : (irredundantCovers m).Nonempty) :
    ∃ U, IsIrredundantCover m U ∧ U.card = maxIrredundantCard m := by
  obtain ⟨U, hU, hmax⟩ := exists_mem_eq_sup (irredundantCovers m) hne Finset.card
  exact ⟨U, mem_irredundantCovers.mp hU, hmax.symm⟩

theorem maxIrredundantCard_le_card_allCards (m : ℕ) :
    maxIrredundantCard m ≤ (allCards m).card :=
  maxIrredundantCard_le_of_forall fun _ hU ↦ card_le_card hU.subset_allCards

theorem maxIrredundantCard_le_sq (m : ℕ) : maxIrredundantCard m ≤ m ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine maxIrredundantCard_le_of_forall fun U hU ↦ ?_
    rcases hU.nonempty with ⟨C, hC⟩
    have := hU.subset_allCards hC
    simp [allCards] at this
  · refine (maxIrredundantCard_le_card_allCards m).trans ?_
    rw [card_allCards hm]
    exact Nat.pow_le_pow_left (Nat.sub_le m 1) 2

/-! ### Multiplicity classes, surplus, defect, and `3 × 3` footprints -/

/-- The multiplicity class `S_j = {x ∈ G_m : μ(x) = j}`. -/
def multClass (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) : Finset (ℤ × ℤ) :=
  (grid m).filter fun x ↦ coverMult U x = j

theorem multClass_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) :
    multClass m U j = (grid m).filter fun x ↦ coverMult U x = j := by rfl

@[simp]
theorem mem_multClass {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} {j : ℕ} {x : ℤ × ℤ} :
    x ∈ multClass m U j ↔ x ∈ grid m ∧ coverMult U x = j := by
  simp [multClass]

/-- The multiplicity count `s_j = |S_j|`. -/
def multCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) : ℕ :=
  (multClass m U j).card

theorem multCount_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) :
    multCount m U j = (multClass m U j).card := by rfl

/-- Count `s_{j,b} = |S_j ∩ ∂G_m|` of boundary squares of multiplicity `j`. -/
def boundaryMultCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) : ℕ :=
  (multClass m U j ∩ boundaryGrid m).card

theorem boundaryMultCount_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) :
    boundaryMultCount m U j = (multClass m U j ∩ boundaryGrid m).card := by rfl

/-- Count `s_{j,int} = |S_j ∩ I_m|` of interior squares of multiplicity `j`. -/
def interiorMultCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) : ℕ :=
  (multClass m U j ∩ interiorGrid m).card

theorem interiorMultCount_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (j : ℕ) :
    interiorMultCount m U j = (multClass m U j ∩ interiorGrid m).card := by rfl

/-- The private-square surplus `p_U = s_1 - |U| : ℤ`. -/
def privateSurplus (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : ℤ :=
  (multCount m U 1 : ℤ) - (U.card : ℤ)

theorem privateSurplus_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    privateSurplus m U = (multCount m U 1 : ℤ) - (U.card : ℤ) := by rfl

/-- The interior private-square surplus `E = s_{1,int} - N_{int} : ℤ`. -/
def interiorSurplus (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : ℤ :=
  (interiorMultCount m U 1 : ℤ) - (interiorCardCount m U : ℤ)

theorem interiorSurplus_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    interiorSurplus m U = (interiorMultCount m U 1 : ℤ) - (interiorCardCount m U : ℤ) := by rfl

/-- The defect `D_U = p_U - (s_3 + 2 s_4) : ℤ` of a cover `U`. -/
def coverDefect (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) : ℤ :=
  privateSurplus m U - ((multCount m U 3 : ℤ) + 2 * (multCount m U 4 : ℤ))

theorem coverDefect_def (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    coverDefect m U =
      privateSurplus m U - ((multCount m U 3 : ℤ) + 2 * (multCount m U 4 : ℤ)) := by
  rfl

/-- The `3 × 3` footprint `Φ(x) = {i - 1, i, i + 1} × {j - 1, j, j + 1}` around `x = (i, j)`. -/
def footprint (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Icc (x.1 - 1) (x.1 + 1) ×ˢ Icc (x.2 - 1) (x.2 + 1)

theorem footprint_def (x : ℤ × ℤ) :
    footprint x = Icc (x.1 - 1) (x.1 + 1) ×ˢ Icc (x.2 - 1) (x.2 + 1) := by rfl

@[simp]
theorem mem_footprint {x y : ℤ × ℤ} :
    y ∈ footprint x ↔ (x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 1) ∧ (x.2 - 1 ≤ y.2 ∧ y.2 ≤ x.2 + 1) := by
  simp [footprint]

@[simp]
theorem card_footprint (x : ℤ × ℤ) : (footprint x).card = 9 := by
  rw [footprint, card_product, Int.card_Icc, Int.card_Icc]
  have hx₁ : (x.1 + 1 + 1 - (x.1 - 1)).toNat = 3 := by omega
  have hx₂ : (x.2 + 1 + 1 - (x.2 - 1)).toNat = 3 := by omega
  rw [hx₁, hx₂]

/-- The four corner squares of the `3 × 3` footprint `Φ(x)`. -/
def footprintCorners (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(x.1 - 1, x.2 - 1), (x.1 - 1, x.2 + 1), (x.1 + 1, x.2 - 1), (x.1 + 1, x.2 + 1)}

theorem footprintCorners_def (x : ℤ × ℤ) :
    footprintCorners x =
      {(x.1 - 1, x.2 - 1), (x.1 - 1, x.2 + 1), (x.1 + 1, x.2 - 1), (x.1 + 1, x.2 + 1)} := by
  rfl

@[simp]
theorem mem_footprintCorners {x y : ℤ × ℤ} :
    y ∈ footprintCorners x ↔
      y = (x.1 - 1, x.2 - 1) ∨ y = (x.1 - 1, x.2 + 1) ∨
        y = (x.1 + 1, x.2 - 1) ∨ y = (x.1 + 1, x.2 + 1) := by
  simp [footprintCorners]

end Papers.arxiv_2609_10063
