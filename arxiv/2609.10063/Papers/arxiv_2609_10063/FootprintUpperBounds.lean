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

public import Papers.arxiv_2609_10063.DefectBoundary
public import Papers.arxiv_2609_10063.LowerBounds
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `S_4`-Footprint Coupling, General Upper Bounds, and Main Asymptotics

This module formalizes the `S_4`-footprint geometry, packing and coupled upper bounds, main
asymptotic results, and finite benchmark specializations of Aksel Eruysal and S. Kaan Gürbüzer,
*"Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards"*
(`arXiv:2609.10063v2`), under standard Lean axioms.

## Main declarations

- `S_4`-footprint isolation and disjointness: `surroundingCards`,
  `exists_corner_mem_of_cardAt_inter_footprint`, `exists_corner_mem_of_mem_multClass_four`,
  `mem_of_mem_irredundantCover_of_inter_footprint`, `disjoint_footprint_of_mem_multClass_four`.
- `S_4`-packing and intermediate upper bound: `ceil_sub_two_div_three_eq_floor`,
  `multCount_four_le_ceil_sq`, `six_mul_card_le_packing_bound`,
  `maxIrredundantCard_le_packing_bound`, `maxIrredundantCard_le_fourteen_div_twentySeven`.
- Coupled interior `S_2` forcing and uniform upper bound: `footprintEdgeMids`,
  `two_mul_multCount_four_le_interiorMultCount_two`, `six_mul_card_le_uniform_bound`,
  `maxIrredundantCard_le_uniform_bound`, `maxIrredundantCard_le_half_sq_sub_two_ninths`.
- Combined linear deficit, asymptotic density, and finite benchmarks:
  `linear_deficit_bounds`, `linear_deficit_isTheta`, `tendsto_maxIrredundantCard_div_sq`,
  `card_le_39_of_ten_coupling_bound`, `maxIrredundantCard_two`, `maxIrredundantCard_three`,
  `card_protectedStaircaseCover_eight`, `four_four_mem_multClass_four_parityCover_five`.

## Source correspondence

- `arXiv:2609.10063v2`, Section 2 (lines 288–310) and Section 3.2 (lines 635–833):
  Lemma 3.7 `\label{lem:external-footprint-card}`, Lemma 3.8 `\label{lem:s4-isolation}`,
  Corollary 3.9 `\label{cor:s4-footprints-disjoint}`, Lemma 3.10, and Theorem 3.11.
- `arXiv:2609.10063v2`, Section 3.3 (lines 836–975): Lemma 3.12 and Theorem 3.13.
- `arXiv:2609.10063v2`, Abstract (lines 51–60), Section 1 (lines 196–207), and Section 4
  (lines 1141–1153, 1210–1260): combined linear deficit inequalities, `Θ(m)` order, asymptotic
  density `1 / 2`, `m = 8` protected period-four card counts, and `m = 10` coupling criterion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-! ### Surrounding cards of an `S_4`-square and external footprint intersections -/

/-- The four `2 × 2` cards containing `x = (i, j)`, with upper-left corners `(i - 1, j - 1)`,
`(i - 1, j)`, `(i, j - 1)`, and `(i, j)`. -/
def surroundingCards (x : ℤ × ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {cardAt (x.1 - 1) (x.2 - 1), cardAt (x.1 - 1) x.2, cardAt x.1 (x.2 - 1), cardAt x.1 x.2}

/-- Definitional equation for `surroundingCards`. -/
theorem surroundingCards_def (x : ℤ × ℤ) :
    surroundingCards x =
      {cardAt (x.1 - 1) (x.2 - 1), cardAt (x.1 - 1) x.2,
        cardAt x.1 (x.2 - 1), cardAt x.1 x.2} := by rfl

/-- Membership characterization for `surroundingCards`. -/
@[simp] theorem mem_surroundingCards {x : ℤ × ℤ} {C : Finset (ℤ × ℤ)} :
    C ∈ surroundingCards x ↔
      C = cardAt (x.1 - 1) (x.2 - 1) ∨ C = cardAt (x.1 - 1) x.2 ∨
        C = cardAt x.1 (x.2 - 1) ∨ C = cardAt x.1 x.2 := by
  simp [surroundingCards]

/-- A `2 × 2` card `cardAt a b` belongs to `surroundingCards x` if and only if
`x ∈ cardAt a b`. -/
theorem cardAt_mem_surroundingCards_iff {x : ℤ × ℤ} {a b : ℤ} :
    cardAt a b ∈ surroundingCards x ↔ x ∈ cardAt a b := by
  simp only [mem_surroundingCards, cardAt_eq_cardAt_iff, mem_cardAt]; omega

/-- Every square `x` has exactly four surrounding `2 × 2` cards. -/
@[simp] theorem card_surroundingCards (x : ℤ × ℤ) : (surroundingCards x).card = 4 := by
  rw [surroundingCards_def, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_singleton] <;>
    · simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]; omega

/-- Every corner of `Φ(x)` belongs to `Φ(x)`. -/
theorem footprintCorners_subset_footprint (x : ℤ × ℤ) :
    footprintCorners x ⊆ footprint x := fun _ hy ↦ by
  rw [mem_footprintCorners] at hy; rw [mem_footprint]
  rcases hy with rfl | rfl | rfl | rfl <;> omega

/-- For any interior square `x ∈ I_m`, its `3 × 3` footprint `Φ(x)` lies inside `G_m`. -/
theorem footprint_subset_grid_of_mem_interiorGrid {m : ℕ} {x : ℤ × ℤ}
    (hx : x ∈ interiorGrid m) : footprint x ⊆ grid m := fun _ hy ↦ by
  rw [mem_interiorGrid_iff_Icc] at hx; rw [mem_footprint] at hy; rw [mem_grid]; omega

/-- For any `x ∈ S_4` in a card family `U ⊆ 𝒞_m`, the selected cards of `U` containing `x` are
precisely the four cards in `surroundingCards x`. -/
theorem filter_mem_eq_surroundingCards_of_mem_multClass_four {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hU : U ⊆ allCards m) {x : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) :
    U.filter (fun C ↦ x ∈ C) = surroundingCards x := by
  refine eq_of_subset_of_card_le (fun C hC ↦ ?_) ?_
  · rw [mem_filter] at hC
    rcases mem_allCards.mp (hU hC.1) with ⟨a, b, _, _, rfl⟩
    exact cardAt_mem_surroundingCards_iff.mpr hC.2
  · rw [card_surroundingCards, ← coverMult_def, (mem_multClass.mp hx).2]

/-- All four surrounding cards of a square `x ∈ S_4` belong to `U` whenever `U ⊆ 𝒞_m`. -/
theorem surroundingCards_subset_of_mem_multClass_four {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hU : U ⊆ allCards m) {x : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) : surroundingCards x ⊆ U := by
  rw [← filter_mem_eq_surroundingCards_of_mem_multClass_four hU hx]
  exact filter_subset _ _

/-- If a `2 × 2` card `C_{a,b}` meets the `3 × 3` footprint `Φ(x)` without containing `x`, then
it covers at least one of the four corner squares of `Φ(x)`. -/
theorem exists_corner_mem_of_cardAt_inter_footprint {x : ℤ × ℤ} {a b : ℤ}
    (hinter : (cardAt a b ∩ footprint x).Nonempty) (hxnot : x ∉ cardAt a b) :
    (cardAt a b ∩ footprintCorners x).Nonempty := by
  rcases hinter with ⟨y, hy⟩
  rw [mem_inter, mem_cardAt, mem_footprint] at hy
  rw [mem_cardAt] at hxnot
  have hext : a = x.1 - 2 ∨ a = x.1 + 1 ∨ b = x.2 - 2 ∨ b = x.2 + 1 := by omega
  have hmk (z : ℤ × ℤ) (hza : z ∈ cardAt a b) (hzc : z ∈ footprintCorners x) :
      (cardAt a b ∩ footprintCorners x).Nonempty :=
    ⟨z, mem_inter.mpr ⟨hza, hzc⟩⟩
  rcases hext with ha | ha | hb | hb
  · rcases (show b ≤ x.2 - 1 ∨ x.2 ≤ b by omega) with hb | hb
    · exact hmk (x.1 - 1, x.2 - 1) (by rw [mem_cardAt]; omega) (by simp)
    · exact hmk (x.1 - 1, x.2 + 1) (by rw [mem_cardAt]; omega) (by simp)
  · rcases (show b ≤ x.2 - 1 ∨ x.2 ≤ b by omega) with hb | hb
    · exact hmk (x.1 + 1, x.2 - 1) (by rw [mem_cardAt]; omega) (by simp)
    · exact hmk (x.1 + 1, x.2 + 1) (by rw [mem_cardAt]; omega) (by simp)
  · rcases (show a ≤ x.1 - 1 ∨ x.1 ≤ a by omega) with ha | ha
    · exact hmk (x.1 - 1, x.2 - 1) (by rw [mem_cardAt]; omega) (by simp)
    · exact hmk (x.1 + 1, x.2 - 1) (by rw [mem_cardAt]; omega) (by simp)
  · rcases (show a ≤ x.1 - 1 ∨ x.1 ≤ a by omega) with ha | ha
    · exact hmk (x.1 - 1, x.2 + 1) (by rw [mem_cardAt]; omega) (by simp)
    · exact hmk (x.1 + 1, x.2 + 1) (by rw [mem_cardAt]; omega) (by simp)

private theorem privateSquare_ne_coords_of_surroundingCards_subset {x w : ℤ × ℤ}
    {C : Finset (ℤ × ℤ)} {U : Finset (Finset (ℤ × ℤ))} (hsub : surroundingCards x ⊆ U)
    (hCsurr : C ∈ surroundingCards x) (hw : IsPrivateSquare U C w) :
    w.1 ≠ x.1 ∧ w.2 ≠ x.2 := by
  have hwC : w ∈ C := (isPrivateSquare_iff.mp hw).2.1
  have hwf : w ∈ footprint x := by
    rcases mem_surroundingCards.mp hCsurr with rfl | rfl | rfl | rfl <;>
      (rw [mem_cardAt] at hwC; rw [mem_footprint]; omega)
  rw [mem_footprint] at hwf
  rw [isPrivateSquare_iff_unique] at hw
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · let b₀ : ℤ := if w.2 = x.2 - 1 then x.2 - 1 else x.2
    have hA : cardAt (x.1 - 1) b₀ ∈ U := hsub (by simp [b₀]; omega)
    have hB : cardAt x.1 b₀ ∈ U := hsub (by simp [b₀]; omega)
    have hwA : w ∈ cardAt (x.1 - 1) b₀ := by rw [mem_cardAt]; dsimp only [b₀]; split_ifs <;> omega
    have hwB : w ∈ cardAt x.1 b₀ := by rw [mem_cardAt]; dsimp only [b₀]; split_ifs <;> omega
    have heq := cardAt_eq_cardAt_iff.mp ((hw.2.2 _ hA hwA).trans (hw.2.2 _ hB hwB).symm)
    omega
  · let a₀ : ℤ := if w.1 = x.1 - 1 then x.1 - 1 else x.1
    have hA : cardAt a₀ (x.2 - 1) ∈ U := hsub (by simp [a₀]; omega)
    have hB : cardAt a₀ x.2 ∈ U := hsub (by simp [a₀]; omega)
    have hwA : w ∈ cardAt a₀ (x.2 - 1) := by rw [mem_cardAt]; dsimp only [a₀]; split_ifs <;> omega
    have hwB : w ∈ cardAt a₀ x.2 := by rw [mem_cardAt]; dsimp only [a₀]; split_ifs <;> omega
    have heq := cardAt_eq_cardAt_iff.mp ((hw.2.2 _ hA hwA).trans (hw.2.2 _ hB hwB).symm)
    omega

private theorem exists_surroundingCard_of_mem_footprintCorners {x z : ℤ × ℤ}
    (hz : z ∈ footprintCorners x) :
    ∃ C ∈ surroundingCards x, x ∈ C ∧ z ∈ C ∧
      ∀ U : Finset (Finset (ℤ × ℤ)), surroundingCards x ⊆ U →
        ∀ w, IsPrivateSquare U C w → w = z := by
  have hpriv (a b : ℤ) (hCsurr : cardAt a b ∈ surroundingCards x)
      (U : Finset (Finset (ℤ × ℤ))) (hsub : surroundingCards x ⊆ U) (w : ℤ × ℤ)
      (hw : IsPrivateSquare U (cardAt a b) w) :
      (w.1 = a ∨ w.1 = a + 1) ∧ (w.2 = b ∨ w.2 = b + 1) ∧ (w.1 ≠ x.1 ∧ w.2 ≠ x.2) :=
    ⟨(mem_cardAt.mp (isPrivateSquare_iff.mp hw).2.1).1,
      (mem_cardAt.mp (isPrivateSquare_iff.mp hw).2.1).2,
      privateSquare_ne_coords_of_surroundingCards_subset hsub hCsurr hw⟩
  rcases mem_footprintCorners.mp hz with rfl | rfl | rfl | rfl
  · refine ⟨cardAt (x.1 - 1) (x.2 - 1), by simp, by rw [mem_cardAt]; omega,
      by rw [mem_cardAt]; omega, fun U hsub w hw ↦ ?_⟩
    have := hpriv (x.1 - 1) (x.2 - 1) (by simp) U hsub w hw; exact Prod.ext (by omega) (by omega)
  · refine ⟨cardAt (x.1 - 1) x.2, by simp, by rw [mem_cardAt]; omega,
      by rw [mem_cardAt]; omega, fun U hsub w hw ↦ ?_⟩
    have := hpriv (x.1 - 1) x.2 (by simp) U hsub w hw; exact Prod.ext (by omega) (by omega)
  · refine ⟨cardAt x.1 (x.2 - 1), by simp, by rw [mem_cardAt]; omega,
      by rw [mem_cardAt]; omega, fun U hsub w hw ↦ ?_⟩
    have := hpriv x.1 (x.2 - 1) (by simp) U hsub w hw; exact Prod.ext (by omega) (by omega)
  · refine ⟨cardAt x.1 x.2, by simp, by rw [mem_cardAt]; omega,
      by rw [mem_cardAt]; omega, fun U hsub w hw ↦ ?_⟩
    have := hpriv x.1 x.2 (by simp) U hsub w hw; exact Prod.ext (by omega) (by omega)

/-- For `x ∈ S_4` in `U ⊆ 𝒞_m`, any external `2 × 2` card `C_{a,b}` meeting `Φ(x)` covers a
grid corner of `Φ(x)` shared with a distinct selected card of `U` containing `x`. -/
theorem exists_corner_mem_of_mem_multClass_four {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) {x : ℤ × ℤ} (hx : x ∈ multClass m U 4) {a b : ℤ}
    (hinter : (cardAt a b ∩ footprint x).Nonempty) (hxnot : x ∉ cardAt a b) :
    ∃ z ∈ cardAt a b ∩ footprintCorners x,
      z ∈ grid m ∧ ∃ C ∈ U, x ∈ C ∧ z ∈ C ∧ C ≠ cardAt a b := by
  obtain ⟨z, hz⟩ := exists_corner_mem_of_cardAt_inter_footprint hinter hxnot
  have hzc : z ∈ footprintCorners x := (mem_inter.mp hz).2
  have hsub := surroundingCards_subset_of_mem_multClass_four hU hx
  have hxi := multClass_four_subset_interiorGrid hU hx
  have hzg : z ∈ grid m :=
    footprint_subset_grid_of_mem_interiorGrid hxi (footprintCorners_subset_footprint x hzc)
  obtain ⟨C, hCsurr, hxC, hzC, _⟩ := exists_surroundingCard_of_mem_footprintCorners hzc
  refine ⟨z, hz, hzg, C, hsub hCsurr, hxC, hzC, fun hEq ↦ hxnot (hEq ▸ hxC)⟩

/-! ### Isolation and pairwise disjointness of `S_4`-footprints -/

/-- Isolation of an `S_4`-footprint: in an irredundant cover `U` of `G_m`, every selected card
`Q ∈ U` that meets `Φ(x)` for `x ∈ S_4` must contain `x` (so no other selected card meets
`Φ(x)`). -/
theorem mem_of_mem_irredundantCover_of_inter_footprint {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hU : IsIrredundantCover m U) {x : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ U)
    (hinter : (Q ∩ footprint x).Nonempty) : x ∈ Q := by
  by_contra hxnot
  rcases mem_allCards.mp (hU.subset_allCards hQ) with ⟨a, b, _, _, rfl⟩
  obtain ⟨z, hz⟩ := exists_corner_mem_of_cardAt_inter_footprint hinter hxnot
  rw [mem_inter] at hz
  have hsub := surroundingCards_subset_of_mem_multClass_four hU.subset_allCards hx
  obtain ⟨C, hCsurr, hxC, _, honly⟩ := exists_surroundingCard_of_mem_footprintCorners hz.2
  obtain ⟨w, hw⟩ := hU.exists_privateSquare (hsub hCsurr)
  have hwz := honly U hsub w hw
  subst hwz
  rw [isPrivateSquare_iff_unique] at hw
  have heq := hw.2.2 (cardAt a b) hQ hz.1
  exact hxnot (heq ▸ hxC)

/-- Distinct fourfold-covered squares in an irredundant cover have disjoint `3 × 3` footprints. -/
theorem disjoint_footprint_of_mem_multClass_four {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {x y : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) (hy : y ∈ multClass m U 4) (hne : x ≠ y) :
    Disjoint (footprint x) (footprint y) := by
  rw [disjoint_left]
  intro w hwx hwy
  rw [mem_footprint] at hwx hwy
  have hsuby := surroundingCards_subset_of_mem_multClass_four hU.subset_allCards hy
  by_cases hnear :
      (x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 1) ∧ (x.2 - 1 ≤ y.2 ∧ y.2 ≤ x.2 + 1)
  · let a : ℤ := if x.1 ≤ y.1 then y.1 else y.1 - 1
    let b : ℤ := if x.2 ≤ y.2 then y.2 else y.2 - 1
    have hQy : cardAt a b ∈ surroundingCards y := by
      rw [cardAt_mem_surroundingCards_iff, mem_cardAt]
      dsimp only [a, b]
      split_ifs <;> omega
    have hinter : (cardAt a b ∩ footprint x).Nonempty := by
      refine ⟨y, mem_inter.mpr ⟨?_, mem_footprint.mpr hnear⟩⟩
      exact cardAt_mem_surroundingCards_iff.mp hQy
    have hxQ := mem_of_mem_irredundantCover_of_inter_footprint hU hx (hsuby hQy) hinter
    rw [mem_cardAt] at hxQ
    dsimp only [a, b] at hxQ
    have hxy₁ : x.1 = y.1 := by split_ifs at hxQ <;> omega
    have hxy₂ : x.2 = y.2 := by split_ifs at hxQ <;> omega
    exact hne (Prod.ext hxy₁ hxy₂)
  · let a : ℤ := if x.1 < y.1 then y.1 - 1 else y.1
    let b : ℤ := if x.2 < y.2 then y.2 - 1 else y.2
    have hQy : cardAt a b ∈ surroundingCards y := by
      rw [cardAt_mem_surroundingCards_iff, mem_cardAt]
      dsimp only [a, b]
      split_ifs <;> omega
    let u : ℤ := if y.1 = x.1 - 2 then a + 1 else a
    let v : ℤ := if y.2 = x.2 - 2 then b + 1 else b
    have hinter : (cardAt a b ∩ footprint x).Nonempty := by
      refine ⟨(u, v), mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [mem_cardAt]
        dsimp only [u, v]
        split_ifs <;> omega
      · rw [mem_footprint]
        dsimp only [u, v, a, b]
        split_ifs <;> omega
    have hxQ := mem_of_mem_irredundantCover_of_inter_footprint hU hx (hsuby hQy) hinter
    rw [mem_cardAt] at hxQ
    dsimp only [a, b] at hxQ
    split_ifs at hxQ <;> omega

/-! ### Packing bound for `S_4`-squares and intermediate upper bound -/

/-- Exact rational floor equality `⌊m / 3⌋ = (m / 3 : ℕ)` for natural numbers. -/
theorem floor_div_three_eq (m : ℕ) :
    Int.floor ((m : ℚ) / 3) = ((m / 3 : ℕ) : ℤ) := by
  have h : ((m : ℚ) / 3) = ((m : ℕ) : ℚ) / (3 : ℕ) := by norm_num
  rw [h, Rat.floor_natCast_div_natCast]
  omega

/-- For every natural number `m`, `⌈(m - 2) / 3⌉ = ⌊m / 3⌋`. -/
theorem ceil_sub_two_div_three_eq_floor (m : ℕ) :
    Int.ceil (((m : ℚ) - 2) / 3) = Int.floor ((m : ℚ) / 3) := by
  have h₁ : (((m : ℚ) - 2) / 3) = (((m : ℤ) - 2 : ℤ) : ℚ) / (3 : ℕ) := by
    push_cast; ring
  rw [h₁, Rat.ceil_intCast_div_natCast, floor_div_three_eq]
  omega

/-- Packing bound `s_4 ≤ ⌈(m - 2) / 3⌉^2` on the number of fourfold-covered squares in any
irredundant cover of `G_m`. -/
theorem multCount_four_le_ceil_sq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) :
    (multCount m U 4 : ℤ) ≤ (Int.ceil (((m : ℚ) - 2) / 3)) ^ 2 := by
  rw [ceil_sub_two_div_three_eq_floor, floor_div_three_eq]
  let box : ℤ × ℤ → ℤ × ℤ := fun x ↦ ((x.1 - 2) / 3, (x.2 - 2) / 3)
  let boxes : Finset (ℤ × ℤ) :=
    Ico (0 : ℤ) ((m / 3 : ℕ) : ℤ) ×ˢ Ico (0 : ℤ) ((m / 3 : ℕ) : ℤ)
  have hmaps : (multClass m U 4).image box ⊆ boxes := by
    intro p hp
    rcases mem_image.mp hp with ⟨x, hx, rfl⟩
    have hxi :=
      mem_interiorGrid_iff_Icc.mp (multClass_four_subset_interiorGrid hU.subset_allCards hx)
    simp only [boxes, box, mem_product, mem_Ico]
    omega
  have hinj : Set.InjOn box (multClass m U 4 : Set (ℤ × ℤ)) := by
    intro x hx y hy hbox
    rw [mem_coe] at hx hy
    by_contra hne
    have hxi :=
      mem_interiorGrid_iff_Icc.mp (multClass_four_subset_interiorGrid hU.subset_allCards hx)
    have hyi :=
      mem_interiorGrid_iff_Icc.mp (multClass_four_subset_interiorGrid hU.subset_allCards hy)
    simp only [box, Prod.mk.injEq] at hbox
    have hdisj := disjoint_footprint_of_mem_multClass_four hU hx hy hne
    let w : ℤ × ℤ := (max (x.1 - 1) (y.1 - 1), max (x.2 - 1) (y.2 - 1))
    have hwx : w ∈ footprint x := by rw [mem_footprint]; dsimp only [w]; omega
    have hwy : w ∈ footprint y := by rw [mem_footprint]; dsimp only [w]; omega
    exact disjoint_left.mp hdisj hwx hwy
  have hcard : multCount m U 4 ≤ (m / 3) ^ 2 := by
    rw [multCount_def, ← card_image_of_injOn hinj]
    refine (card_le_card hmaps).trans ?_
    simp only [boxes, card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, sq]
    exact le_rfl
  exact_mod_cast hcard

/-- Boundary-cancellation packing inequality
`6 |U| ≤ 3 m^2 - 12 m + 16 ⌊2 m / 3⌋ + ⌈(m - 2) / 3⌉^2` for every irredundant cover `U` of `G_m`
with `m ≥ 3`. -/
theorem six_mul_card_le_packing_bound {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    6 * (U.card : ℤ) ≤
      3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 16 * Int.floor ((2 * (m : ℚ)) / 3) +
        (Int.ceil (((m : ℚ) - 2) / 3)) ^ 2 := by
  have hbc := six_mul_card_eq_boundary_cancellation hm hU
  have hne := nonCornerBoundaryCount_le hm hU
  have hE := interiorSurplus_nonneg hU
  have hs2 : (0 : ℤ) ≤ (interiorMultCount m U 2 : ℤ) := Nat.cast_nonneg _
  have hs4 := multCount_four_le_ceil_sq hU
  linarith

/-- Boundary-cancellation packing upper bound on `F(m)` for every `m ≥ 3`. -/
theorem maxIrredundantCard_le_packing_bound {m : ℕ} (hm : 3 ≤ m) :
    (maxIrredundantCard m : ℤ) ≤
      Int.floor
        ((3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) +
            16 * (Int.floor ((2 * (m : ℚ)) / 3) : ℚ) +
            (Int.ceil (((m : ℚ) - 2) / 3) : ℚ) ^ 2) / 6) := by
  obtain ⟨U, hU, hcard⟩ :=
    exists_irredundantCover_card_eq_maxIrredundantCard
      (irredundantCovers_nonempty (m := m) (by omega))
  rw [← hcard, Int.le_floor, Int.cast_natCast]
  have h6 : (6 * (U.card : ℤ) : ℚ) ≤
      ((3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 16 * Int.floor ((2 * (m : ℚ)) / 3) +
          (Int.ceil (((m : ℚ) - 2) / 3)) ^ 2 : ℤ) : ℚ) := by
    exact_mod_cast six_mul_card_le_packing_bound hm hU
  push_cast at h6
  linarith

/-- Explicit quadratic consequence `F(m) ≤ (14 / 27) m^2 - (2 / 9) m` of the boundary-cancellation
packing bound for every `m ≥ 3`. -/
theorem maxIrredundantCard_le_fourteen_div_twentySeven {m : ℕ} (hm : 3 ≤ m) :
    (maxIrredundantCard m : ℝ) ≤ (14 / 27 : ℝ) * (m : ℝ) ^ 2 - (2 / 9 : ℝ) * (m : ℝ) := by
  have hQ : (maxIrredundantCard m : ℚ) ≤ (14 / 27 : ℚ) * (m : ℚ) ^ 2 - (2 / 9 : ℚ) * (m : ℚ) := by
    have hleQ : (maxIrredundantCard m : ℚ) ≤
        (Int.floor
          ((3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) +
              16 * (Int.floor ((2 * (m : ℚ)) / 3) : ℚ) +
              (Int.ceil (((m : ℚ) - 2) / 3) : ℚ) ^ 2) / 6) : ℚ) := by
      exact_mod_cast maxIrredundantCard_le_packing_bound hm
    have hfl := hleQ.trans (Int.floor_le _)
    have hf1 : (Int.floor ((2 * (m : ℚ)) / 3) : ℚ) ≤ (2 * (m : ℚ)) / 3 := Int.floor_le _
    rw [ceil_sub_two_div_three_eq_floor] at hfl
    have hf2 : (Int.floor ((m : ℚ) / 3) : ℚ) ≤ (m : ℚ) / 3 := Int.floor_le _
    have hf2_nonneg : (0 : ℚ) ≤ (Int.floor ((m : ℚ) / 3) : ℚ) := by
      exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0 : ℚ) ≤ (m : ℚ) / 3)
    have hsq : (Int.floor ((m : ℚ) / 3) : ℚ) ^ 2 ≤ ((m : ℚ) / 3) ^ 2 := by nlinarith
    linarith
  have hR : ((maxIrredundantCard m : ℚ) : ℝ) ≤
      (((14 / 27 : ℚ) * (m : ℚ) ^ 2 - (2 / 9 : ℚ) * (m : ℚ)) : ℝ) := by
    exact_mod_cast hQ
  push_cast at hR
  exact hR

/-! ### Coupled interior `S_2` forcing and uniform general upper bound -/

/-- The four edge-middle squares `(i - 1, j)`, `(i + 1, j)`, `(i, j - 1)`, and `(i, j + 1)` of the
`3 × 3` footprint `Φ(x)` around `x = (i, j)`. -/
def footprintEdgeMids (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(x.1 - 1, x.2), (x.1 + 1, x.2), (x.1, x.2 - 1), (x.1, x.2 + 1)}

/-- Definitional equation for `footprintEdgeMids`. -/
theorem footprintEdgeMids_def (x : ℤ × ℤ) :
    footprintEdgeMids x =
      {(x.1 - 1, x.2), (x.1 + 1, x.2), (x.1, x.2 - 1), (x.1, x.2 + 1)} := by
  rfl

/-- Membership characterization for `footprintEdgeMids`. -/
@[simp]
theorem mem_footprintEdgeMids {x y : ℤ × ℤ} :
    y ∈ footprintEdgeMids x ↔
      y = (x.1 - 1, x.2) ∨ y = (x.1 + 1, x.2) ∨
        y = (x.1, x.2 - 1) ∨ y = (x.1, x.2 + 1) := by
  simp [footprintEdgeMids]

/-- Every edge-middle square of `Φ(x)` lies in `Φ(x)`. -/
theorem footprintEdgeMids_subset_footprint (x : ℤ × ℤ) :
    footprintEdgeMids x ⊆ footprint x := by
  intro y hy
  rw [mem_footprintEdgeMids] at hy
  rw [mem_footprint]
  rcases hy with rfl | rfl | rfl | rfl <;> omega

private theorem coverMult_eq_card_surroundingCards_filter {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hU : IsIrredundantCover m U) {x z : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) (hz : z ∈ footprint x) :
    coverMult U z = ((surroundingCards x).filter fun C ↦ z ∈ C).card := by
  rw [coverMult_def]
  congr 1
  ext Q
  simp only [mem_filter]
  constructor
  · rintro ⟨hQU, hzQ⟩
    have hxQ := mem_of_mem_irredundantCover_of_inter_footprint hU hx hQU
      ⟨z, mem_inter.mpr ⟨hzQ, hz⟩⟩
    rw [← filter_mem_eq_surroundingCards_of_mem_multClass_four hU.subset_allCards hx]
    exact ⟨mem_filter.mpr ⟨hQU, hxQ⟩, hzQ⟩
  · rintro ⟨hQsurr, hzQ⟩
    exact ⟨surroundingCards_subset_of_mem_multClass_four hU.subset_allCards hx hQsurr, hzQ⟩

/-- In an irredundant cover `U` of `G_m`, all four corner squares of `Φ(x)` around `x ∈ S_4` have
covering multiplicity `1`. -/
theorem footprintCorners_subset_multClass_one {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {x : ℤ × ℤ} (hx : x ∈ multClass m U 4) :
    footprintCorners x ⊆ multClass m U 1 := by
  intro z hz
  have hzf := footprintCorners_subset_footprint x hz
  have hxi := multClass_four_subset_interiorGrid hU.subset_allCards hx
  refine mem_multClass.mpr ⟨footprint_subset_grid_of_mem_interiorGrid hxi hzf, ?_⟩
  rw [coverMult_eq_card_surroundingCards_filter hU hx hzf]
  have hone (A : Finset (ℤ × ℤ)) (hA : A ∈ surroundingCards x) (hzA : z ∈ A)
      (honly : ∀ C ∈ surroundingCards x, z ∈ C → C = A) :
      ((surroundingCards x).filter fun C ↦ z ∈ C).card = 1 := by
    rw [show ((surroundingCards x).filter fun C ↦ z ∈ C) = {A} by
      ext C; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hC, hzC⟩ ↦ honly C hC hzC, fun hCA ↦ hCA ▸ ⟨hA, hzA⟩⟩, card_singleton]
  rcases mem_footprintCorners.mp hz with rfl | rfl | rfl | rfl
  · refine hone (cardAt (x.1 - 1) (x.2 - 1)) (by simp) (by rw [mem_cardAt]; omega)
      fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | rfl | omega
  · refine hone (cardAt (x.1 - 1) x.2) (by simp) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | rfl | omega
  · refine hone (cardAt x.1 (x.2 - 1)) (by simp) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | rfl | omega
  · refine hone (cardAt x.1 x.2) (by simp) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | rfl | omega

/-- In an irredundant cover `U` of `G_m`, all four edge-middle squares of `Φ(x)` around `x ∈ S_4`
have covering multiplicity `2`. -/
theorem footprintEdgeMids_subset_multClass_two {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hU : IsIrredundantCover m U) {x : ℤ × ℤ}
    (hx : x ∈ multClass m U 4) :
    footprintEdgeMids x ⊆ multClass m U 2 := by
  intro z hz
  have hzf := footprintEdgeMids_subset_footprint x hz
  have hxi := multClass_four_subset_interiorGrid hU.subset_allCards hx
  refine mem_multClass.mpr ⟨footprint_subset_grid_of_mem_interiorGrid hxi hzf, ?_⟩
  rw [coverMult_eq_card_surroundingCards_filter hU hx hzf]
  have hpair (A B : Finset (ℤ × ℤ)) (hAB : A ≠ B) (hA : A ∈ surroundingCards x)
      (hB : B ∈ surroundingCards x) (hzA : z ∈ A) (hzB : z ∈ B)
      (honly : ∀ C ∈ surroundingCards x, z ∈ C → C = A ∨ C = B) :
      ((surroundingCards x).filter fun C ↦ z ∈ C).card = 2 := by
    rw [show ((surroundingCards x).filter fun C ↦ z ∈ C) = {A, B} by
      ext C; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hC, hzC⟩ ↦ honly C hC hzC,
        fun h ↦ h.elim (fun hCA ↦ hCA ▸ ⟨hA, hzA⟩) (fun hCB ↦ hCB ▸ ⟨hB, hzB⟩)⟩,
      card_insert_of_notMem (by simp [hAB]), card_singleton]
  rcases mem_footprintEdgeMids.mp hz with rfl | rfl | rfl | rfl
  · refine hpair (cardAt (x.1 - 1) (x.2 - 1)) (cardAt (x.1 - 1) x.2) (by simp) (by simp) (by simp)
      (by rw [mem_cardAt]; omega) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | (simp; done) | omega
  · refine hpair (cardAt x.1 (x.2 - 1)) (cardAt x.1 x.2) (by simp) (by simp) (by simp)
      (by rw [mem_cardAt]; omega) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | (simp; done) | omega
  · refine hpair (cardAt (x.1 - 1) (x.2 - 1)) (cardAt x.1 (x.2 - 1)) (by simp) (by simp) (by simp)
      (by rw [mem_cardAt]; omega) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | (simp; done) | omega
  · refine hpair (cardAt (x.1 - 1) x.2) (cardAt x.1 x.2) (by simp) (by simp) (by simp)
      (by rw [mem_cardAt]; omega) (by rw [mem_cardAt]; omega) fun C hC hzC ↦ ?_
    rcases mem_surroundingCards.mp hC with rfl | rfl | rfl | rfl <;>
      simp only [mem_cardAt] at hzC <;> first | (simp; done) | omega

private theorem two_le_card_footprintEdgeMids_inter_interiorGrid {m : ℕ} (hm : 4 ≤ m)
    {x : ℤ × ℤ} (hx : x ∈ interiorGrid m) :
    2 ≤ (footprintEdgeMids x ∩ interiorGrid m).card := by
  rw [mem_interiorGrid_iff_Icc] at hx
  let v : ℤ × ℤ := (if 3 ≤ x.1 then x.1 - 1 else x.1 + 1, x.2)
  let h : ℤ × ℤ := (x.1, if 3 ≤ x.2 then x.2 - 1 else x.2 + 1)
  have hvh : v ≠ h := by
    intro heq
    have h1 := congrArg Prod.fst heq
    dsimp only [v, h] at h1
    split_ifs at h1 <;> omega
  have hsub : ({v, h} : Finset (ℤ × ℤ)) ⊆ footprintEdgeMids x ∩ interiorGrid m := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_inter, mem_footprintEdgeMids, mem_interiorGrid_iff_Icc]
    rcases hz with rfl | rfl <;>
      (dsimp only [v, h]; split_ifs <;> simp <;> omega)
  calc 2 = ({v, h} : Finset (ℤ × ℤ)).card := by
        rw [card_insert_of_notMem (by simp [hvh]), card_singleton]
    _ ≤ (footprintEdgeMids x ∩ interiorGrid m).card := card_le_card hsub

/-- Coupled interior `S_2` bound: for every irredundant cover `U` of `G_m` with `m ≥ 4`, each
fourfold-covered square forces at least two distinct double-covered interior squares, yielding
`2 s_4 ≤ s_{2,int}`. -/
theorem two_mul_multCount_four_le_interiorMultCount_two {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hm : 4 ≤ m) (hU : IsIrredundantCover m U) :
    2 * multCount m U 4 ≤ interiorMultCount m U 2 := by
  let g : ℤ × ℤ → Finset (ℤ × ℤ) := fun x ↦ footprintEdgeMids x ∩ interiorGrid m
  have hdisj : (multClass m U 4 : Set (ℤ × ℤ)).PairwiseDisjoint g := by
    intro x hx y hy hne
    exact (disjoint_footprint_of_mem_multClass_four hU hx hy hne).mono
      (inter_subset_left.trans (footprintEdgeMids_subset_footprint x))
      (inter_subset_left.trans (footprintEdgeMids_subset_footprint y))
  have hsub : (multClass m U 4).biUnion g ⊆ multClass m U 2 ∩ interiorGrid m := by
    refine biUnion_subset.mpr fun x hx z hz ↦ ?_
    rw [mem_inter] at hz ⊢
    exact ⟨footprintEdgeMids_subset_multClass_two hU hx hz.1, hz.2⟩
  calc 2 * multCount m U 4
      = ∑ _x ∈ multClass m U 4, 2 := by
          rw [multCount_def, sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ multClass m U 4, (g x).card := sum_le_sum fun x hx ↦
          two_le_card_footprintEdgeMids_inter_interiorGrid hm
            (multClass_four_subset_interiorGrid hU.subset_allCards hx)
    _ = ((multClass m U 4).biUnion g).card := (card_biUnion hdisj).symm
    _ ≤ (multClass m U 2 ∩ interiorGrid m).card := card_le_card hsub
    _ = interiorMultCount m U 2 := (interiorMultCount_def m U 2).symm

/-- Coupled card-count upper bound `6 |U| ≤ 3 m^2 - 12 m + 16 ⌊2 m / 3⌋` for every irredundant
cover `U` of `G_m` with `m ≥ 4`. -/
theorem six_mul_card_le_uniform_bound {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 4 ≤ m) (hU : IsIrredundantCover m U) :
    6 * (U.card : ℤ) ≤
      3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 16 * Int.floor ((2 * (m : ℚ)) / 3) := by
  have hbc := six_mul_card_eq_boundary_cancellation (by omega : 3 ≤ m) hU
  have hcoup : 2 * (multCount m U 4 : ℤ) ≤ (interiorMultCount m U 2 : ℤ) := by
    exact_mod_cast two_mul_multCount_four_le_interiorMultCount_two hm hU
  have hs4 : (0 : ℤ) ≤ (multCount m U 4 : ℤ) := Nat.cast_nonneg _
  have hE := interiorSurplus_nonneg hU
  have hne := nonCornerBoundaryCount_le (by omega : 3 ≤ m) hU
  linarith

/-- Uniform general upper bound `F(m) ≤ ⌊(3 m^2 - 12 m + 16 ⌊2 m / 3⌋) / 6⌋` for every `m ≥ 4`. -/
theorem maxIrredundantCard_le_uniform_bound {m : ℕ} (hm : 4 ≤ m) :
    (maxIrredundantCard m : ℤ) ≤
      Int.floor
        ((3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) +
            16 * (Int.floor ((2 * (m : ℚ)) / 3) : ℚ)) / 6) := by
  obtain ⟨U, hU, hcard⟩ :=
    exists_irredundantCover_card_eq_maxIrredundantCard
      (irredundantCovers_nonempty (m := m) (by omega))
  rw [← hcard, Int.le_floor, Int.cast_natCast]
  have h6 : (6 * (U.card : ℤ) : ℚ) ≤
      ((3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 16 * Int.floor ((2 * (m : ℚ)) / 3) : ℤ) : ℚ) := by
    exact_mod_cast six_mul_card_le_uniform_bound hm hU
  push_cast at h6
  linarith

/-- Explicit quadratic consequence `F(m) ≤ (1 / 2) m^2 - 2 m / 9` for every `m ≥ 4`. -/
theorem maxIrredundantCard_le_half_sq_sub_two_ninths {m : ℕ} (hm : 4 ≤ m) :
    (maxIrredundantCard m : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (2 * (m : ℝ)) / 9 := by
  have hQ : (maxIrredundantCard m : ℚ) ≤ (1 / 2 : ℚ) * (m : ℚ) ^ 2 - (2 * (m : ℚ)) / 9 := by
    have hleQ : (maxIrredundantCard m : ℚ) ≤
        (Int.floor
          ((3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) +
              16 * (Int.floor ((2 * (m : ℚ)) / 3) : ℚ)) / 6) : ℚ) := by
      exact_mod_cast maxIrredundantCard_le_uniform_bound hm
    have hfl := hleQ.trans (Int.floor_le _)
    have hf1 : (Int.floor ((2 * (m : ℚ)) / 3) : ℚ) ≤ (2 * (m : ℚ)) / 3 := Int.floor_le _
    linarith
  have hR : ((maxIrredundantCard m : ℚ) : ℝ) ≤
      (((1 / 2 : ℚ) * (m : ℚ) ^ 2 - (2 * (m : ℚ)) / 9) : ℝ) := by
    exact_mod_cast hQ
  push_cast at hR
  exact hR

/-! ### Main asymptotic deficit bounds, asymptotic density, and finite benchmarks -/

/-- Two-sided linear bounds `2 m / 9 ≤ (1 / 2) m^2 - F(m) ≤ 2 m - 3` on the deficit from `m^2 / 2`
for every `m ≥ 6`. -/
theorem linear_deficit_bounds {m : ℕ} (hm : 6 ≤ m) :
    (2 * (m : ℝ)) / 9 ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (maxIrredundantCard m : ℝ) ∧
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (maxIrredundantCard m : ℝ) ≤ 2 * (m : ℝ) - 3 := by
  have hup := maxIrredundantCard_le_half_sq_sub_two_ninths (by omega : 4 ≤ m)
  have hlo := half_sq_sub_two_mul_add_three_le_maxIrredundantCard hm
  constructor <;> linarith

/-- The deficit `(1 / 2) m^2 - F(m)` has exact linear order `Θ(m)` as `m → ∞`. -/
theorem linear_deficit_isTheta :
    (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (maxIrredundantCard m : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ)) := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨2, Filter.eventually_atTop.mpr ⟨6, fun m hm ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨9 / 2, Filter.eventually_atTop.mpr ⟨6, fun m hm ↦ ?_⟩⟩⟩
  · obtain ⟨hlo, hhi⟩ := linear_deficit_bounds hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hm0]
    linarith
  · obtain ⟨hlo, _⟩ := linear_deficit_bounds hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm0, abs_of_nonneg (by linarith)]
    linarith

/-- The maximum irredundant cover density `F(m) / m^2` converges to `1 / 2` as `m → ∞`. -/
theorem tendsto_maxIrredundantCard_div_sq :
    Filter.Tendsto (fun m : ℕ ↦ (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 6 N, fun m hm ↦ ?_⟩
  have hm6 : 6 ≤ m := le_of_max_le_left hm
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_max_le_right hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := linear_deficit_bounds hm6
  have hdiff_nonpos : (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2 - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hsq_pos]
    linarith
  have hdiff_ge : -(2 / (m : ℝ)) ≤ (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2 - 1 / 2 := by
    have hmul : (-(2 / (m : ℝ))) * (m : ℝ) ^ 2 ≤
        (maxIrredundantCard m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) ^ 2 := by
      have hid : (-(2 / (m : ℝ))) * (m : ℝ) ^ 2 = -2 * (m : ℝ) := by field_simp
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hsq_pos).mpr hmul
    have hsimp : ((maxIrredundantCard m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) ^ 2) / (m : ℝ) ^ 2 =
        (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2 - 1 / 2 := by
      field_simp
    rwa [mul_div_cancel_right₀ _ (ne_of_gt hsq_pos), hsimp] at hdiv
  have h2m_lt : 2 / (m : ℝ) < ε := by
    have h2lt : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le hmN)
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)
  rw [Real.dist_eq, abs_of_nonpos hdiff_nonpos]
  linarith

/-- On the `10 × 10` grid, the boundary-interior coupling inequality
`4 N_e - 22 ≤ 2 E + s_{2,int} - s_4` forces `|U| ≤ 39`. -/
theorem card_le_39_of_ten_coupling_bound {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover 10 U)
    (hcoup :
      4 * (nonCornerBoundaryCount 10 U : ℤ) - 22 ≤
        2 * interiorSurplus 10 U + (interiorMultCount 10 U 2 : ℤ) -
          (multCount 10 U 4 : ℤ)) :
    U.card ≤ 39 := by
  have hbc := six_mul_card_eq_212_boundary_cancellation hU
  omega

/-- On the `2 × 2` grid `G_2`, the maximum irredundant cover cardinality is `F(2) = 1`. -/
@[simp] theorem maxIrredundantCard_two : maxIrredundantCard 2 = 1 := by
  have hlo := card_le_maxIrredundantCard (isIrredundantCover_parityCover (by decide : 2 ≤ 2))
  have hhi := maxIrredundantCard_le_card_allCards 2
  rw [card_parityCover (by decide : 2 ≤ 2)] at hlo
  rw [card_allCards (by decide : 1 ≤ 2)] at hhi
  omega

/-- On the `3 × 3` grid `G_3`, the maximum irredundant cover cardinality is `F(3) = 4`. -/
@[simp] theorem maxIrredundantCard_three : maxIrredundantCard 3 = 4 := by
  have hlo := card_le_maxIrredundantCard (isIrredundantCover_parityCover (by decide : 2 ≤ 3))
  have hhi := maxIrredundantCard_le_card_allCards 3
  rw [card_parityCover (by decide : 2 ≤ 3)] at hlo
  rw [card_allCards (by decide : 1 ≤ 3)] at hhi
  omega

/-- Exact card-count decomposition `|𝒰| = |𝒫| + |ℛ|` for the protected period-four staircase
cover. -/
theorem card_protectedStaircaseCover (m : ℕ) :
    (protectedStaircaseCover m).card =
      (staircaseCoreCards m).card + (boundaryRepairCards m).card := by
  rw [protectedStaircaseCover_def, card_union_of_disjoint]
  rw [disjoint_left]
  intro C hP hR
  have hPbounds : ∃ a b : ℤ, (2 ≤ a ∧ a ≤ (m : ℤ) - 2) ∧ (2 ≤ b ∧ b ≤ (m : ℤ) - 2) ∧
      C = cardAt a b := by
    rcases mem_staircaseCoreCards.mp hP with ⟨x, hx, _, rfl⟩ | ⟨x, hx, _, rfl⟩ <;>
      (rw [mem_protectedCore] at hx
       exact ⟨_, _, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩)
  rcases hPbounds with ⟨a, b, ha, hb, rfl⟩
  rw [mem_boundaryRepairCards, mem_topRepairCards, mem_bottomRepairCards,
    mem_leftRepairCards, mem_rightRepairCards] at hR
  rcases hR with ⟨b', _, heq⟩ | ⟨b', _, heq⟩ | ⟨a', _, heq⟩ | ⟨a', _, heq⟩ <;>
    (rw [cardAt_eq_cardAt_iff] at heq; omega)

/-- Concrete card counts for the `8 × 8` protected period-four irredundant cover: `8` core
staircase cards, `12` boundary-repair cards, and `20` cards in total. -/
theorem card_protectedStaircaseCover_eight :
    (staircaseCoreCards 8).card = 8 ∧
      (boundaryRepairCards 8).card = 12 ∧
      (protectedStaircaseCover 8).card = 20 := by
  have hcore : (staircaseCoreCards 8).card = 8 := by
    rw [card_staircaseCoreCards (by decide : 6 ≤ 8)]; norm_num
  have hrep : (boundaryRepairCards 8).card = 12 := by
    have hZ := card_boundaryRepairCards_eq (by decide : 6 ≤ 8)
    rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℤ) : ℝ) by norm_num,
      show (((8 : ℕ) : ℝ) - 4) / 2 = ((2 : ℤ) : ℝ) by norm_num,
      Int.ceil_intCast, Int.ceil_intCast] at hZ
    omega
  exact ⟨hcore, hrep, by rw [card_protectedStaircaseCover 8, hcore, hrep]⟩

/-- Concrete witness of a fourfold-covered square `(4, 4) ∈ S_4` in the irredundant parity cover
on `G_5`, confirming joint satisfiability of the `S_4`-footprint hypotheses for `m ≥ 4`. -/
theorem four_four_mem_multClass_four_parityCover_five :
    (4, 4) ∈ multClass 5 (parityCover 5) 4 := by
  rw [mem_multClass]
  refine ⟨by rw [mem_grid]; omega, ?_⟩
  rw [coverMult_def, show (parityCover 5).filter (fun C ↦ (4, 4) ∈ C) = surroundingCards (4, 4) by
    ext C; simp only [mem_filter, mem_parityCover, mem_surroundingCards]
    constructor
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, h44⟩
      rw [mem_cardAt] at h44; simp only [cardAt_eq_cardAt_iff]; omega
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨⟨_, mem_parityCoords.mpr (by omega), _, mem_parityCoords.mpr (by omega), rfl⟩,
          by rw [mem_cardAt]; omega⟩, card_surroundingCards]

end Papers.arxiv_2609_10063
