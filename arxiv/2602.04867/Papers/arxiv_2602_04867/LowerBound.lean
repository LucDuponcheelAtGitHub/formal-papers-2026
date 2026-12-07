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

public import Papers.arxiv_2602_04867.MainResult

import Mathlib.Data.Nat.Choose.Basic

/-!
# Sphere-Covering Volume Lower Bound and Optimum Size Bounds (Section 4)

Formalizes Section 4 (`\label{sec:lower}`) of Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- Radius-$3$ Johnson neighborhood `johnsonBallThree` ($\mathcal{N}_3(B)$) and exact volume
  `card_johnsonBallThree` (`#𝒩₃(B) = ∑_{i=3}^6 C(6, i) C(54, 6 - i) = 517,870`).
- Total $6$-subset count `card_powersetCard_sixty_six` (`C(60, 6) = 50,063,860`) and the
  union-bound inequality `union_bound_isInterCovering`.
- Ceiling-division lower bound `card_ge_ninety_seven_of_isInterCovering` (`#ℱ ≥ 97` for every
  valid `(6, 3)`-covering family `ℱ`).
- Optimal covering size `minCoveringSize` ($M$), identification with
  `(SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3`, and the combined gap `97 ≤ M ≤ 910`.
- Remark ("What the bound does and does not say"): necessity (`#ℱ < 97 → ¬ IsInterCovering ...`)
  and explicit overlapping-neighborhood witness explaining why `97` need not be achievable.

## Main declarations

- `johnsonBallThree`, `johnsonBallThree_def`, `mem_johnsonBallThree_iff_le_card_inter`
- `ballVolumeSixtyThree_eq`, `card_johnsonBallThree`, `card_powersetCard_sixty_six`
- `union_bound_isInterCovering`, `ceil_div_fifty_million_eq`,
  `card_ge_ninety_seven_of_isInterCovering`
- `minCoveringSize`, `minCoveringSize_def`, `exists_isInterCovering_card_eq_minCoveringSize`,
  `minCoveringSize_eq_distDomNum_groundSet`, `minCoveringSize_eq_distDomNum_fin`,
  `ninety_seven_le_minCoveringSize`, `minCoveringSize_bounds`,
  `distDomNum_johnsonGraph_fin_sixty_bounds`
- `not_isInterCovering_of_card_lt_ninety_seven`, `exists_overlapping_johnsonBallThree`

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 4 (`sec:lower`, `eq:N`, `eq:lower`): all declarations above.

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Radius-3 Neighborhood and Exact Volume (Section 4) -/

section BallVolume

/-- The radius-`3` Johnson neighborhood `𝒩₃(B) = {S ∈ powersetCard 6 U : d_J(S, B) ≤ 3}`. -/
def johnsonBallThree {α : Type*} [DecidableEq α] (U B : Finset α) : Finset (Finset α) :=
  (U.powersetCard 6).filter fun S ↦ Finset.johnsonDist S B ≤ 3

/-- Definitional unfolding of `johnsonBallThree`. -/
theorem johnsonBallThree_def {α : Type*} [DecidableEq α] (U B : Finset α) :
    johnsonBallThree U B = (U.powersetCard 6).filter fun S ↦ Finset.johnsonDist S B ≤ 3 := by rfl

@[simp, grind =]
theorem mem_johnsonBallThree_iff {α : Type*} [DecidableEq α] {U B S : Finset α} :
    S ∈ johnsonBallThree U B ↔ S ∈ U.powersetCard 6 ∧ Finset.johnsonDist S B ≤ 3 := by
  simp [johnsonBallThree_def]

/-- On `6`-subsets `S ∈ U.powersetCard 6`, `S ∈ 𝒩₃(B)` holds iff `3 ≤ #(S ∩ B)`. -/
theorem mem_johnsonBallThree_iff_le_card_inter {α : Type*} [DecidableEq α]
    {U B S : Finset α} (hS : S ∈ U.powersetCard 6) :
    S ∈ johnsonBallThree U B ↔ 3 ≤ #(S ∩ B) := by
  rw [mem_johnsonBallThree_iff, and_iff_right hS]
  exact Finset.johnsonDist_le_iff_le_card_inter (Finset.mem_powersetCard.mp hS).2

/-- Identification of `johnsonBallThree U B` with the intersection-threshold filter. -/
theorem johnsonBallThree_eq_filter_le_card_inter {α : Type*} [DecidableEq α]
    (U B : Finset α) :
    johnsonBallThree U B = (U.powersetCard 6).filter fun S ↦ 3 ≤ #(S ∩ B) := by
  ext S
  simp only [Finset.mem_filter]
  constructor
  · intro h
    have hS := (mem_johnsonBallThree_iff.mp h).1
    exact ⟨hS, (mem_johnsonBallThree_iff_le_card_inter hS).mp h⟩
  · rintro ⟨hS, hle⟩
    exact (mem_johnsonBallThree_iff_le_card_inter hS).mpr hle

/-- Closed numerical evaluation `∑_{i=3}^{6} C(6, i) C(54, 6 - i) = 517,870`. -/
theorem ballVolumeSixtyThree_eq :
    ∑ i ∈ Finset.Icc 3 6, (6).choose i * (54).choose (6 - i) = 517870 := by
  decide

/-- Every `B ∈ (groundSet 60).powersetCard 6` has radius-`3` Johnson neighborhood of exact
cardinality `517,870`. -/
theorem card_johnsonBallThree {B : Finset ℕ} (hB : B ∈ (groundSet 60).powersetCard 6) :
    #(johnsonBallThree (groundSet 60) B) = 517870 := by
  rw [johnsonBallThree_eq_filter_le_card_inter,
    Finset.card_powersetCard_filter_le_card_inter hB, card_groundSet]
  exact ballVolumeSixtyThree_eq

/-- Exact total count of `6`-subsets of `groundSet 60`: `C(60, 6) = 50,063,860`. -/
theorem card_powersetCard_sixty_six : #((groundSet 60).powersetCard 6) = 50063860 := by
  rw [Finset.card_powersetCard, card_groundSet]
  decide

end BallVolume

/-! ### 2. Union Bound, Lower Bound `97`, and Gap `97 ≤ M ≤ 910` -/

section LowerBoundAndGap

/-- Union-bound inequality: any `(6, 3)`-covering family `ℱ` on `groundSet 60` satisfies
`50,063,860 ≤ #ℱ * 517,870`. -/
theorem union_bound_isInterCovering {ℱ : Finset (Finset ℕ)}
    (hℱ : Finset.IsInterCovering (groundSet 60) 6 3 ℱ) :
    50063860 ≤ #ℱ * 517870 := by
  have h := hℱ.card_powersetCard_le_mul
  rw [card_groundSet, ballVolumeSixtyThree_eq] at h
  have h60 : (60).choose 6 = 50063860 := by decide
  rwa [h60] at h

/-- Exact ceiling division `⌈50,063,860 / 517,870⌉ = 97`. -/
theorem ceil_div_fifty_million_eq : (50063860 + 517870 - 1) / 517870 = 97 := by
  decide

/-- Every `(6, 3)`-covering family on `groundSet 60` has at least `97` blocks. -/
theorem card_ge_ninety_seven_of_isInterCovering {ℱ : Finset (Finset ℕ)}
    (hℱ : Finset.IsInterCovering (groundSet 60) 6 3 ℱ) :
    97 ≤ #ℱ := by
  have h := hℱ.ceil_div_le_card (by rw [card_groundSet, ballVolumeSixtyThree_eq]; decide)
  rw [card_groundSet, ballVolumeSixtyThree_eq] at h
  have h60 : (60).choose 6 = 50063860 := by decide
  rw [h60, ceil_div_fifty_million_eq] at h
  exact h

/-- The minimum cardinality `M` of a `(6, 3)`-intersection-covering family on `groundSet 60`. -/
noncomputable def minCoveringSize : ℕ :=
  sInf {m | ∃ ℱ : Finset (Finset ℕ), Finset.IsInterCovering (groundSet 60) 6 3 ℱ ∧ #ℱ = m}

/-- Definitional unfolding of `minCoveringSize`. -/
theorem minCoveringSize_def :
    minCoveringSize =
      sInf {m | ∃ ℱ : Finset (Finset ℕ), Finset.IsInterCovering (groundSet 60) 6 3 ℱ ∧ #ℱ = m} :=
  by rfl

/-- Attainment of `minCoveringSize`: there exists a `(6, 3)`-intersection-covering family on
`groundSet 60` of cardinality `minCoveringSize`. -/
theorem exists_isInterCovering_card_eq_minCoveringSize :
    ∃ ℱ : Finset (Finset ℕ),
      Finset.IsInterCovering (groundSet 60) 6 3 ℱ ∧ #ℱ = minCoveringSize := by
  have hne :
      {m | ∃ ℱ : Finset (Finset ℕ),
        Finset.IsInterCovering (groundSet 60) 6 3 ℱ ∧ #ℱ = m}.Nonempty :=
    ⟨910, blockFamily, thm_main.2, card_blockFamily⟩
  rw [minCoveringSize_def]
  exact Nat.sInf_mem hne

/-- Identification of `minCoveringSize` with
`(SimpleGraph.johnsonGraph ↥(groundSet 60) 6).distDomNum 3`. -/
theorem minCoveringSize_eq_distDomNum_groundSet :
    minCoveringSize = (SimpleGraph.johnsonGraph ↥(groundSet 60) 6).distDomNum 3 := by
  rw [minCoveringSize_def,
    ← distDomNum_johnsonGraph_eq_sInf_isInterCovering (groundSet 60) (by decide : 3 ≤ 6)]

/-- Identification of `minCoveringSize` with
`(SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3`. -/
theorem minCoveringSize_eq_distDomNum_fin :
    minCoveringSize = (SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3 := by
  rw [minCoveringSize_eq_distDomNum_groundSet,
    (johnsonGraphIsoGroundSet 60 6).distDomNum_eq 3]

/-- Upper bound `minCoveringSize ≤ #ℱ` for any `(6, 3)`-covering family `ℱ`. -/
theorem minCoveringSize_le_card_of_isInterCovering {ℱ : Finset (Finset ℕ)}
    (hℱ : Finset.IsInterCovering (groundSet 60) 6 3 ℱ) :
    minCoveringSize ≤ #ℱ := by
  rw [minCoveringSize_def]
  exact Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Sphere-covering lower bound `97 ≤ minCoveringSize`. -/
theorem ninety_seven_le_minCoveringSize : 97 ≤ minCoveringSize := by
  rw [minCoveringSize_def]
  refine le_csInf ⟨910, blockFamily, thm_main.2, card_blockFamily⟩ ?_
  rintro m ⟨ℱ, hℱ, rfl⟩
  exact card_ge_ninety_seven_of_isInterCovering hℱ

/-- Combined lower and upper bounds `97 ≤ minCoveringSize ≤ 910`. -/
theorem minCoveringSize_bounds : 97 ≤ minCoveringSize ∧ minCoveringSize ≤ 910 :=
  ⟨ninety_seven_le_minCoveringSize,
    (minCoveringSize_le_card_of_isInterCovering thm_main.2).trans_eq card_blockFamily⟩

/-- Canonical Johnson-graph distance-domination bounds `97 ≤ γ₃(J(60, 6)) ≤ 910`. -/
theorem distDomNum_johnsonGraph_fin_sixty_bounds :
    97 ≤ (SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3 ∧
      (SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3 ≤ 910 := by
  rw [← minCoveringSize_eq_distDomNum_fin]
  exact minCoveringSize_bounds

end LowerBoundAndGap

/-! ### 3. Necessity and Overlap Remark (Section 4) -/

section NecessityAndOverlap

/-- Necessity of `97` blocks: any family with fewer than `97` blocks fails to guarantee a
triple intersection with every `6`-subset of `groundSet 60`. -/
theorem not_isInterCovering_of_card_lt_ninety_seven {ℱ : Finset (Finset ℕ)} (hlt : #ℱ < 97) :
    ¬ Finset.IsInterCovering (groundSet 60) 6 3 ℱ := fun hcov ↦ by
  have hge := card_ge_ninety_seven_of_isInterCovering hcov
  omega

/-- Distinct blocks in `J(60, 6)` can have overlapping radius-`3` neighborhoods, so the union of
two balls has strictly fewer than `2 * 517,870` vertices. -/
theorem exists_overlapping_johnsonBallThree :
    ∃ B₁ ∈ (groundSet 60).powersetCard 6,
      ∃ B₂ ∈ (groundSet 60).powersetCard 6,
        B₁ ≠ B₂ ∧
          #(johnsonBallThree (groundSet 60) B₁ ∪ johnsonBallThree (groundSet 60) B₂) <
            2 * 517870 := by
  let B₁ : Finset ℕ := {1, 2, 3, 4, 5, 6}
  let B₂ : Finset ℕ := {1, 2, 3, 4, 5, 7}
  have hB₁ : B₁ ∈ (groundSet 60).powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by decide⟩
    rw [mem_groundSet_iff]
    simp only [B₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hB₂ : B₂ ∈ (groundSet 60).powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by decide⟩
    rw [mem_groundSet_iff]
    simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hne : B₁ ≠ B₂ := by decide
  have hmem₁ : B₁ ∈ johnsonBallThree (groundSet 60) B₁ := by
    rw [mem_johnsonBallThree_iff_le_card_inter hB₁, Finset.inter_self,
      (Finset.mem_powersetCard.mp hB₁).2]
    decide
  have hmem₂ : B₁ ∈ johnsonBallThree (groundSet 60) B₂ := by
    rw [mem_johnsonBallThree_iff_le_card_inter hB₁]
    decide
  have hinter_pos :
      0 < #(johnsonBallThree (groundSet 60) B₁ ∩ johnsonBallThree (groundSet 60) B₂) :=
    Finset.card_pos.mpr ⟨B₁, Finset.mem_inter.mpr ⟨hmem₁, hmem₂⟩⟩
  have hinc := Finset.card_union_add_card_inter
    (johnsonBallThree (groundSet 60) B₁) (johnsonBallThree (groundSet 60) B₂)
  rw [card_johnsonBallThree hB₁, card_johnsonBallThree hB₂] at hinc
  refine ⟨B₁, hB₁, B₂, hB₂, hne, ?_⟩
  omega

end NecessityAndOverlap

end Papers.arxiv_2602_04867
