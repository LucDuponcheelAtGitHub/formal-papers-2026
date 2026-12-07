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
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Defect Framework and Boundary-Cancellation Identities

This module formalizes the multiplicity-counting defect framework and boundary-cancellation
identities of Aksel Eruysal and S. Kaan Gürbüzer,
*"Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards"*
(`arXiv:2609.10063v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_10063.coverMult_le_four`,
  `Papers.arxiv_2609_10063.coverMult_le_two_of_mem_boundaryGrid`,
  `Papers.arxiv_2609_10063.sum_multCount_eq_sq`,
  `Papers.arxiv_2609_10063.sum_weighted_multCount_eq_four_mul_card`,
  `Papers.arxiv_2609_10063.card_le_multCount_one`,
  `Papers.arxiv_2609_10063.privateSurplus_nonneg`: multiplicity upper bounds, grid area and
  card-square incidence equations, and nonnegativity of private-square surplus.
- `Papers.arxiv_2609_10063.five_mul_card_eq_two_mul_sq_sub_coverDefect`,
  `Papers.arxiv_2609_10063.five_mul_card_eq_200_sub_coverDefect`,
  `Papers.arxiv_2609_10063.card_le_39_of_coverDefect_pos`: the global defect identity and its
  `10 × 10` specialization and positivity criterion.
- `Papers.arxiv_2609_10063.cornerCards_subset_of_isIrredundantCover`,
  `Papers.arxiv_2609_10063.card_eq_four_add_nonCornerBoundaryCount_add_interiorCardCount`,
  `Papers.arxiv_2609_10063.not_three_consecutive_sideCards`,
  `Papers.arxiv_2609_10063.ceil_two_mul_sub_one_div_three_eq_floor`,
  `Papers.arxiv_2609_10063.nonCornerBoundaryCount_le`: forced corner cards, card split,
  line-of-three lemma, and upper bound on non-corner boundary cards.
- `Papers.arxiv_2609_10063.boundaryMultCount_one_eq`,
  `Papers.arxiv_2609_10063.interiorSurplus_nonneg`,
  `Papers.arxiv_2609_10063.privateSurplus_eq_boundary_cancellation`,
  `Papers.arxiv_2609_10063.five_mul_card_eq_first_general`,
  `Papers.arxiv_2609_10063.card_eq_second_general`,
  `Papers.arxiv_2609_10063.six_mul_card_eq_boundary_cancellation`,
  `Papers.arxiv_2609_10063.six_mul_card_eq_212_boundary_cancellation`: boundary surplus,
  interior area relation, and boundary-cancellation identity.

## Source correspondence

- `\label{sec:defect-identity}` (`arXiv:2609.10063v2`, lines 329–398, Equations (1)–(2),
  Theorem 3.1 `\label{D_U theo}`, Corollary 3.2, Remark 3.3).
- Section 3.2 (`arXiv:2609.10063v2`, lines 412–624, Equation (3) `\label{eq:N-split}`,
  Lemmas 3.4–3.5, Equations (4)–(7) `\label{eq:Pb}`, Theorem 3.6
  `\label{eq:cancellation-general}`) and Section 4 (lines 1252–1255).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-! ### Covering-multiplicity bounds and multiplicity-class partitions -/

private theorem card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 :=
  (card_insert_le a {b}).trans (by simp)

private theorem card_quad_le_four {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 :=
  (card_insert_le a {b, c, d}).trans <| Nat.succ_le_succ <|
    (card_insert_le b {c, d}).trans <| Nat.succ_le_succ (card_pair_le_two c d)

/-- Every square is covered by at most four cards in any subcollection of `𝒞_m`. -/
theorem coverMult_le_four {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} (hU : U ⊆ allCards m)
    (x : ℤ × ℤ) : coverMult U x ≤ 4 := by
  rw [coverMult_def]
  refine (card_le_card (t := {cardAt (x.1 - 1) (x.2 - 1), cardAt (x.1 - 1) x.2,
      cardAt x.1 (x.2 - 1), cardAt x.1 x.2}) fun C hC ↦ ?_).trans (card_quad_le_four _ _ _ _)
  rw [mem_filter] at hC
  rcases mem_allCards.mp (hU hC.1) with ⟨a, b, _, _, rfl⟩
  have hx := mem_cardAt.mp hC.2
  simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]
  omega

/-- Every boundary square of `G_m` is covered by at most two cards in any subcollection of
`𝒞_m`. -/
theorem coverMult_le_two_of_mem_boundaryGrid {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) {x : ℤ × ℤ} (hx : x ∈ boundaryGrid m) : coverMult U x ≤ 2 := by
  rw [coverMult_def]
  have hrow (a₀ : ℤ)
      (ha₀ : ∀ a : ℤ, 1 ≤ a → a ≤ (m : ℤ) - 1 → (x.1 = a ∨ x.1 = a + 1) → a = a₀) :
      (U.filter fun C ↦ x ∈ C).card ≤ 2 := by
    refine (card_le_card (t := {cardAt a₀ (x.2 - 1), cardAt a₀ x.2}) fun C hC ↦ ?_).trans
      (card_pair_le_two _ _)
    rw [mem_filter] at hC
    rcases mem_allCards.mp (hU hC.1) with ⟨a, b, ha, _, rfl⟩
    have hxc := mem_cardAt.mp hC.2
    have := ha₀ a ha.1 ha.2 hxc.1
    simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]
    omega
  have hcol (b₀ : ℤ)
      (hb₀ : ∀ b : ℤ, 1 ≤ b → b ≤ (m : ℤ) - 1 → (x.2 = b ∨ x.2 = b + 1) → b = b₀) :
      (U.filter fun C ↦ x ∈ C).card ≤ 2 := by
    refine (card_le_card (t := {cardAt (x.1 - 1) b₀, cardAt x.1 b₀}) fun C hC ↦ ?_).trans
      (card_pair_le_two _ _)
    rw [mem_filter] at hC
    rcases mem_allCards.mp (hU hC.1) with ⟨a, b, _, hb, rfl⟩
    have hxc := mem_cardAt.mp hC.2
    have := hb₀ b hb.1 hb.2 hxc.2
    simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]
    omega
  rcases (mem_boundaryGrid.mp hx).2 with (hx₁ | hx₁) | (hx₂ | hx₂)
  · exact hrow 1 (by omega)
  · exact hrow ((m : ℤ) - 1) (by omega)
  · exact hcol 1 (by omega)
  · exact hcol ((m : ℤ) - 1) (by omega)

/-- Triple-covered grid squares lie strictly in the interior `I_m`. -/
theorem multClass_three_subset_interiorGrid {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) : multClass m U 3 ⊆ interiorGrid m := fun _ hx ↦ by
  rw [mem_multClass] at hx
  exact mem_interiorGrid.mpr ⟨hx.1, fun hxb ↦ by
    have := coverMult_le_two_of_mem_boundaryGrid hU hxb; omega⟩

/-- Fourfold-covered grid squares lie strictly in the interior `I_m`. -/
theorem multClass_four_subset_interiorGrid {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) : multClass m U 4 ⊆ interiorGrid m := fun _ hx ↦ by
  rw [mem_multClass] at hx
  exact mem_interiorGrid.mpr ⟨hx.1, fun hxb ↦ by
    have := coverMult_le_two_of_mem_boundaryGrid hU hxb; omega⟩

private theorem mapsTo_coverMult {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {S : Finset (ℤ × ℤ)} (hS : S ⊆ grid m) :
    (S : Set (ℤ × ℤ)).MapsTo (coverMult U) ({1, 2, 3, 4} : Finset ℕ) := fun x hxS ↦ by
  have hlo := hU.one_le_coverMult (hS hxS)
  have hhi := coverMult_le_four hU.subset_allCards x
  simp only [mem_coe, mem_insert, mem_singleton]
  omega

private theorem filter_coverMult_eq_inter {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ grid m) (j : ℕ) :
    S.filter (fun x ↦ coverMult U x = j) = multClass m U j ∩ S := by
  ext x
  simp only [mem_filter, mem_inter, mem_multClass]
  exact ⟨fun ⟨hx, hj⟩ ↦ ⟨⟨hS hx, hj⟩, hx⟩, fun ⟨⟨_, hj⟩, hx⟩ ↦ ⟨hx, hj⟩⟩

private theorem card_eq_sum_multClass_inter {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {S : Finset (ℤ × ℤ)} (hS : S ⊆ grid m) :
    (multClass m U 1 ∩ S).card + (multClass m U 2 ∩ S).card +
        (multClass m U 3 ∩ S).card + (multClass m U 4 ∩ S).card = S.card := by
  have h := (card_eq_sum_card_fiberwise (mapsTo_coverMult hU hS)).symm
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton,
    filter_coverMult_eq_inter hS] at h
  omega

private theorem multClass_inter_grid {m : ℕ} {U : Finset (Finset (ℤ × ℤ))} (j : ℕ) :
    multClass m U j ∩ grid m = multClass m U j :=
  inter_eq_left.mpr (by rw [multClass_def]; exact filter_subset _ _)

/-- In an irredundant cover of `G_m`, the counts `s_1, s_2, s_3, s_4` sum to `m^2`. -/
theorem sum_multCount_eq_sq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) :
    multCount m U 1 + multCount m U 2 + multCount m U 3 + multCount m U 4 = m ^ 2 := by
  have h := card_eq_sum_multClass_inter hU (Subset.refl (grid m))
  simpa only [multClass_inter_grid, ← multCount_def, card_grid] using h

private theorem sum_coverMult_eq_sum_card_inter (U : Finset (Finset (ℤ × ℤ)))
    (S : Finset (ℤ × ℤ)) :
    ∑ x ∈ S, coverMult U x = ∑ C ∈ U, (C ∩ S).card := by
  simp_rw [coverMult_def, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun C _ ↦ ?_
  rw [← sum_filter]
  exact sum_congr (by ext x; simp [and_comm]) fun _ _ ↦ rfl

private theorem sum_coverMult_eq_weighted_inter {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) {S : Finset (ℤ × ℤ)} (hS : S ⊆ grid m) :
    ∑ x ∈ S, coverMult U x =
      (multClass m U 1 ∩ S).card + 2 * (multClass m U 2 ∩ S).card +
        3 * (multClass m U 3 ∩ S).card + 4 * (multClass m U 4 ∩ S).card := by
  have h := (sum_fiberwise_of_maps_to (mapsTo_coverMult hU hS) (coverMult U)).symm
  have hterm (j : ℕ) : ∑ x ∈ S with coverMult U x = j, coverMult U x =
      j * (multClass m U j ∩ S).card := by
    rw [filter_coverMult_eq_inter hS,
      sum_const_nat (fun x hx ↦ (mem_multClass.mp (mem_inter.mp hx).1).2), mul_comm]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton, hterm, one_mul] at h
  omega

/-- Double-counting card-square incidences equates `s_1 + 2 s_2 + 3 s_3 + 4 s_4` to `4 |U|`. -/
theorem sum_weighted_multCount_eq_four_mul_card {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) :
    multCount m U 1 + 2 * multCount m U 2 + 3 * multCount m U 3 + 4 * multCount m U 4 =
      4 * U.card := by
  have h₁ := sum_coverMult_eq_weighted_inter hU (Subset.refl (grid m))
  simp only [multClass_inter_grid, ← multCount_def] at h₁
  have h₂ := sum_coverMult_eq_sum_card_inter U (grid m)
  have hcard : ∀ C ∈ U, (C ∩ grid m).card = 4 := fun C hCU ↦ by
    have hC := hU.subset_allCards hCU
    rw [inter_eq_left.mpr (subset_grid_of_mem_allCards hC)]
    exact card_eq_four_of_mem_allCards hC
  rw [sum_const_nat hcard, mul_comm] at h₂
  exact h₁.symm.trans h₂

private theorem card_le_card_of_private_inter {m : ℕ} {U V : Finset (Finset (ℤ × ℤ))}
    {T : Finset (ℤ × ℤ)} (hVU : V ⊆ U) (hT : T ⊆ multClass m U 1)
    (hne : ∀ C ∈ V, (C ∩ T).Nonempty) : V.card ≤ T.card := by
  have hdisj : (V : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun C ↦ C ∩ T) := by
    intro C₁ hC₁ C₂ hC₂ hneC
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    rw [mem_inter] at hx₁ hx₂
    have hmult := (mem_multClass.mp (hT hx₁.2)).2
    have hge := two_le_coverMult_of_mem_of_ne (hVU hC₁) (hVU hC₂) hneC hx₁.1 hx₂.1
    omega
  have hle : V.card ≤ ∑ C ∈ V, (C ∩ T).card := by
    rw [card_eq_sum_ones V]
    exact sum_le_sum fun C hC ↦ card_pos.mpr (hne C hC)
  have hsub : V.biUnion (fun C ↦ C ∩ T) ⊆ T :=
    biUnion_subset.mpr fun C _ ↦ inter_subset_right
  exact hle.trans ((card_biUnion hdisj).symm ▸ card_le_card hsub)

/-- Every irredundant cover has at least as many private grid squares as selected cards. -/
theorem card_le_multCount_one {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : U.card ≤ multCount m U 1 := by
  rw [multCount_def]
  refine card_le_card_of_private_inter (Subset.refl U) (Subset.refl _) fun C hCU ↦ ?_
  obtain ⟨x, hx⟩ := hU.exists_privateSquare hCU
  rw [isPrivateSquare_iff] at hx
  have hxg := subset_grid_of_mem_allCards (hU.subset_allCards hCU) hx.2.1
  exact ⟨x, mem_inter.mpr ⟨hx.2.1, mem_multClass.mpr ⟨hxg, hx.2.2⟩⟩⟩

/-- The private-square surplus `p_U = s_1 - |U|` of an irredundant cover is nonnegative. -/
theorem privateSurplus_nonneg {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : 0 ≤ privateSurplus m U := by
  rw [privateSurplus_def]
  have h := card_le_multCount_one hU
  omega

/-! ### Global defect identity and `10 × 10` consequences -/

/-- For every irredundant cover `U` of `G_m` with `m ≥ 2`, `5 |U| = 2 m^2 - D_U`, where
`D_U = (s_1 - |U|) - (s_3 + 2 s_4)`. -/
theorem five_mul_card_eq_two_mul_sq_sub_coverDefect {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 2 ≤ m) (hU : IsIrredundantCover m U) :
    5 * (U.card : ℤ) = 2 * (m : ℤ) ^ 2 - coverDefect m U ∧
      coverDefect m U =
        ((multCount m U 1 : ℤ) - (U.card : ℤ)) -
          ((multCount m U 3 : ℤ) + 2 * (multCount m U 4 : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hareaZ : (multCount (2 + k) U 1 : ℤ) + (multCount (2 + k) U 2 : ℤ) +
      (multCount (2 + k) U 3 : ℤ) + (multCount (2 + k) U 4 : ℤ) = ((2 + k : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast sum_multCount_eq_sq hU
  have hincZ : (multCount (2 + k) U 1 : ℤ) + 2 * (multCount (2 + k) U 2 : ℤ) +
      3 * (multCount (2 + k) U 3 : ℤ) + 4 * (multCount (2 + k) U 4 : ℤ) = 4 * (U.card : ℤ) := by
    exact_mod_cast sum_weighted_multCount_eq_four_mul_card hU
  rw [coverDefect_def, privateSurplus_def]
  exact ⟨by linarith, rfl⟩

/-- Specialization of the global defect identity to the `10 × 10` grid (`5 |U| = 200 - D_U`). -/
theorem five_mul_card_eq_200_sub_coverDefect {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover 10 U) :
    5 * (U.card : ℤ) = 200 - coverDefect 10 U ∧
      coverDefect 10 U =
        ((multCount 10 U 1 : ℤ) - (U.card : ℤ)) -
          ((multCount 10 U 3 : ℤ) + 2 * (multCount 10 U 4 : ℤ)) := by
  have ⟨h₁, h₂⟩ := five_mul_card_eq_two_mul_sq_sub_coverDefect (by decide : 2 ≤ 10) hU
  push_cast at h₁
  exact ⟨by linarith, h₂⟩

/-- On the `10 × 10` grid, strict positivity `D_U > 0` of the cover defect forces `|U| ≤ 39`. -/
theorem card_le_39_of_coverDefect_pos {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover 10 U) (hpos : 0 < coverDefect 10 U) : U.card ≤ 39 := by
  have h := (five_mul_card_eq_200_sub_coverDefect hU).1
  omega

/-! ### Forced corner cards, line-of-three restriction, and non-corner boundary card bound -/

/-- For `m ≥ 3`, all four corner cards belong to every irredundant cover of `G_m`. -/
theorem cornerCards_subset_of_isIrredundantCover {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) : cornerCards m ⊆ U := by
  have huniq (x y a₀ b₀ : ℤ) (hxy : (x, y) ∈ grid m)
      (hforce : ∀ a b : ℤ, (1 ≤ a ∧ a ≤ (m : ℤ) - 1) → (1 ≤ b ∧ b ≤ (m : ℤ) - 1) →
        ((x = a ∨ x = a + 1) ∧ (y = b ∨ y = b + 1)) → a = a₀ ∧ b = b₀) :
      cardAt a₀ b₀ ∈ U := by
    obtain ⟨D, hDU, hxD⟩ := coverMult_pos_iff.mp (hU.one_le_coverMult hxy)
    rcases mem_allCards.mp (hU.subset_allCards hDU) with ⟨a, b, ha, hb, rfl⟩
    obtain ⟨rfl, rfl⟩ := hforce a b ha hb (mem_cardAt.mp hxD)
    exact hDU
  intro C hC
  rcases mem_cornerCards.mp hC with rfl | rfl | rfl | rfl
  · exact huniq 1 1 1 1 (by rw [mem_grid]; omega) (by omega)
  · exact huniq 1 (m : ℤ) 1 ((m : ℤ) - 1) (by rw [mem_grid]; omega) (by omega)
  · exact huniq (m : ℤ) 1 ((m : ℤ) - 1) 1 (by rw [mem_grid]; omega) (by omega)
  · exact huniq (m : ℤ) (m : ℤ) ((m : ℤ) - 1) ((m : ℤ) - 1) (by rw [mem_grid]; omega) (by omega)

private theorem cornerCards_subset_boundaryCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) : cornerCards m ⊆ boundaryCards m U := by
  intro C hC
  rw [mem_boundaryCards]
  refine ⟨cornerCards_subset_of_isIrredundantCover hm hU hC, ?_⟩
  rcases mem_cornerCards.mp hC with rfl | rfl | rfl | rfl <;>
    · rw [isBoundaryCard_cardAt_iff]; omega

private theorem cornerCards_union_nonCornerBoundaryCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    cornerCards m ∪ nonCornerBoundaryCards m U = boundaryCards m U := by
  rw [nonCornerBoundaryCards_def]
  exact union_sdiff_of_subset (cornerCards_subset_boundaryCards hm hU)

private theorem disjoint_cornerCards_nonCornerBoundaryCards (m : ℕ)
    (U : Finset (Finset (ℤ × ℤ))) :
    Disjoint (cornerCards m) (nonCornerBoundaryCards m U) := by
  rw [nonCornerBoundaryCards_def]
  exact disjoint_sdiff

private theorem boundaryCards_union_interiorCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) : boundaryCards m U ∪ interiorCards m U = U := by
  ext C
  simp only [mem_union, mem_boundaryCards, mem_interiorCards]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hCU ↦
    if hb : IsBoundaryCard m C then Or.inl ⟨hCU, hb⟩ else Or.inr ⟨hCU, hU hCU, hb⟩⟩

private theorem disjoint_boundaryCards_interiorCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) :
    Disjoint (boundaryCards m U) (interiorCards m U) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_interiorCards.mp h₂).2.2 (mem_boundaryCards.mp h₁).2

private theorem card_boundaryCards_eq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    (boundaryCards m U).card = 4 + nonCornerBoundaryCount m U := by
  rw [← cornerCards_union_nonCornerBoundaryCards hm hU,
    card_union_of_disjoint (disjoint_cornerCards_nonCornerBoundaryCards m U),
    card_cornerCards hm, nonCornerBoundaryCount_def]

/-- Decomposition of the total number of selected cards into the four forced corner cards,
non-corner boundary cards `N_e`, and interior cards `N_{int}`. -/
theorem card_eq_four_add_nonCornerBoundaryCount_add_interiorCardCount {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    U.card = 4 + nonCornerBoundaryCount m U + interiorCardCount m U := by
  conv_lhs => rw [← boundaryCards_union_interiorCards hU.subset_allCards]
  rw [card_union_of_disjoint (disjoint_boundaryCards_interiorCards m U),
    card_boundaryCards_eq hm hU, interiorCardCount_def]

private theorem not_three_horiz_cards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (a t : ℤ)
    (h₀ : cardAt a t ∈ U) (h₁ : cardAt a (t + 1) ∈ U) (h₂ : cardAt a (t + 2) ∈ U) : False := by
  obtain ⟨x, hx⟩ := hU.exists_privateSquare h₁
  rw [isPrivateSquare_iff_unique] at hx
  rcases mem_cardAt.mp hx.2.1 with ⟨hx₁, hx₂ | hx₂⟩
  · have heq := cardAt_eq_cardAt_iff.mp (hx.2.2 _ h₀ (mem_cardAt.mpr ⟨hx₁, Or.inr hx₂⟩))
    omega
  · have heq := cardAt_eq_cardAt_iff.mp (hx.2.2 _ h₂ (mem_cardAt.mpr ⟨hx₁, Or.inl (by omega)⟩))
    omega

private theorem not_three_vert_cards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (t b : ℤ)
    (h₀ : cardAt t b ∈ U) (h₁ : cardAt (t + 1) b ∈ U) (h₂ : cardAt (t + 2) b ∈ U) : False := by
  obtain ⟨x, hx⟩ := hU.exists_privateSquare h₁
  rw [isPrivateSquare_iff_unique] at hx
  rcases mem_cardAt.mp hx.2.1 with ⟨hx₁ | hx₁, hx₂⟩
  · have heq := cardAt_eq_cardAt_iff.mp (hx.2.2 _ h₀ (mem_cardAt.mpr ⟨Or.inr hx₁, hx₂⟩))
    omega
  · have heq := cardAt_eq_cardAt_iff.mp (hx.2.2 _ h₂ (mem_cardAt.mpr ⟨Or.inl (by omega), hx₂⟩))
    omega

/-- No three consecutive side-card positions along the same side of `G_m` can all be selected in
an irredundant cover. -/
theorem not_three_consecutive_sideCards {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) (s : GridSide) (t : ℤ) :
    ¬ (sideCard m s t ∈ U ∧ sideCard m s (t + 1) ∈ U ∧ sideCard m s (t + 2) ∈ U) := by
  rintro ⟨h₀, h₁, h₂⟩
  cases s <;> simp only [sideCard_top, sideCard_bottom, sideCard_left, sideCard_right] at h₀ h₁ h₂
  · exact not_three_horiz_cards hU 1 t h₀ h₁ h₂
  · exact not_three_horiz_cards hU ((m : ℤ) - 1) t h₀ h₁ h₂
  · exact not_three_vert_cards hU t 1 h₀ h₁ h₂
  · exact not_three_vert_cards hU t ((m : ℤ) - 1) h₀ h₁ h₂

/-- Exact equality `⌊2 m / 3⌋ = 2 m / 3` between rational floor and natural-number division. -/
theorem floor_two_mul_div_three_eq (m : ℕ) :
    Int.floor ((2 * (m : ℚ)) / 3) = ((2 * m / 3 : ℕ) : ℤ) := by
  have hcast : (2 * (m : ℚ)) / 3 = (((2 * m : ℕ) : ℚ) / (3 : ℕ)) := by push_cast; ring
  rw [hcast, Rat.floor_natCast_div_natCast]
  omega

/-- For every natural number `m`, `⌈2 (m - 1) / 3⌉ = ⌊2 m / 3⌋`. -/
theorem ceil_two_mul_sub_one_div_three_eq_floor (m : ℕ) :
    Int.ceil ((2 * ((m : ℚ) - 1)) / 3) = Int.floor ((2 * (m : ℚ)) / 3) := by
  have h₁ : (2 * ((m : ℚ) - 1)) / 3 = ((2 * (m : ℤ) - 2 : ℤ) : ℚ) / (3 : ℕ) := by
    push_cast; ring
  rw [h₁, Rat.ceil_intCast_div_natCast, floor_two_mul_div_three_eq]
  omega

private theorem card_le_of_no_three_consecutive :
    ∀ (n : ℕ) {T : Finset ℤ}, T ⊆ Icc (1 : ℤ) (n : ℤ) →
      (∀ t : ℤ, ¬ (t ∈ T ∧ t + 1 ∈ T ∧ t + 2 ∈ T)) → T.card ≤ (2 * n + 2) / 3
  | 0, T, hT, _ => by
      have hempty : T = ∅ := subset_empty.mp (hT.trans (by simp))
      simp [hempty]
  | 1, T, hT, _ =>
      (card_le_card (t := {(1 : ℤ)}) fun x hx ↦ by
        have := mem_Icc.mp (hT hx); rw [mem_singleton]; omega).trans (by simp)
  | 2, T, hT, _ =>
      (card_le_card (t := {(1 : ℤ), 2}) fun x hx ↦ by
        have := mem_Icc.mp (hT hx); simp only [mem_insert, mem_singleton]; omega).trans
        (card_pair_le_two _ _)
  | n + 3, T, hT, hno => by
      let T₁ := T.filter fun x ↦ x ≤ (n : ℤ)
      let T₂ := T.filter fun x ↦ (n : ℤ) + 1 ≤ x
      have hunion : T₁ ∪ T₂ = T := by
        ext x; simp only [T₁, T₂, mem_union, mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
          if hle : x ≤ (n : ℤ) then Or.inl ⟨hx, hle⟩ else Or.inr ⟨hx, by omega⟩⟩
      have hT₁_sub : T₁ ⊆ Icc (1 : ℤ) (n : ℤ) := fun x hx ↦ by
        rw [mem_filter] at hx; have := mem_Icc.mp (hT hx.1); rw [mem_Icc]; omega
      have hT₁_no : ∀ t : ℤ, ¬ (t ∈ T₁ ∧ t + 1 ∈ T₁ ∧ t + 2 ∈ T₁) := fun t ⟨h₀, h₁, h₂⟩ ↦
        hno t ⟨(mem_filter.mp h₀).1, (mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩
      have hcard₁ := card_le_of_no_three_consecutive n hT₁_sub hT₁_no
      have hpair (w u v : ℤ) (hw : w ∉ T)
          (huv : ∀ x : ℤ, (n : ℤ) + 1 ≤ x → x ≤ ((n + 3 : ℕ) : ℤ) → x ≠ w → x = u ∨ x = v) :
          T₂.card ≤ 2 :=
        (card_le_card (t := {u, v}) fun x hx ↦ by
          rw [mem_filter] at hx
          simpa using huv x hx.2 (mem_Icc.mp (hT hx.1)).2 (fun h ↦ hw (h ▸ hx.1))).trans
          (card_pair_le_two u v)
      have hcard₂ : T₂.card ≤ 2 := by
        have hn3 := hno ((n : ℤ) + 1)
        have hcases : (n : ℤ) + 1 ∉ T ∨ (n : ℤ) + 2 ∉ T ∨ (n : ℤ) + 3 ∉ T := by tauto
        rcases hcases with h₁ | h₂ | h₃
        · exact hpair ((n : ℤ) + 1) ((n : ℤ) + 2) ((n : ℤ) + 3) h₁ (by omega)
        · exact hpair ((n : ℤ) + 2) ((n : ℤ) + 1) ((n : ℤ) + 3) h₂ (by omega)
        · exact hpair ((n : ℤ) + 3) ((n : ℤ) + 1) ((n : ℤ) + 2) h₃ (by omega)
      have hle : T.card ≤ T₁.card + T₂.card := hunion ▸ card_union_le T₁ T₂
      omega

private def sideSelectedCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ))) (s : GridSide) :
    Finset (Finset (ℤ × ℤ)) :=
  ((Icc (1 : ℤ) ((m : ℤ) - 1)).filter fun t ↦ sideCard m s t ∈ U).image (sideCard m s)

private theorem card_sideSelectedCards_le {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) (s : GridSide) :
    (sideSelectedCards m U s).card ≤ 2 * m / 3 := by
  rw [sideSelectedCards, card_image_of_injective _ (sideCard_injective m s)]
  have hsub : ((Icc (1 : ℤ) ((m : ℤ) - 1)).filter fun t ↦ sideCard m s t ∈ U) ⊆
      Icc (1 : ℤ) ((m - 1 : ℕ) : ℤ) := fun t ht ↦ by
    rw [mem_filter, mem_Icc] at ht; rw [mem_Icc]; omega
  have hno : ∀ t : ℤ,
      ¬ (t ∈ (Icc (1 : ℤ) ((m : ℤ) - 1)).filter (fun t ↦ sideCard m s t ∈ U) ∧
        t + 1 ∈ (Icc (1 : ℤ) ((m : ℤ) - 1)).filter (fun t ↦ sideCard m s t ∈ U) ∧
        t + 2 ∈ (Icc (1 : ℤ) ((m : ℤ) - 1)).filter (fun t ↦ sideCard m s t ∈ U)) :=
    fun t ⟨h₀, h₁, h₂⟩ ↦ not_three_consecutive_sideCards hU s t
      ⟨(mem_filter.mp h₀).2, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
  have hcard := card_le_of_no_three_consecutive (m - 1) hsub hno
  omega

private theorem mem_sideSelectedCards_iff {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    {s : GridSide} {a b : ℤ} (ha : 1 ≤ a ∧ a ≤ (m : ℤ) - 1) (hb : 1 ≤ b ∧ b ≤ (m : ℤ) - 1) :
    cardAt a b ∈ sideSelectedCards m U s ↔
      cardAt a b ∈ U ∧
        match s with
        | .top => a = 1
        | .bottom => a = (m : ℤ) - 1
        | .left => b = 1
        | .right => b = (m : ℤ) - 1 := by
  cases s <;> simp only [sideSelectedCards, mem_image, sideCard_top, sideCard_bottom,
    sideCard_left, sideCard_right, mem_filter, mem_Icc, cardAt_eq_cardAt_iff]
  · exact ⟨fun ⟨t, ⟨_, hU'⟩, h₁, h₂⟩ ↦ ⟨by rwa [← h₁, ← h₂], h₁.symm⟩,
      fun ⟨hU', h₁⟩ ↦ ⟨b, ⟨hb, h₁ ▸ hU'⟩, h₁.symm, rfl⟩⟩
  · exact ⟨fun ⟨t, ⟨_, hU'⟩, h₁, h₂⟩ ↦ ⟨by rwa [← h₁, ← h₂], h₁.symm⟩,
      fun ⟨hU', h₁⟩ ↦ ⟨b, ⟨hb, h₁ ▸ hU'⟩, h₁.symm, rfl⟩⟩
  · exact ⟨fun ⟨t, ⟨_, hU'⟩, h₁, h₂⟩ ↦ ⟨by rwa [← h₁, ← h₂], h₂.symm⟩,
      fun ⟨hU', h₂⟩ ↦ ⟨a, ⟨ha, h₂ ▸ hU'⟩, rfl, h₂.symm⟩⟩
  · exact ⟨fun ⟨t, ⟨_, hU'⟩, h₁, h₂⟩ ↦ ⟨by rwa [← h₁, ← h₂], h₂.symm⟩,
      fun ⟨hU', h₂⟩ ↦ ⟨a, ⟨ha, h₂ ▸ hU'⟩, rfl, h₂.symm⟩⟩

private theorem sideSelectedCards_subset_boundaryCards (m : ℕ) (U : Finset (Finset (ℤ × ℤ)))
    (s : GridSide) : sideSelectedCards m U s ⊆ boundaryCards m U := fun C hC ↦ by
  rw [sideSelectedCards, mem_image] at hC
  rcases hC with ⟨t, ht, rfl⟩
  rw [mem_filter, mem_Icc] at ht
  refine mem_boundaryCards.mpr ⟨ht.2, ?_⟩
  cases s <;> · simp; omega

private def cardSideOverlapCount (m : ℕ) (U : Finset (Finset (ℤ × ℤ)))
    (C : Finset (ℤ × ℤ)) : ℕ :=
  (if C ∈ sideSelectedCards m U .top then 1 else 0) +
    (if C ∈ sideSelectedCards m U .bottom then 1 else 0) +
    (if C ∈ sideSelectedCards m U .left then 1 else 0) +
    (if C ∈ sideSelectedCards m U .right then 1 else 0)

private theorem sum_card_sideSelectedCards_eq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    (sideSelectedCards m U .top).card + (sideSelectedCards m U .bottom).card +
        (sideSelectedCards m U .left).card + (sideSelectedCards m U .right).card =
      8 + nonCornerBoundaryCount m U := by
  have hfilter (s : GridSide) : (sideSelectedCards m U s).card =
      ∑ C ∈ boundaryCards m U, if C ∈ sideSelectedCards m U s then 1 else 0 := by
    rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter,
      inter_eq_right.mpr (sideSelectedCards_subset_boundaryCards m U s)]
  rw [hfilter .top, hfilter .bottom, hfilter .left, hfilter .right]
  have hsum : (∑ C ∈ boundaryCards m U, if C ∈ sideSelectedCards m U .top then 1 else 0) +
        (∑ C ∈ boundaryCards m U, if C ∈ sideSelectedCards m U .bottom then 1 else 0) +
        (∑ C ∈ boundaryCards m U, if C ∈ sideSelectedCards m U .left then 1 else 0) +
        (∑ C ∈ boundaryCards m U, if C ∈ sideSelectedCards m U .right then 1 else 0) =
      ∑ C ∈ boundaryCards m U, cardSideOverlapCount m U C := by
    simp only [cardSideOverlapCount, sum_add_distrib]
  rw [hsum, ← cornerCards_union_nonCornerBoundaryCards hm hU,
    sum_union (disjoint_cornerCards_nonCornerBoundaryCards m U)]
  have hcorner : ∀ C ∈ cornerCards m, cardSideOverlapCount m U C = 2 := fun C hC ↦ by
    have hCU := cornerCards_subset_of_isIrredundantCover hm hU hC
    have h1 : (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (m : ℤ) - 1 := by omega
    have hm1 : (1 : ℤ) ≤ (m : ℤ) - 1 ∧ (m : ℤ) - 1 ≤ (m : ℤ) - 1 := by omega
    rcases mem_cornerCards.mp hC with rfl | rfl | rfl | rfl
    · simp only [cardSideOverlapCount, mem_sideSelectedCards_iff h1 h1, hCU, true_and]
      split_ifs <;> omega
    · simp only [cardSideOverlapCount, mem_sideSelectedCards_iff h1 hm1, hCU, true_and]
      split_ifs <;> omega
    · simp only [cardSideOverlapCount, mem_sideSelectedCards_iff hm1 h1, hCU, true_and]
      split_ifs <;> omega
    · simp only [cardSideOverlapCount, mem_sideSelectedCards_iff hm1 hm1, hCU, true_and]
      split_ifs <;> omega
  have hnoncorner : ∀ C ∈ nonCornerBoundaryCards m U, cardSideOverlapCount m U C = 1 := by
    intro C hC
    rw [mem_nonCornerBoundaryCards] at hC
    rcases mem_allCards.mp (hU.subset_allCards hC.1) with ⟨a, b, ha, hb, rfl⟩
    have hbd := (isBoundaryCard_cardAt_iff.mp hC.2.1).2
    have hnc := hC.2.2
    rw [mem_cornerCards] at hnc
    simp only [cardAt_eq_cardAt_iff] at hnc
    simp only [cardSideOverlapCount, mem_sideSelectedCards_iff ha hb, hC.1, true_and]
    split_ifs <;> omega
  rw [sum_const_nat hcorner, card_cornerCards hm, sum_const_nat hnoncorner, mul_one,
    ← nonCornerBoundaryCount_def]

/-- Natural-number upper bound `N_e ≤ 4 (2 m / 3) - 8` on selected non-corner boundary cards. -/
theorem nonCornerBoundaryCount_le_nat {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    nonCornerBoundaryCount m U ≤ 4 * (2 * m / 3) - 8 := by
  have heq := sum_card_sideSelectedCards_eq hm hU
  have htop := card_sideSelectedCards_le hm hU .top
  have hbot := card_sideSelectedCards_le hm hU .bottom
  have hleft := card_sideSelectedCards_le hm hU .left
  have hright := card_sideSelectedCards_le hm hU .right
  omega

/-- Upper bound `N_e ≤ 4 ⌊2 m / 3⌋ - 8` on the number of selected non-corner boundary cards for
every irredundant cover of `G_m` with `m ≥ 3`. -/
theorem nonCornerBoundaryCount_le {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    (nonCornerBoundaryCount m U : ℤ) ≤ 4 * Int.floor ((2 * (m : ℚ)) / 3) - 8 := by
  rw [floor_two_mul_div_three_eq]
  have h := nonCornerBoundaryCount_le_nat hm hU
  omega

/-! ### Boundary surplus, interior area equation, and boundary-cancellation identity -/

private theorem card_cornerCard_inter_boundaryGrid {m : ℕ} (hm : 3 ≤ m)
    {C : Finset (ℤ × ℤ)} (hC : C ∈ cornerCards m) :
    (C ∩ boundaryGrid m).card = 3 := by
  have htri (S : Finset (ℤ × ℤ)) (p q r : ℤ × ℤ) (heq : S = {p, q, r})
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : S.card = 3 := by
    rw [heq, card_insert_of_notMem (by simp [hpq, hpr]), card_insert_of_notMem (by simp [hqr]),
      card_singleton]
  rcases mem_cornerCards.mp hC with rfl | rfl | rfl | rfl
  · refine htri _ (1, 1) (2, 1) (1, 2) ?_ (by decide) (by decide) (by decide)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htri _ (1, (m : ℤ) - 1) (1, (m : ℤ)) (2, (m : ℤ)) ?_ (by simp) (by simp) (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htri _ ((m : ℤ) - 1, 1) ((m : ℤ), 1) ((m : ℤ), 2) ?_ (by simp) (by simp) (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htri _ ((m : ℤ) - 1, (m : ℤ)) ((m : ℤ), (m : ℤ) - 1) ((m : ℤ), (m : ℤ)) ?_
      (by simp) (by simp) (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega

private theorem card_nonCornerBoundaryCard_inter_boundaryGrid {m : ℕ}
    {U : Finset (Finset (ℤ × ℤ))} (hm : 3 ≤ m) (hU : U ⊆ allCards m)
    {C : Finset (ℤ × ℤ)} (hC : C ∈ nonCornerBoundaryCards m U) :
    (C ∩ boundaryGrid m).card = 2 := by
  have htwo (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) (heq : S = {p, q}) (hpq : p ≠ q) : S.card = 2 := by
    rw [heq, card_insert_of_notMem (by simp [hpq]), card_singleton]
  rw [mem_nonCornerBoundaryCards] at hC
  rcases mem_allCards.mp (hU hC.1) with ⟨a, b, ha, hb, rfl⟩
  have hbd := (isBoundaryCard_cardAt_iff.mp hC.2.1).2
  have hnc := hC.2.2
  rw [mem_cornerCards] at hnc
  simp only [cardAt_eq_cardAt_iff] at hnc
  rcases hbd with (rfl | rfl) | (rfl | rfl)
  · refine htwo _ (1, b) (1, b + 1) ?_ (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htwo _ ((m : ℤ), b) ((m : ℤ), b + 1) ?_ (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htwo _ (a, 1) (a + 1, 1) ?_ (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega
  · refine htwo _ (a, (m : ℤ)) (a + 1, (m : ℤ)) ?_ (by simp)
    ext ⟨x, y⟩; simp only [mem_inter, mem_cardAt, mem_boundaryGrid, mem_grid, mem_insert,
      mem_singleton, Prod.mk.injEq]; omega

/-- Exact count `s_{1,b} = 8 m - 20 - 2 N_e` of boundary private squares in an irredundant cover
of `G_m` for `m ≥ 3`. -/
theorem boundaryMultCount_one_eq {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    (boundaryMultCount m U 1 : ℤ) = 8 * (m : ℤ) - 20 - 2 * (nonCornerBoundaryCount m U : ℤ) := by
  have hb3 : (multClass m U 3 ∩ boundaryGrid m).card = 0 :=
    card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_interiorGrid.mp (multClass_three_subset_interiorGrid hU.subset_allCards
        (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have hb4 : (multClass m U 4 ∩ boundaryGrid m).card = 0 :=
    card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_interiorGrid.mp (multClass_four_subset_interiorGrid hU.subset_allCards
        (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have hpart := card_eq_sum_multClass_inter hU (boundaryGrid_subset_grid m)
  rw [hb3, hb4, add_zero, add_zero, ← boundaryMultCount_def, ← boundaryMultCount_def,
    card_boundaryGrid (by omega : 2 ≤ m)] at hpart
  have hw := sum_coverMult_eq_weighted_inter hU (boundaryGrid_subset_grid m)
  rw [hb3, hb4, mul_zero, mul_zero, add_zero, add_zero, ← boundaryMultCount_def,
    ← boundaryMultCount_def] at hw
  have hinc := sum_coverMult_eq_sum_card_inter U (boundaryGrid m)
  conv_rhs at hinc => rw [← boundaryCards_union_interiorCards hU.subset_allCards]
  rw [sum_union (disjoint_boundaryCards_interiorCards m U),
    ← cornerCards_union_nonCornerBoundaryCards hm hU,
    sum_union (disjoint_cornerCards_nonCornerBoundaryCards m U)] at hinc
  have hint0 : ∀ C ∈ interiorCards m U, (C ∩ boundaryGrid m).card = 0 := fun C hC ↦ by
    rw [mem_interiorCards] at hC
    exact card_eq_zero.mpr <| not_nonempty_iff_eq_empty.mp fun hne ↦
      hC.2.2 ((isBoundaryCard_iff_inter_boundaryGrid_nonempty hC.2.1).mpr hne)
  rw [sum_const_nat (fun C hC ↦ card_cornerCard_inter_boundaryGrid hm hC), card_cornerCards hm,
    sum_const_nat
      (fun C hC ↦ card_nonCornerBoundaryCard_inter_boundaryGrid hm hU.subset_allCards hC),
    mul_comm _ 2, ← nonCornerBoundaryCount_def, sum_const_nat hint0, mul_zero, add_zero] at hinc
  have heq : boundaryMultCount m U 1 + 2 * boundaryMultCount m U 2 =
      12 + 2 * nonCornerBoundaryCount m U := hw.symm.trans hinc
  omega

/-- The interior private-square surplus `E = s_{1,int} - N_{int}` is nonnegative. -/
theorem interiorSurplus_nonneg {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover m U) : 0 ≤ interiorSurplus m U := by
  rw [interiorSurplus_def]
  have hle : interiorCardCount m U ≤ interiorMultCount m U 1 := by
    rw [interiorCardCount_def, interiorMultCount_def]
    have hVU : interiorCards m U ⊆ U := by rw [interiorCards_def]; exact filter_subset _ _
    refine card_le_card_of_private_inter hVU inter_subset_left fun C hC ↦ ?_
    rw [mem_interiorCards] at hC
    obtain ⟨x, hx⟩ := hU.exists_privateSquare hC.1
    rw [isPrivateSquare_iff] at hx
    have hxi := subset_interiorGrid_of_not_isBoundaryCard hC.2.1 hC.2.2 hx.2.1
    exact ⟨x, mem_inter.mpr ⟨hx.2.1,
      mem_inter.mpr ⟨mem_multClass.mpr ⟨interiorGrid_subset_grid m hxi, hx.2.2⟩, hxi⟩⟩⟩
  omega

private theorem multCount_eq_boundary_add_interior (m : ℕ) (U : Finset (Finset (ℤ × ℤ)))
    (j : ℕ) :
    multCount m U j = boundaryMultCount m U j + interiorMultCount m U j := by
  rw [multCount_def, boundaryMultCount_def, interiorMultCount_def]
  have hd : Disjoint (multClass m U j ∩ boundaryGrid m) (multClass m U j ∩ interiorGrid m) :=
    (disjoint_boundaryGrid_interiorGrid m).mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint hd, ← inter_union_distrib_left,
    boundaryGrid_union_interiorGrid, multClass_inter_grid]

/-- Decomposition `p_U = 8 m - 24 - 3 N_e + E` of the global private-square surplus into boundary
and interior contributions. -/
theorem privateSurplus_eq_boundary_cancellation {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    privateSurplus m U =
      8 * (m : ℤ) - 24 - 3 * (nonCornerBoundaryCount m U : ℤ) + interiorSurplus m U := by
  rw [privateSurplus_def, interiorSurplus_def]
  have hs1 := multCount_eq_boundary_add_interior m U 1
  have hcard := card_eq_four_add_nonCornerBoundaryCount_add_interiorCardCount hm hU
  have hpb := boundaryMultCount_one_eq hm hU
  omega

/-- First general card-counting relation substituting the boundary private-square surplus into the
defect identity. -/
theorem five_mul_card_eq_first_general {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    5 * (U.card : ℤ) =
      2 * (m : ℤ) ^ 2 - 8 * (m : ℤ) + 24 + 3 * (nonCornerBoundaryCount m U : ℤ) -
        interiorSurplus m U + (multCount m U 3 : ℤ) + 2 * (multCount m U 4 : ℤ) := by
  have hdef := (five_mul_card_eq_two_mul_sq_sub_coverDefect (by omega : 2 ≤ m) hU).1
  rw [coverDefect_def, privateSurplus_eq_boundary_cancellation hm hU] at hdef
  linarith

/-- Second general card-counting relation obtained by partitioning the `(m - 2) × (m - 2)`
interior grid according to covering multiplicity. -/
theorem card_eq_second_general {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    (U.card : ℤ) =
      (m : ℤ) ^ 2 - 4 * (m : ℤ) + 8 + (nonCornerBoundaryCount m U : ℤ) -
        interiorSurplus m U - (interiorMultCount m U 2 : ℤ) -
        (multCount m U 3 : ℤ) - (multCount m U 4 : ℤ) := by
  have hpart := card_eq_sum_multClass_inter hU (interiorGrid_subset_grid m)
  rw [inter_eq_left.mpr (multClass_three_subset_interiorGrid hU.subset_allCards),
    inter_eq_left.mpr (multClass_four_subset_interiorGrid hU.subset_allCards),
    ← interiorMultCount_def, ← interiorMultCount_def, ← multCount_def, ← multCount_def,
    card_interiorGrid] at hpart
  have hpartZ : (interiorMultCount m U 1 : ℤ) + (interiorMultCount m U 2 : ℤ) +
      (multCount m U 3 : ℤ) + (multCount m U 4 : ℤ) = (((m - 2) ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hpart
  have hsq : (((m - 2) ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - 4 * (m : ℤ) + 4 := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast; ring
  rw [hsq] at hpartZ
  have hcardZ : (U.card : ℤ) =
      4 + (nonCornerBoundaryCount m U : ℤ) + (interiorCardCount m U : ℤ) := by
    exact_mod_cast card_eq_four_add_nonCornerBoundaryCount_add_interiorCardCount hm hU
  have hE := interiorSurplus_def m U
  linarith

/-- Boundary-cancellation identity eliminating triple-covered squares:
`6 |U| = 3 m^2 - 12 m + 32 + 4 N_e - 2 E - s_{2,int} + s_4` for every irredundant cover of `G_m`
with `m ≥ 3`. -/
theorem six_mul_card_eq_boundary_cancellation {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hm : 3 ≤ m) (hU : IsIrredundantCover m U) :
    6 * (U.card : ℤ) =
      3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 32 + 4 * (nonCornerBoundaryCount m U : ℤ) -
        2 * interiorSurplus m U - (interiorMultCount m U 2 : ℤ) + (multCount m U 4 : ℤ) := by
  have h₁ := five_mul_card_eq_first_general hm hU
  have h₂ := card_eq_second_general hm hU
  linarith

/-- Specialization of the boundary-cancellation identity to the `10 × 10` grid:
`6 |U| = 212 + 4 N_e - 2 E - s_{2,int} + s_4`. -/
theorem six_mul_card_eq_212_boundary_cancellation {U : Finset (Finset (ℤ × ℤ))}
    (hU : IsIrredundantCover 10 U) :
    6 * (U.card : ℤ) =
      212 + 4 * (nonCornerBoundaryCount 10 U : ℤ) - 2 * interiorSurplus 10 U -
        (interiorMultCount 10 U 2 : ℤ) + (multCount 10 U 4 : ℤ) := by
  have h := six_mul_card_eq_boundary_cancellation (by decide : 3 ≤ 10) hU
  push_cast at h
  linarith

end Papers.arxiv_2609_10063
