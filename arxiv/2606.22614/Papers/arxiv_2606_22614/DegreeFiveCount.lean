module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.DegreeFiveLinearFamilies
public import Papers.arxiv_2606_22614.DegreeFiveTwoEdgeFamilies
public import Papers.arxiv_2606_22614.LowDegrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-5 Vertex Count on the $m \times n$ Miura-Ori Flip Graph

Formalization of the degree-$5$ split (Equation (2)), the vanishing interior--interior
cone-pair sum (`N_II = 0`), the total $(2, 3)$ cone-pair enumeration
$T = \frac{1}{3}(m^3 + n^3 + 3m^2 + 3n^2 + 72mn - 190m - 190n + 384)$, and the full degree-$5$
vertex count theorem (Theorem 3.12) on both `Combinatorics.Grid.heightFlipGraph` and
`OrigamiFlatFold.miuraOrigamiFlipGraph` for $m, n \ge 4$.

## Main declarations

- **Degree-5 split (Equation (2))**:
  `Papers.«arxiv-2606.22614».card_degree_five_split`.
- **Interior--interior vanishing & total $(2, 3)$ count**:
  `Papers.«arxiv-2606.22614».sum_conePair3_ii`,
  `Papers.«arxiv-2606.22614».three_mul_card_twoMinKMaxSet_three`,
  `Papers.«arxiv-2606.22614».card_twoMinKMaxSet_three_eq`.
- **Degree-5 count theorems (Theorem 3.12)**:
  `Papers.«arxiv-2606.22614».three_mul_card_degree_five_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».card_degree_five_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».three_mul_card_degree_five_heightFlipGraph_int`,
  `Papers.«arxiv-2606.22614».three_mul_card_degree_five_miuraOrigamiFlipGraph`,
  `Papers.«arxiv-2606.22614».card_degree_five_miuraOrigamiFlipGraph`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3,
  Equation (2), Theorem 3.12).
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid OrigamiFlatFold

section DegreeFiveSplit

private lemma coneKappa_eq_four_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    coneKappa q = 4 ↔ IsInteriorCell q := by
  rw [coneKappa_eq hm hn q, isInteriorCell_iff_not_isBoundaryCell, ← mem_boundaryCells_iff,
    boundaryCells_eq_union, Finset.mem_union, mem_cornerCells_iff, mem_nonCornerEdgeCells_iff]
  by_cases hc : IsCornerCell q <;> by_cases he : IsNonCornerEdgeCell q <;>
    simp only [hc, he, ↓reduceIte] <;> decide

/-- **Degree-5 extremum split (Equation (2))**: for $m, n \ge 2$, the degree-$5$
vertices of `Combinatorics.Grid.heightFlipGraph` $m$ $n$ partition into $(1, 4)$ interior
anti-cones, $(4, 1)$ interior cones, $(2, 3)$ height functions, and their $(3, 2)$ negations,
yielding `# {deg 5} = 2 * (m - 2) * (n - 2) + 2 * T`. -/
theorem card_degree_five_split {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 5).card =
      2 * (m - 2) * (n - 2) + 2 * (twoMinKMaxSet m n 3).card := by
  let S14 : Finset (RectGridHeightFn m n) := (interiorCells m n).image antiConeHeightFn
  let S41 : Finset (RectGridHeightFn m n) := (interiorCells m n).image coneHeightFn
  let S23 : Finset (RectGridHeightFn m n) := twoMinKMaxSet m n 3
  let S32 : Finset (RectGridHeightFn m n) := (twoMinKMaxSet m n 3).image Neg.neg
  have hmul : 3 ≤ m * n := by nlinarith
  have h14 : ∀ h ∈ S14, (strictLocalMinSet h).card = 1 ∧ (strictLocalMaxSet h).card = 4 := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    rw [mem_interiorCells_iff] at hp
    refine ⟨by rw [strictLocalMinSet_antiConeHeightFn, Finset.card_singleton], ?_⟩
    rw [strictLocalMaxSet_antiConeHeightFn, ← coneKappa_def]
    exact (coneKappa_eq_four_iff hm hn p).mpr hp
  have h41 : ∀ h ∈ S41, (strictLocalMinSet h).card = 4 ∧ (strictLocalMaxSet h).card = 1 := by
    intro h hh
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
    rw [mem_interiorCells_iff] at hq
    refine ⟨?_, by rw [strictLocalMaxSet_coneHeightFn, Finset.card_singleton]⟩
    rw [← coneKappa_def]
    exact (coneKappa_eq_four_iff hm hn q).mpr hq
  have h23 : ∀ h ∈ S23, (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 3 :=
    fun _ hh ↦ mem_twoMinKMaxSet_iff.mp hh
  have h32 : ∀ h ∈ S32, (strictLocalMinSet h).card = 3 ∧ (strictLocalMaxSet h).card = 2 := by
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hg2, hg3⟩ := mem_twoMinKMaxSet_iff.mp hg
    rw [strictLocalMinSet_neg, strictLocalMaxSet_neg]
    exact ⟨hg3, hg2⟩
  have hpart :
      (Finset.univ.filter fun h : RectGridHeightFn m n ↦ (heightFlipGraph m n).degree h = 5) =
        S14 ∪ S41 ∪ S23 ∪ S32 := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
      card_strictLocalExtremaSet_eq (by omega)]
    constructor
    · intro hdeg
      have hmax1 := one_le_card_strictLocalMaxSet (by omega) (by omega) h
      have hmin1 := one_le_card_strictLocalMinSet (by omega) (by omega) h
      have hsplit :
          ((strictLocalMinSet h).card = 1 ∧ (strictLocalMaxSet h).card = 4) ∨
            ((strictLocalMinSet h).card = 4 ∧ (strictLocalMaxSet h).card = 1) ∨
            ((strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 3) ∨
            ((strictLocalMinSet h).card = 3 ∧ (strictLocalMaxSet h).card = 2) := by omega
      rcases hsplit with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmin
        have hanti := eq_antiConeHeightFn_of_unique_min hp
        have hk : coneKappa p = 4 := by
          rw [coneKappa_def, ← strictLocalMaxSet_antiConeHeightFn, ← hanti, hmax]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr
          ⟨p, mem_interiorCells_iff.mpr ((coneKappa_eq_four_iff hm hn p).mp hk), hanti.symm⟩)))
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hmax
        have hcone := eq_coneHeightFn_of_unique_max hq
        have hk : coneKappa q = 4 := by rw [coneKappa_def, ← hcone, hmin]
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨q, mem_interiorCells_iff.mpr ((coneKappa_eq_four_iff hm hn q).mp hk), hcone.symm⟩)))
      · exact Or.inl (Or.inr (mem_twoMinKMaxSet_iff.mpr ⟨hmin, hmax⟩))
      · refine Or.inr (Finset.mem_image.mpr ⟨-h, ?_, by ext v; simp⟩)
        rw [mem_twoMinKMaxSet_iff, strictLocalMinSet_neg, strictLocalMaxSet_neg]
        exact ⟨hmax, hmin⟩
    · rintro (((hh | hh) | hh) | hh)
      · have := h14 h hh; omega
      · have := h41 h hh; omega
      · have := h23 h hh; omega
      · have := h32 h hh; omega
  have hd1 : Disjoint S14 S41 := Finset.disjoint_left.mpr fun h ha hb ↦ by
    have := h14 h ha; have := h41 h hb; omega
  have hd2 : Disjoint (S14 ∪ S41) S23 := Finset.disjoint_left.mpr fun h ha hb ↦ by
    have := h23 h hb
    rcases Finset.mem_union.mp ha with ha' | ha' <;>
      [have := h14 h ha'; have := h41 h ha'] <;> omega
  have hd3 : Disjoint (S14 ∪ S41 ∪ S23) S32 := Finset.disjoint_left.mpr fun h ha hb ↦ by
    have := h32 h hb
    rcases Finset.mem_union.mp ha with ha' | ha'
    · rcases Finset.mem_union.mp ha' with ha'' | ha'' <;>
        [have := h14 h ha''; have := h41 h ha''] <;> omega
    · have := h23 h ha'; omega
  have hneg_inj : Function.Injective (Neg.neg : RectGridHeightFn m n → RectGridHeightFn m n) :=
    fun a b hab ↦ by
      ext v
      have := congrArg (fun f : RectGridHeightFn m n ↦ f v) hab
      simp only [RectGridHeightFn.neg_apply, neg_inj] at this
      exact this
  rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ antiConeHeightFn_injective,
    Finset.card_image_of_injective _ coneHeightFn_injective,
    Finset.card_image_of_injective _ hneg_inj, card_interiorCells hm hn]
  dsimp only [S23]
  ring

end DegreeFiveSplit

section DegreeFiveCountTheorems

/-- Interior--interior pairs never produce $3$ strict local maxima (all $4$ corners are maxima). -/
theorem sum_conePair3_ii (m n : ℕ) :
    ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ interiorCells m n ∧ p.2 ∈ interiorCells m n),
      admissibleConePairKCount 3 p.1 p.2 = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interiorCells_iff] at hp
  refine admissibleConePairKCount_eq_zero_of_forall 3 rfl fun s _ _ hcard ↦ ?_
  have h4 := (cornerCells_subset_strictLocalMaxSet_of_interior hp.2.1 hp.2.2
    (2 * (s : ℤ) - (rectGridDist p.1 p.2 : ℤ))).2
  omega

private lemma sum_lex_union {m n : ℕ} {A B : Finset (Fin m × Fin n)} (hdisj : Disjoint A B)
    (f : Fin m × Fin n → Fin m × Fin n → ℕ) (hf : ∀ u v, f u v = f v u) :
    (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B), f p.1 p.2) =
      (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A), f p.1 p.2) +
        (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B), f p.1 p.2) +
        ∑ a ∈ A, ∑ b ∈ B, f a b := by
  let SA := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A
  let SB := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B
  let SAB := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))
  have hdAB : Disjoint SA SB := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1
  have hd_cross : Disjoint (SA ∪ SB) SAB := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [SA, SB, SAB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, ha1, ha2⟩ | ⟨_, hb1, hb2⟩ <;> rcases h2.2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Finset.disjoint_left.mp hdisj ha2 h2'
    · exact Finset.disjoint_left.mp hdisj ha1 h1'
    · exact Finset.disjoint_left.mp hdisj h1' hb1
    · exact Finset.disjoint_left.mp hdisj h2' hb2
  rw [show (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B) = SA ∪ SB ∪ SAB from by
      ext ⟨u, v⟩; simp only [SA, SB, SAB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto,
    Finset.sum_union hd_cross, Finset.sum_union hdAB, sum_lexBetween hdisj f hf]

/-- Three times the number of $(2, 3)$ height functions on $G_{m,n}$ for $m, n \ge 4$:
$3T = m^3 + n^3 + 3(m^2 + n^2) + 72mn - 190(m + n) + 384$. -/
theorem three_mul_card_twoMinKMaxSet_three {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 * (twoMinKMaxSet m n 3).card =
      m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 72 * m * n + 384 - 190 * (m + n) := by
  have hcomm := fun u v : Fin m × Fin n ↦ admissibleConePairKCount_comm 3 u v
  rw [card_twoMinKMax_eq_sum]
  rw [show (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2) =
      Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ boundaryCells m n ∪ interiorCells m n ∧
          p.2 ∈ boundaryCells m n ∪ interiorCells m n from by
    simp only [boundaryCells_union_interiorCells, Finset.mem_univ, and_self, and_true]]
  rw [sum_lex_union (disjoint_boundaryCells_interiorCells m n) _ hcomm,
    boundaryCells_eq_union m n,
    sum_lex_union (disjoint_cornerCells_nonCornerEdgeCells m n) _ hcomm,
    Finset.sum_union (disjoint_cornerCells_nonCornerEdgeCells m n)]
  have hcc := sum_conePair3_cc hm hn
  have hci := sum_conePair3_ci hm hn
  have hei := sum_conePair3_ei_expanded hm hn
  have hce := sum_conePair3_ce hm hn
  have hii := sum_conePair3_ii m n
  have hee := sum_conePair3_ee hm hn
  have hge_ei : 20 * (m + n) ≤ 8 * m * n + 48 := by nlinarith
  have hge_ee : 142 * (m + n) ≤ m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 36 * m * n + 396 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  have hge_T : 190 * (m + n) ≤ m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 72 * m * n + 384 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  rw [hcc, hce, hii, hci, hei]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, hee]
  zify [hm, hn, hge_ei, hge_ee, hge_T, show 2 ≤ m by omega, show 2 ≤ n by omega,
    show 6 ≤ m + n by omega]
  ring

/-- Exact number of $(2, 3)$ height functions on $G_{m,n}$ for $m, n \ge 4$:
$T = \frac{1}{3}(m^3 + n^3 + 3(m^2 + n^2) + 72mn + 384 - 190(m + n))$. -/
theorem card_twoMinKMaxSet_three_eq {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (twoMinKMaxSet m n 3).card =
      (m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 72 * m * n + 384 - 190 * (m + n)) / 3 := by
  have h3 := three_mul_card_twoMinKMaxSet_three hm hn
  omega

/-- Three times the degree-$5$ count on `Combinatorics.Grid.heightFlipGraph` for $m, n \ge 4$:
$3 \cdot \#\{\deg 5\} = 2m^3 + 2n^3 + 6m^2 + 6n^2 + 150mn - 392(m + n) + 792$. -/
theorem three_mul_card_degree_five_heightFlipGraph {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 * (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 5).card =
      2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 - 392 * (m + n) := by
  rw [card_degree_five_split (by omega) (by omega), mul_add,
    show 3 * (2 * (twoMinKMaxSet m n 3).card) = 2 * (3 * (twoMinKMaxSet m n 3).card) by ring,
    three_mul_card_twoMinKMaxSet_three hm hn]
  have hge_T : 190 * (m + n) ≤ m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 72 * m * n + 384 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  have hge_deg5 : 392 * (m + n) ≤
      2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  zify [hm, hn, hge_T, hge_deg5, show 2 ≤ m by omega, show 2 ≤ n by omega]
  ring

/-- **Degree-5 count on `heightFlipGraph` (Theorem 3.12)**: for $m, n \ge 4$, the
number of degree-$5$ vertices in `Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals
$\frac{1}{3}(2m^3 + 2n^3 + 6m^2 + 6n^2 + 150mn - 392m - 392n + 792)$. -/
theorem card_degree_five_heightFlipGraph {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 5).card =
      (2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 -
        392 * (m + n)) / 3 := by
  have h3 := three_mul_card_degree_five_heightFlipGraph hm hn
  omega

/-- Integer-valued form of `three_mul_card_degree_five_heightFlipGraph` for $m, n \ge 4$. -/
theorem three_mul_card_degree_five_heightFlipGraph_int {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 * ((Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 5).card : ℤ) =
      2 * (m : ℤ) ^ 3 + 2 * (n : ℤ) ^ 3 + 6 * (m : ℤ) ^ 2 + 6 * (n : ℤ) ^ 2 +
        150 * (m : ℤ) * (n : ℤ) - 392 * (m : ℤ) - 392 * (n : ℤ) + 792 := by
  have hge_deg5 : 392 * (m + n) ≤
      2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  have h3 := congrArg (fun k : ℕ ↦ (k : ℤ)) (three_mul_card_degree_five_heightFlipGraph hm hn)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hge_deg5] at h3
  push_cast at h3
  linarith

/-- Three times the degree-$5$ count on `OrigamiFlatFold.miuraOrigamiFlipGraph` for
$m, n \ge 4$. -/
theorem three_mul_card_degree_five_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 * (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 5).card =
      2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 - 392 * (m + n) := by
  rw [card_filter_degree_miuraOrigamiFlipGraph_eq h1 h2 (Or.inl ⟨by omega, by omega⟩) 5]
  exact three_mul_card_degree_five_heightFlipGraph hm hn

/-- **Degree-5 Vertex Count (Theorem 3.12 on `miuraOrigamiFlipGraph`)**: for
$m, n \ge 4$ and any ordered abelian group `R` with $0 < \alpha_1 < \alpha_2$, the number of
degree-$5$ vertices of `OrigamiFlatFold.miuraOrigamiFlipGraph` $\alpha_1$ $\alpha_2$ $m$ $n$ equals
$\frac{1}{3}(2m^3 + 2n^3 + 6m^2 + 6n^2 + 150mn - 392m - 392n + 792)$. -/
theorem card_degree_five_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 5).card =
      (2 * m ^ 3 + 2 * n ^ 3 + 6 * m ^ 2 + 6 * n ^ 2 + 150 * m * n + 792 -
        392 * (m + n)) / 3 := by
  rw [card_filter_degree_miuraOrigamiFlipGraph_eq h1 h2 (Or.inl ⟨by omega, by omega⟩) 5]
  exact card_degree_five_heightFlipGraph hm hn

end DegreeFiveCountTheorems

end Papers.arxiv_2606_22614
