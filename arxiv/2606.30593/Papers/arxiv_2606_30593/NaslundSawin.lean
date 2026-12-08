module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "A Polynomial
   Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors",
   arXiv:2606.30593, https://arxiv.org/abs/2606.30593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30593.Prerequisites.Combinatorics.PolynomialMethod.Sunflower
public import PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Slice

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# The Naslund–Sawin Bound for `3`-Sunflower-Free Set Families

This module formalizes Sections 1 and 3 of Ahmadi and Norouzi (`arXiv:2606.30593`), giving a
self-contained account of the Naslund–Sawin polynomial-method bound on `3`-sunflower-free families
`ℱ ⊆ 2^[n]` via `Function.IsDiagonalTensor.sliceRank_eq_card` over `ℚ`, together with the
Stirling asymptotics for `n.choose (n / 3)`:

1. **The Naslund–Sawin `3`-tensor `sunflowerP`**:
   `sunflowerP X Y Z = ∏ i : Fin n, (2 - 1_{i ∈ X} - 1_{i ∈ Y} - 1_{i ∈ Z}) : ℚ`, together with
   its vanishing characterization (`sunflowerP_eq_zero_iff`, `sunflowerP_eq_zero_iff_inter`),
   nonvanishing on diagonal and nested pairs (`sunflowerP_self_ne_zero`,
   `sunflowerP_self_left_ne_zero`), and diagonality on every uniform slice `ℱ.slice r` of a
   `3`-sunflower-free family (`isDiagonalTensor_sunflowerP_slice`).
2. **Slice-rank upper bound and explicit Naslund–Sawin bounds**:
   expanding `sunflowerP` into monomials `a_I b_J c_K` of total degree at most `n` gives
   `sunflowerP_sliceRank_le`, yielding
   `(ℱ.slice r).card ≤ 3 * ∑ j ∈ range (n / 3 + 1), n.choose j`,
   the all-`n` bound `naslund_sawin_explicit_succ` with factor `3 * (n + 1)`, the `1 ≤ n` bound
   `naslund_sawin_explicit_of_pos` with factor `3 * n`, and the `n = 0` counterexample
   `naslund_sawin_formula_counterexample_zero`.
3. **Binomial tail and Stirling asymptotics**:
   elementary consecutive-ratio bounds `sum_choose_le_two_mul_choose` and Stirling's formula yield
   `choose_third_le_rpow_stirling`, `choose_third_ge_rpow_stirling`, `choose_third_isTheta`, and
   `naslund_sawin_asymptotic`: `ℱ.card ≤ C * n^(1/2) * (3 / 2^(2/3))^n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2606_30593

public section

open Finset PaperLib

/-! ### 1. The Naslund–Sawin 3-Tensor `sunflowerP` -/

/-- The Naslund–Sawin `3`-tensor on subsets of `Fin n`:
`P(X, Y, Z) = ∏ i : Fin n, (2 - 1_{i ∈ X} - 1_{i ∈ Y} - 1_{i ∈ Z})` over `ℚ`. -/
def sunflowerP {n : ℕ} (X Y Z : Finset (Fin n)) : ℚ :=
  ∏ i : Fin n,
    ((2 : ℚ) - (if i ∈ X then 1 else 0) - (if i ∈ Y then 1 else 0) -
      (if i ∈ Z then 1 else 0))

/-- Unapplied definitional equality for `sunflowerP`. -/
theorem sunflowerP_def {n : ℕ} :
    (sunflowerP : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℚ) = fun X Y Z ↦
      ∏ i : Fin n,
        ((2 : ℚ) - (if i ∈ X then 1 else 0) - (if i ∈ Y then 1 else 0) -
          (if i ∈ Z then 1 else 0)) := by
  rfl

/-- Product formula for `sunflowerP X Y Z`. -/
@[simp]
theorem sunflowerP_apply {n : ℕ} (X Y Z : Finset (Fin n)) :
    sunflowerP X Y Z =
      ∏ i : Fin n,
        ((2 : ℚ) - (if i ∈ X then 1 else 0) - (if i ∈ Y then 1 else 0) -
          (if i ∈ Z then 1 else 0)) := by
  rfl

/-- Every diagonal entry `sunflowerP X X X` is nonzero over `ℚ`. -/
theorem sunflowerP_self_ne_zero {n : ℕ} (X : Finset (Fin n)) :
    sunflowerP X X X ≠ 0 := by
  rw [sunflowerP_apply, Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : i ∈ X
  · simp [h]; norm_num
  · simp [h]

/-- `sunflowerP X Y Z` vanishes if and only if some coordinate belongs to exactly two of
`X`, `Y`, and `Z`. -/
theorem sunflowerP_eq_zero_iff {n : ℕ} (X Y Z : Finset (Fin n)) :
    sunflowerP X Y Z = 0 ↔
      ∃ i : Fin n,
        (i ∈ X ∧ i ∈ Y ∧ i ∉ Z) ∨ (i ∈ X ∧ i ∈ Z ∧ i ∉ Y) ∨ (i ∈ Y ∧ i ∈ Z ∧ i ∉ X) := by
  rw [sunflowerP_apply, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    refine ⟨i, ?_⟩
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> by_cases hz : i ∈ Z <;>
      simp [hx, hy, hz] at hi ⊢ <;> norm_num at hi
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rcases hi with ⟨hx, hy, hz⟩ | ⟨hx, hz, hy⟩ | ⟨hy, hz, hx⟩ <;>
      simp [hx, hy, hz] <;> norm_num

/-- `sunflowerP X Y Z = 0` if and only if the triple `(X, Y, Z)` fails to have equal pairwise
intersections. -/
theorem sunflowerP_eq_zero_iff_inter {n : ℕ} (X Y Z : Finset (Fin n)) :
    sunflowerP X Y Z = 0 ↔ ¬ (X ∩ Y = X ∩ Z ∧ X ∩ Y = Y ∩ Z) := by
  rw [sunflowerP_eq_zero_iff]
  constructor
  · rintro ⟨i, hi⟩ ⟨h1, h2⟩
    have h1i := Finset.ext_iff.mp h1 i
    have h2i := Finset.ext_iff.mp h2 i
    simp only [Finset.mem_inter] at h1i h2i
    rcases hi with ⟨hx, hy, hz⟩ | ⟨hx, hz, hy⟩ | ⟨hy, hz, hx⟩ <;> tauto
  · intro hnot
    by_contra! hall
    apply hnot
    constructor <;> ext i <;> simp only [Finset.mem_inter]
    · have := hall i; tauto
    · have := hall i; tauto

/-- `sunflowerP X Y Z ≠ 0` if and only if `X ∩ Y = X ∩ Z` and `X ∩ Y = Y ∩ Z`. -/
theorem sunflowerP_ne_zero_iff_inter {n : ℕ} (X Y Z : Finset (Fin n)) :
    sunflowerP X Y Z ≠ 0 ↔ X ∩ Y = X ∩ Z ∧ X ∩ Y = Y ∩ Z := by
  rw [ne_eq, sunflowerP_eq_zero_iff_inter, not_not]

/-- In a `3`-sunflower-free family `ℱ`, `sunflowerP X Y Z = 0` for all pairwise distinct
`X, Y, Z ∈ ℱ`. -/
theorem sunflowerP_eq_zero_of_pairwise_ne {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) {X Y Z : Finset (Fin n)}
    (hX : X ∈ ℱ) (hY : Y ∈ ℱ) (hZ : Z ∈ ℱ)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    sunflowerP X Y Z = 0 := by
  rw [sunflowerP_eq_zero_iff_inter]
  rintro ⟨h1, h2⟩
  exact hℱ X hX Y hY Z hZ hXY hYZ hXZ h1 h2

/-- Whenever `X ⊆ Y`, `sunflowerP X X Y ≠ 0`. -/
theorem sunflowerP_self_left_ne_zero {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    sunflowerP X X Y ≠ 0 := by
  rw [sunflowerP_ne_zero_iff_inter]
  have hinter : X ∩ Y = X := Finset.inter_eq_left.mpr hXY
  simp [hinter]

/-- Whenever `X ⊆ Y`, `sunflowerP X Y X ≠ 0`. -/
theorem sunflowerP_self_mid_ne_zero {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    sunflowerP X Y X ≠ 0 := by
  rw [sunflowerP_ne_zero_iff_inter]
  have hinter : X ∩ Y = X := Finset.inter_eq_left.mpr hXY
  have hinter' : Y ∩ X = X := Finset.inter_eq_right.mpr hXY
  simp [hinter, hinter']

/-- Whenever `X ⊆ Y`, `sunflowerP Y X X ≠ 0`. -/
theorem sunflowerP_self_right_ne_zero {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    sunflowerP Y X X ≠ 0 := by
  rw [sunflowerP_ne_zero_iff_inter]
  have hinter : Y ∩ X = X := Finset.inter_eq_right.mpr hXY
  simp [hinter]

/-- For a `3`-sunflower-free family `ℱ` and any cardinality layer `r : ℕ`, the restriction of
`sunflowerP` to `(ℱ.slice r)^3` is a diagonal `3`-tensor over `ℚ`. -/
theorem isDiagonalTensor_sunflowerP_slice {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) (r : ℕ) :
    Function.IsDiagonalTensor
      (fun x : Fin 3 → {A : Finset (Fin n) // A ∈ ℱ.slice r} ↦
        sunflowerP (x 0).1 (x 1).1 (x 2).1) := by
  refine ⟨fun b ↦ sunflowerP_self_ne_zero b.1, fun x hx i j ↦ ?_⟩
  have hinter : (x 0).1 ∩ (x 1).1 = (x 0).1 ∩ (x 2).1 ∧
      (x 0).1 ∩ (x 1).1 = (x 1).1 ∩ (x 2).1 :=
    (sunflowerP_ne_zero_iff_inter _ _ _).mp hx
  have hsub_eq : ∀ {A B : Finset (Fin n)}, A ∈ ℱ.slice r → B ∈ ℱ.slice r → A ∩ B = A → A = B :=
    fun hA hB hAB ↦ Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp hAB)
      (by rw [(Finset.mem_slice.mp hA).2, (Finset.mem_slice.mp hB).2])
  have hall : (x 0).1 = (x 1).1 ∧ (x 1).1 = (x 2).1 := by
    by_cases h01 : (x 0).1 = (x 1).1
    · have h02_int : (x 0).1 ∩ (x 2).1 = (x 0).1 := by
        rw [← hinter.1, h01, Finset.inter_self]
      have h02 : (x 0).1 = (x 2).1 := hsub_eq (x 0).2 (x 2).2 h02_int
      exact ⟨h01, h01.symm.trans h02⟩
    · by_cases h12 : (x 1).1 = (x 2).1
      · have h10_int : (x 1).1 ∩ (x 0).1 = (x 1).1 := by
          rw [Finset.inter_comm, hinter.2, h12, Finset.inter_self]
        exact absurd (hsub_eq (x 1).2 (x 0).2 h10_int).symm h01
      · by_cases h02 : (x 0).1 = (x 2).1
        · have h01_int : (x 0).1 ∩ (x 1).1 = (x 0).1 := by
            rw [hinter.1, h02, Finset.inter_self]
          exact absurd (hsub_eq (x 0).2 (x 1).2 h01_int) h01
        · exfalso
          exact sunflowerP_eq_zero_of_pairwise_ne hℱ
            (Finset.slice_subset (x 0).2) (Finset.slice_subset (x 1).2)
            (Finset.slice_subset (x 2).2) h01 h12 h02 |> fun hz ↦ hx hz
  have h01 : x 0 = x 1 := Subtype.ext hall.1
  have h12 : x 1 = x 2 := Subtype.ext hall.2
  have hall_eq : ∀ k : Fin 3, x k = x 0 := fun k ↦ by
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h01.symm
    | ⟨2, _⟩ => exact (h01.trans h12).symm
  exact (hall_eq i).trans (hall_eq j).symm

/-! ### 2. Slice-Rank Upper Bound and Explicit Naslund–Sawin Bounds -/

private def sfCoeff4 : Fin 4 → ℚ
  | 0 => 2
  | 1 => -1
  | 2 => -1
  | 3 => -1

private def sfTerm (a b c : ℚ) (s : Fin 4) : ℚ :=
  sfCoeff4 s * (if s = 1 then a else 1) * (if s = 2 then b else 1) * (if s = 3 then c else 1)

private lemma two_sub_eq_sum_sfTerm (a b c : ℚ) :
    2 - a - b - c = ∑ s : Fin 4, sfTerm a b c s := by
  simp only [Fin.sum_univ_four, sfTerm, sfCoeff4]
  norm_num
  ring

private def sfSupp (k : Fin 4) {n : ℕ} (φ : Fin n → Fin 4) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ φ i = k

private def subsetIndicator {n : ℕ} (S A : Finset (Fin n)) : ℚ :=
  ∏ i ∈ S, (if i ∈ A then (1 : ℚ) else 0)

private lemma sfSupp_card_sum_le {n : ℕ} (φ : Fin n → Fin 4) :
    (sfSupp 1 φ).card + (sfSupp 2 φ).card + (sfSupp 3 φ).card ≤ n := by
  simp only [sfSupp, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ i : Fin n,
        ((if φ i = 1 then 1 else 0) + (if φ i = 2 then 1 else 0) +
          (if φ i = 3 then 1 else 0))
      ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h1 : φ i = 1
        · simp [h1]
        · by_cases h2 : φ i = 2
          · simp [h2]
          · by_cases h3 : φ i = 3
            · simp [h3]
            · simp [h1, h2, h3]
    _ = n := by simp

private lemma prod_ite_eq_subsetIndicator {n : ℕ} (k : Fin 4) (φ : Fin n → Fin 4)
    (A : Finset (Fin n)) :
    (∏ i : Fin n, if φ i = k then (if i ∈ A then (1 : ℚ) else 0) else 1) =
      subsetIndicator (sfSupp k φ) A := by
  classical
  rw [subsetIndicator, sfSupp, Finset.prod_filter]

private lemma card_filter_card_le_eq_sum_choose (n : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ n / 3).card =
      ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  classical
  have hbi : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ n / 3) =
      (Finset.range (n / 3 + 1)).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨j, hj, heq⟩ ↦ heq ▸ hj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSi hSj
    exact hij (hSi.symm.trans hSj)

/-- Expanding `sunflowerP` into monomials `a_I b_J c_K` with `|I| + |J| + |K| ≤ n` and slicing
each monomial along a part of size at most `n / 3` bounds its slice rank by
`3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem sunflowerP_sliceRank_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    Function.sliceRank
        (fun x : Fin 3 → {A : Finset (Fin n) // A ∈ ℱ} ↦
          sunflowerP (x 0).1 (x 1).1 (x 2).1) ≤
      3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  classical
  let I := {A : Finset (Fin n) // A ∈ ℱ}
  let Ω : Finset (Fin n → Fin 4) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ (sfSupp 1 φ).card ≤ n / 3
  let Ω₂ := Ω.filter fun φ ↦ ¬ ((sfSupp 1 φ).card ≤ n / 3) ∧ (sfSupp 2 φ).card ≤ n / 3
  let Ω₃ := Ω.filter fun φ ↦ ¬ ((sfSupp 1 φ).card ≤ n / 3) ∧ ¬ ((sfSupp 2 φ).card ≤ n / 3)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, (sfSupp 3 φ).card ≤ n / 3 := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot := sfSupp_card_sum_le φ
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ
    simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : (sfSupp 1 φ).card ≤ n / 3 <;>
      by_cases h2 : (sfSupp 2 φ).card ≤ n / 3 <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let M : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ S.card ≤ n / 3
  let cProd : (Fin n → Fin 4) → ℚ := fun φ ↦ ∏ i : Fin n, sfCoeff4 (φ i)
  let T₁ : Finset (Fin n) → (Fin 3 → I) → ℚ := fun S x ↦
    subsetIndicator S (x 0).1 *
      ∑ φ ∈ Ω₁.filter (fun φ ↦ sfSupp 1 φ = S),
        cProd φ * subsetIndicator (sfSupp 2 φ) (x 1).1 * subsetIndicator (sfSupp 3 φ) (x 2).1
  let T₂ : Finset (Fin n) → (Fin 3 → I) → ℚ := fun S x ↦
    subsetIndicator S (x 1).1 *
      ∑ φ ∈ Ω₂.filter (fun φ ↦ sfSupp 2 φ = S),
        cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 * subsetIndicator (sfSupp 3 φ) (x 2).1
  let T₃ : Finset (Fin n) → (Fin 3 → I) → ℚ := fun S x ↦
    subsetIndicator S (x 2).1 *
      ∑ φ ∈ Ω₃.filter (fun φ ↦ sfSupp 3 φ = S),
        cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 * subsetIndicator (sfSupp 2 φ) (x 1).1
  have hT₁_slice : ∀ S : Finset (Fin n), Function.HasSliceRankLe (T₁ S) 1 := fun S ↦
    (Function.IsModeSlice.hasSliceRankLe_one (i := 0)
      ⟨fun A ↦ subsetIndicator S A.1,
       fun xrest ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ sfSupp 1 φ = S),
         cProd φ * subsetIndicator (sfSupp 2 φ) (xrest ⟨1, by decide⟩).1 *
           subsetIndicator (sfSupp 3 φ) (xrest ⟨2, by decide⟩).1,
       fun _ ↦ rfl⟩)
  have hT₂_slice : ∀ S : Finset (Fin n), Function.HasSliceRankLe (T₂ S) 1 := fun S ↦
    (Function.IsModeSlice.hasSliceRankLe_one (i := 1)
      ⟨fun B ↦ subsetIndicator S B.1,
       fun xrest ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ sfSupp 2 φ = S),
         cProd φ * subsetIndicator (sfSupp 1 φ) (xrest ⟨0, by decide⟩).1 *
           subsetIndicator (sfSupp 3 φ) (xrest ⟨2, by decide⟩).1,
       fun _ ↦ rfl⟩)
  have hT₃_slice : ∀ S : Finset (Fin n), Function.HasSliceRankLe (T₃ S) 1 := fun S ↦
    (Function.IsModeSlice.hasSliceRankLe_one (i := 2)
      ⟨fun C ↦ subsetIndicator S C.1,
       fun xrest ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ sfSupp 3 φ = S),
         cProd φ * subsetIndicator (sfSupp 1 φ) (xrest ⟨0, by decide⟩).1 *
           subsetIndicator (sfSupp 2 φ) (xrest ⟨1, by decide⟩).1,
       fun _ ↦ rfl⟩)
  have hfiber : ∀ (Ω' : Finset (Fin n → Fin 4)) (p : (Fin n → Fin 4) → Finset (Fin n))
      (hp : ∀ φ ∈ Ω', p φ ∈ M) (A : Finset (Fin n)) (r : (Fin n → Fin 4) → ℚ),
      ∑ φ ∈ Ω', subsetIndicator (p φ) A * r φ =
        ∑ S ∈ M, subsetIndicator S A * ∑ φ ∈ Ω'.filter (fun φ ↦ p φ = S), r φ := by
    intro Ω' p hp A r
    rw [← Finset.sum_fiberwise_of_maps_to hp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  have hT_eq : (fun x : Fin 3 → I ↦ sunflowerP (x 0).1 (x 1).1 (x 2).1) =
      (∑ S ∈ M, T₁ S) + (∑ S ∈ M, T₂ S) + ∑ S ∈ M, T₃ S := by
    ext x
    have hexpand : sunflowerP (x 0).1 (x 1).1 (x 2).1 =
        ∑ φ ∈ Ω, cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
          subsetIndicator (sfSupp 2 φ) (x 1).1 * subsetIndicator (sfSupp 3 φ) (x 2).1 := by
      rw [sunflowerP_apply]
      simp_rw [two_sub_eq_sum_sfTerm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp only [sfTerm, cProd, ← prod_ite_eq_subsetIndicator, ← Finset.prod_mul_distrib]
    rw [hexpand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
    simp only [Pi.add_apply, Finset.sum_apply, T₁, T₂, T₃]
    congr 1
    · congr 1
      · calc ∑ φ ∈ Ω₁, cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
              subsetIndicator (sfSupp 2 φ) (x 1).1 * subsetIndicator (sfSupp 3 φ) (x 2).1
            = ∑ φ ∈ Ω₁, subsetIndicator (sfSupp 1 φ) (x 0).1 *
                (cProd φ * subsetIndicator (sfSupp 2 φ) (x 1).1 *
                  subsetIndicator (sfSupp 3 φ) (x 2).1) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := hfiber Ω₁ (sfSupp 1)
              (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩)
              (x 0).1 _
      · calc ∑ φ ∈ Ω₂, cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
              subsetIndicator (sfSupp 2 φ) (x 1).1 * subsetIndicator (sfSupp 3 φ) (x 2).1
            = ∑ φ ∈ Ω₂, subsetIndicator (sfSupp 2 φ) (x 1).1 *
                (cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
                  subsetIndicator (sfSupp 3 φ) (x 2).1) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := hfiber Ω₂ (sfSupp 2)
              (fun φ hφ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩)
              (x 1).1 _
    · calc ∑ φ ∈ Ω₃, cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
            subsetIndicator (sfSupp 2 φ) (x 1).1 * subsetIndicator (sfSupp 3 φ) (x 2).1
          = ∑ φ ∈ Ω₃, subsetIndicator (sfSupp 3 φ) (x 2).1 *
              (cProd φ * subsetIndicator (sfSupp 1 φ) (x 0).1 *
                subsetIndicator (sfSupp 2 φ) (x 1).1) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₃ (sfSupp 3)
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩)
            (x 2).1 _
  have hhas : Function.HasSliceRankLe
      (fun x : Fin 3 → I ↦ sunflowerP (x 0).1 (x 1).1 (x 2).1)
      ((∑ _ ∈ M, 1) + (∑ _ ∈ M, 1) + ∑ _ ∈ M, 1) := by
    rw [hT_eq]
    exact ((Function.hasSliceRankLe_sum M fun S _ ↦ hT₁_slice S).add
      (Function.hasSliceRankLe_sum M fun S _ ↦ hT₂_slice S)).add
      (Function.hasSliceRankLe_sum M fun S _ ↦ hT₃_slice S)
  refine hhas.sliceRank_le.trans_eq ?_
  simp only [M, Finset.sum_const, smul_eq_mul, mul_one, card_filter_card_le_eq_sum_choose]
  ring

/-- **Naslund–Sawin Uniform-Layer Bound**: for any `3`-sunflower-free family `ℱ` on `Fin n` and
any size `r : ℕ`, `(ℱ.slice r).card ≤ 3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem card_slice_le_three_mul_sum_choose {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) (r : ℕ) :
    (ℱ.slice r).card ≤ 3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  have hdiag := isDiagonalTensor_sunflowerP_slice hℱ r
  have heq := PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card
    (by simp : 2 ≤ Fintype.card (Fin 3)) hdiag
  have hsr := sunflowerP_sliceRank_le (ℱ.slice r)
  rw [heq, Fintype.card_coe] at hsr
  exact hsr

/-- **Explicit Naslund–Sawin Bound for All `n`**: every `3`-sunflower-free family `ℱ` on `Fin n`
satisfies `ℱ.card ≤ 3 * (n + 1) * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem naslund_sawin_explicit_succ {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    ℱ.card ≤ 3 * (n + 1) * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  calc ℱ.card
      = ∑ r ∈ Finset.Iic (Fintype.card (Fin n)), (ℱ.slice r).card :=
        (Finset.sum_card_slice ℱ).symm
    _ ≤ ∑ _r ∈ Finset.Iic (Fintype.card (Fin n)),
          3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j :=
        Finset.sum_le_sum fun r _ ↦ card_slice_le_three_mul_sum_choose hℱ r
    _ = 3 * (n + 1) * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
        simp only [Finset.sum_const, Fintype.card_fin, Nat.card_Iic, smul_eq_mul]
        ring

private lemma card_slice_zero_le_one {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (ℱ.slice 0).card ≤ 1 := by
  have hsub : ℱ.slice 0 ⊆ {∅} := by
    intro A hA
    rw [Finset.mem_singleton, ← Finset.card_eq_zero]
    exact (Finset.mem_slice.mp hA).2
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_slice_top_le_one {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (ℱ.slice n).card ≤ 1 := by
  have hsub : ℱ.slice n ⊆ {Finset.univ} := by
    intro A hA
    rw [Finset.mem_singleton]
    exact Finset.eq_univ_of_card A (by simpa [Fintype.card_fin] using (Finset.mem_slice.mp hA).2)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Explicit Naslund–Sawin Bound for `1 ≤ n`**: every `3`-sunflower-free family `ℱ` on `Fin n`
with `1 ≤ n` satisfies `ℱ.card ≤ 3 * n * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem naslund_sawin_explicit_of_pos {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    ℱ.card ≤ 3 * n * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  let S := ∑ j ∈ Finset.range (n / 3 + 1), n.choose j
  have hS_pos : 1 ≤ S := by
    have hmem : 0 ∈ Finset.range (n / 3 + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j ↦ n.choose j) (fun _ _ ↦ Nat.zero_le _) hmem
    simpa using hle
  have hIic : Finset.Iic (Fintype.card (Fin n)) = insert 0 (insert n (Finset.Ico 1 n)) := by
    ext r
    simp only [Finset.mem_Iic, Fintype.card_fin, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : 0 ∉ insert n (Finset.Ico 1 n) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hn_not : n ∉ Finset.Ico 1 n := by
    simp only [Finset.mem_Ico]
    omega
  have hmid : ∑ r ∈ Finset.Ico 1 n, (ℱ.slice r).card ≤ (n - 1) * (3 * S) := by
    calc ∑ r ∈ Finset.Ico 1 n, (ℱ.slice r).card
        ≤ ∑ _r ∈ Finset.Ico 1 n, 3 * S :=
          Finset.sum_le_sum fun r _ ↦ card_slice_le_three_mul_sum_choose hℱ r
      _ = (n - 1) * (3 * S) := by simp [Nat.card_Ico]
  have hends : (ℱ.slice 0).card + (ℱ.slice n).card ≤ 3 * S := by
    have h0 := card_slice_zero_le_one ℱ
    have hn1 := card_slice_top_le_one ℱ
    omega
  calc ℱ.card
      = ∑ r ∈ Finset.Iic (Fintype.card (Fin n)), (ℱ.slice r).card :=
        (Finset.sum_card_slice ℱ).symm
    _ = (ℱ.slice 0).card + (ℱ.slice n).card + ∑ r ∈ Finset.Ico 1 n, (ℱ.slice r).card := by
        rw [hIic, Finset.sum_insert h0_not, Finset.sum_insert hn_not, add_assoc]
    _ ≤ 3 * S + (n - 1) * (3 * S) := add_le_add hends hmid
    _ = (1 + (n - 1)) * (3 * S) := by ring
    _ = 3 * n * S := by
        have h1n : 1 + (n - 1) = n := by omega
        rw [h1n]
        ring

/-- Concrete counterexample showing that the `3 * n * ∑_{j ≤ n / 3} n.choose j` bound fails at
`n = 0`: the singleton family `{∅}` is `3`-sunflower-free with cardinality `1 > 0`. -/
theorem naslund_sawin_formula_counterexample_zero :
    ({∅} : Finset (Finset (Fin 0))).IsThreeSunflowerFree ∧
      3 * 0 * ∑ j ∈ Finset.range (0 / 3 + 1), (0 : ℕ).choose j <
        ({∅} : Finset (Finset (Fin 0))).card :=
  ⟨Finset.isThreeSunflowerFree_singleton ∅, by decide⟩

/-! ### 3. Binomial Tail Bound, Stirling Bounds, and Asymptotic Naslund–Sawin Theorem -/

/-- Whenever `3 * (k + 1) ≤ n + 1`, we have `2 * n.choose k ≤ n.choose (k + 1)`. -/
theorem two_mul_choose_le_choose_succ {n k : ℕ} (hk : 3 * (k + 1) ≤ n + 1) :
    2 * n.choose k ≤ n.choose (k + 1) := by
  have hnk_pos : 0 < n - k := by omega
  have hid := Nat.choose_succ_right_eq n k
  have hmul : (n - k) * (2 * n.choose k) ≤ (n - k) * n.choose (k + 1) := by
    calc (n - k) * (2 * n.choose k)
        = 2 * (n.choose k * (n - k)) := by ring
      _ = 2 * (n.choose (k + 1) * (k + 1)) := by rw [hid]
      _ = (2 * (k + 1)) * n.choose (k + 1) := by ring
      _ ≤ (n - k) * n.choose (k + 1) := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left hmul hnk_pos

/-- For any `m ≤ n / 3`, the binomial tail sum satisfies
`∑ j ∈ Finset.range (m + 1), n.choose j ≤ 2 * n.choose m`. -/
theorem sum_choose_le_two_mul_choose {n m : ℕ} (hm : m ≤ n / 3) :
    ∑ j ∈ Finset.range (m + 1), n.choose j ≤ 2 * n.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ n / 3 := by omega
    have hstep : 2 * n.choose m ≤ n.choose (m + 1) :=
      two_mul_choose_le_choose_succ (by omega)
    rw [Finset.sum_range_succ]
    have hih := ih hm'
    omega

/-- The binomial tail up to `n / 3` satisfies
`∑ j ∈ Finset.range (n / 3 + 1), n.choose j ≤ 2 * n.choose (n / 3)`. -/
theorem sum_choose_third_le (n : ℕ) :
    ∑ j ∈ Finset.range (n / 3 + 1), n.choose j ≤ 2 * n.choose (n / 3) :=
  sum_choose_le_two_mul_choose le_rfl

private lemma factorial_le_stirling_upper {k : ℕ} (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^
      (m + 1) := by positivity
  have hseq : Stirling.stirlingSeq (m + 1) =
      (Nat.factorial (m + 1) : ℝ) /
        (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
    rw [Stirling.stirlingSeq]
  rw [hseq, div_le_iff₀ hden_pos] at hanti
  have hsqrt2 : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  calc (Nat.factorial (m + 1) : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
        hanti
    _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        rw [hsqrt2]
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hs2]

private lemma choose_eq_real_factorial_div {n m : ℕ} (hm : m ≤ n) :
    (n.choose m : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) := by
  have hdvd : Nat.factorial m * Nat.factorial (n - m) ∣ Nat.factorial n :=
    Nat.factorial_mul_factorial_dvd_factorial hm
  have hne : ((Nat.factorial m * Nat.factorial (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
  have hnat := Nat.choose_eq_factorial_div_factorial hm
  rw [hnat, Nat.cast_div hdvd hne, Nat.cast_mul]

private lemma rpow_neg_half_eq {n : ℕ} (hn : 0 < (n : ℝ)) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (n : ℝ) / (n : ℝ) := by
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
  field_simp
  rw [Real.sq_sqrt hn.le]

private lemma div_exp_pow_mul {m r n : ℕ} (hsum : m + r = n) :
    ((m : ℝ) / Real.exp 1) ^ m * ((r : ℝ) / Real.exp 1) ^ r =
      ((m : ℝ) ^ m * (r : ℝ) ^ r) / (Real.exp 1) ^ n := by
  rw [div_pow, div_pow]
  have hexp : (Real.exp 1) ^ m * (Real.exp 1) ^ r = (Real.exp 1) ^ n := by
    rw [← pow_add, hsum]
  rw [← hexp]
  ring

private lemma pow_div_pow_mul_pow_eq {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hsum : m + r = n) :
    ((n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r)) =
      ((n : ℝ) / (3 * (m : ℝ))) ^ m * ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r *
        ((3 : ℝ) ^ n / (2 : ℝ) ^ r) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]
  have hn_eq : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ r := by rw [← pow_add, hsum]
  have h3_eq : (3 : ℝ) ^ n = (3 : ℝ) ^ m * (3 : ℝ) ^ r := by rw [← pow_add, hsum]
  rw [hn_eq, h3_eq]
  field_simp [hm0, hr0]

private lemma third_ratio_prod_bounds {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn : n = 3 * m + n % 3) (hsum : m + r = n) :
    (1 / 3 : ℝ) ≤ ((n : ℝ) / (3 * (m : ℝ))) ^ m * ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r ∧
      ((n : ℝ) / (3 * (m : ℝ))) ^ m * ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r ≤ 1 := by
  let ρ : ℝ := ((n % 3 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_le : ρ ≤ 2 := by
    have : n % 3 < 3 := Nat.mod_lt n (by decide)
    dsimp [ρ]; exact_mod_cast (by omega : n % 3 ≤ 2)
  have hn_real : (n : ℝ) = 3 * (m : ℝ) + ρ := by dsimp [ρ]; exact_mod_cast hn
  have hr_real : (r : ℝ) = 2 * (m : ℝ) + ρ := by
    have hnat : r = 2 * m + n % 3 := by omega
    dsimp [ρ]; exact_mod_cast hnat
  have h1 : (n : ℝ) / (3 * (m : ℝ)) = 1 + ρ / (3 * (m : ℝ)) := by
    rw [hn_real]; field_simp
  have h2 : (2 * (n : ℝ)) / (3 * (r : ℝ)) = 1 - ρ / (3 * (r : ℝ)) := by
    have h2n : 2 * (n : ℝ) = 3 * (r : ℝ) - ρ := by linarith
    rw [h2n]; field_simp
  have h2' : (2 * (n : ℝ)) / (3 * (r : ℝ)) = 1 + (-(ρ / (3 * (r : ℝ)))) := by
    rw [h2, sub_eq_add_neg]
  constructor
  · have hp1 : (1 : ℝ) ≤ ((n : ℝ) / (3 * (m : ℝ))) ^ m := by
      refine one_le_pow₀ ?_
      rw [hn_real]
      exact (one_le_div (by positivity)).mpr (by linarith)
    have hge2 : (-2 : ℝ) ≤ -(ρ / (3 * (r : ℝ))) := by
      have h6 : (6 : ℝ) ≤ 3 * (r : ℝ) := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
        linarith
      have hdiv : ρ / (3 * (r : ℝ)) ≤ 2 :=
        (by gcongr : ρ / (3 * (r : ℝ)) ≤ 2 / 6).trans (by norm_num)
      linarith
    have hp2 : (1 / 3 : ℝ) ≤ ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r := by
      have hbern := one_add_mul_le_pow hge2 r
      rw [← h2'] at hbern
      have hval : 1 + (r : ℝ) * -(ρ / (3 * (r : ℝ))) = 1 - ρ / 3 := by field_simp; ring
      rw [hval] at hbern
      linarith
    calc (1 / 3 : ℝ) = 1 * (1 / 3 : ℝ) := by ring
      _ ≤ _ := mul_le_mul hp1 hp2 (by norm_num) (by positivity)
  · have hp1 : ((n : ℝ) / (3 * (m : ℝ))) ^ m ≤ Real.exp (ρ / 3) := by
      calc ((n : ℝ) / (3 * (m : ℝ))) ^ m
          ≤ (Real.exp (ρ / (3 * (m : ℝ)))) ^ m :=
            pow_le_pow_left₀ (by positivity) (by rw [h1, add_comm]; exact Real.add_one_le_exp _) m
        _ = Real.exp ((m : ℝ) * (ρ / (3 * (m : ℝ)))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (ρ / 3) := by congr 1; field_simp
    have hp2 : ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r ≤ Real.exp (-(ρ / 3)) := by
      calc ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r
          ≤ (Real.exp (-(ρ / (3 * (r : ℝ))))) ^ r :=
            pow_le_pow_left₀ (by positivity)
              (by rw [h2', add_comm]; exact Real.add_one_le_exp _) r
        _ = Real.exp ((r : ℝ) * -(ρ / (3 * (r : ℝ)))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(ρ / 3)) := by congr 1; field_simp
    calc ((n : ℝ) / (3 * (m : ℝ))) ^ m * ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r
        ≤ Real.exp (ρ / 3) * Real.exp (-(ρ / 3)) :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma rpow_base_mul_div (n : ℕ) :
    (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n = (3 : ℝ) ^ n / (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) := by
  rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Stirling upper bound on `n.choose (n / 3)` for all `n ≥ 3`. -/
theorem choose_third_le_rpow_stirling {n : ℕ} (hn : 3 ≤ n) :
    (n.choose (n / 3) : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi) * Real.sqrt (15 / 2)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  let m := n / 3
  let r := n - m
  have hm : 1 ≤ m := by omega
  have hr : 1 ≤ r := by omega
  have hsum : m + r = n := Nat.add_sub_of_le (Nat.div_le_self n 3)
  have hdivmod : n = 3 * m + n % 3 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hfact_n := factorial_le_stirling_upper (by omega : 1 ≤ n)
  have hfact_m := Stirling.le_factorial_stirling m
  have hfact_r := Stirling.le_factorial_stirling r
  have hden_lb : (2 * Real.pi) * Real.sqrt ((m : ℝ) * (r : ℝ)) *
      (((m : ℝ) ^ m * (r : ℝ) ^ r) / (Real.exp 1) ^ n) ≤
        (Nat.factorial m : ℝ) * (Nat.factorial r : ℝ) := by
    have hsq : Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * (r : ℝ)) =
        (2 * Real.pi) * Real.sqrt ((m : ℝ) * (r : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : (2 * Real.pi * (m : ℝ)) * (2 * Real.pi * (r : ℝ)) =
          (2 * Real.pi) ^ 2 * ((m : ℝ) * (r : ℝ)) := by ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc (2 * Real.pi) * Real.sqrt ((m : ℝ) * (r : ℝ)) *
          (((m : ℝ) ^ m * (r : ℝ) ^ r) / (Real.exp 1) ^ n)
        = (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) := by
          rw [← hsq, ← div_exp_pow_mul hsum]; ring
      _ ≤ (Nat.factorial m : ℝ) * (Nat.factorial r : ℝ) :=
          mul_le_mul hfact_m hfact_r (by positivity) (by positivity)
  have hnum_ub : (Nat.factorial n : ℝ) ≤
      Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ n / (Real.exp 1) ^ n) := by
    simpa [div_pow] using hfact_n
  have hchoose_le : (n.choose m : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) * (Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ))) *
        ((n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r)) := by
    rw [choose_eq_real_factorial_div (Nat.div_le_self n 3)]
    refine (div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb).trans_eq ?_
    have hexp_ne : (Real.exp 1) ^ n ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq_ne : Real.sqrt ((m : ℝ) * (r : ℝ)) ≠ 0 := by positivity
    have hmr_ne : (m : ℝ) ^ m * (r : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hexp_ne, hpi_ne, hsq_ne, hmr_ne]
  have hmr_lb : (2 / 15 : ℝ) * (n : ℝ) ^ 2 ≤ (m : ℝ) * (r : ℝ) := by
    have hm5r : (n : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 5 * m)
    have hr3r : 2 * (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 3 * r)
    nlinarith
  have hsqrt_ub : Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ)) ≤
      Real.sqrt (15 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq_mr : Real.sqrt (2 / 15) * (n : ℝ) ≤ Real.sqrt ((m : ℝ) * (r : ℝ)) := by
      calc Real.sqrt (2 / 15) * (n : ℝ)
          = Real.sqrt (2 / 15) * Real.sqrt ((n : ℝ) ^ 2) := by rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((2 / 15 : ℝ) * (n : ℝ) ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt ((m : ℝ) * (r : ℝ)) := Real.sqrt_le_sqrt hmr_lb
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg n) (by positivity) hsq_mr).trans_eq ?_
    have h15 : Real.sqrt (15 / 2) = 1 / Real.sqrt (2 / 15) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]; field_simp
    rw [rpow_neg_half_eq hn_pos, h15]
    ring
  have hpow_ub : (n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r) ≤
      (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
    rw [pow_div_pow_mul_pow_eq hm hr hsum]
    have hprod_le := (third_ratio_prod_bounds hm hr hdivmod hsum).2
    have hexp_le : (2 / 3 : ℝ) * (n : ℝ) ≤ (r : ℝ) := by
      have : 2 * (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 3 * r)
      linarith
    have h2pow : (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ r := by
      rw [← Real.rpow_natCast (2 : ℝ) r]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have h32_le : (3 : ℝ) ^ n / (2 : ℝ) ^ r ≤ (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
      rw [rpow_base_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    calc ((n : ℝ) / (3 * (m : ℝ))) ^ m * ((2 * (n : ℝ)) / (3 * (r : ℝ))) ^ r *
          ((3 : ℝ) ^ n / (2 : ℝ) ^ r)
        ≤ 1 * ((3 : ℝ) ^ n / (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = (3 : ℝ) ^ n / (2 : ℝ) ^ r := one_mul _
      _ ≤ (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := h32_le
  calc (n.choose m : ℝ)
      ≤ (Real.exp 1 / (2 * Real.pi)) * (Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ))) *
          ((n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r)) := hchoose_le
    _ ≤ (Real.exp 1 / (2 * Real.pi)) * (Real.sqrt (15 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by gcongr
    _ = (Real.exp 1 / (2 * Real.pi) * Real.sqrt (15 / 2)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by ring

/-- Stirling lower bound on `n.choose (n / 3)` for all `n ≥ 3`. -/
theorem choose_third_ge_rpow_stirling {n : ℕ} (hn : 3 ≤ n) :
    (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 * Real.sqrt 3 * (1 / 6)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n ≤
      (n.choose (n / 3) : ℝ) := by
  let m := n / 3
  let r := n - m
  have hm : 1 ≤ m := by omega
  have hr : 1 ≤ r := by omega
  have hsum : m + r = n := Nat.add_sub_of_le (Nat.div_le_self n 3)
  have hdivmod : n = 3 * m + n % 3 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hfact_n := Stirling.le_factorial_stirling n
  have hfact_m := factorial_le_stirling_upper hm
  have hfact_r := factorial_le_stirling_upper hr
  have hden_ub : (Nat.factorial m : ℝ) * (Nat.factorial r : ℝ) ≤
      (Real.exp 1) ^ 2 * Real.sqrt ((m : ℝ) * (r : ℝ)) *
        (((m : ℝ) ^ m * (r : ℝ) ^ r) / (Real.exp 1) ^ n) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (r : ℝ) = Real.sqrt ((m : ℝ) * (r : ℝ)) :=
      (Real.sqrt_mul hm_pos.le _).symm
    calc (Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)
        ≤ (Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.exp 1 * Real.sqrt (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) :=
          mul_le_mul hfact_m hfact_r (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 2 * Real.sqrt ((m : ℝ) * (r : ℝ)) *
            (((m : ℝ) ^ m * (r : ℝ) ^ r) / (Real.exp 1) ^ n) := by
          rw [← hsq, ← div_exp_pow_mul hsum]; ring
  have hnum_lb : Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) *
      ((n : ℝ) ^ n / (Real.exp 1) ^ n) ≤ (Nat.factorial n : ℝ) := by
    have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by positivity) _
    simpa [div_pow, hsq, mul_assoc] using hfact_n
  have hchoose_ge :
      (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
          (Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ))) *
          ((n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r)) ≤
        (n.choose m : ℝ) := by
    rw [choose_eq_real_factorial_div (Nat.div_le_self n 3)]
    refine (div_le_div₀ (by positivity) hnum_lb (by positivity) hden_ub).trans' (le_of_eq ?_)
    have hexp_ne : (Real.exp 1) ^ n ≠ 0 := by positivity
    have hsq_ne : Real.sqrt ((m : ℝ) * (r : ℝ)) ≠ 0 := by positivity
    have hmr_ne : (m : ℝ) ^ m * (r : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hexp_ne, hsq_ne, hmr_ne]
  have hmr_ub : (m : ℝ) * (r : ℝ) ≤ (n : ℝ) ^ 2 / 3 := by
    have hm3r : 3 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 * m ≤ n)
    have hrnr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
    nlinarith
  have hsqrt_lb : Real.sqrt 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ)) := by
    have hsq_mr : Real.sqrt ((m : ℝ) * (r : ℝ)) ≤ (n : ℝ) / Real.sqrt 3 := by
      calc Real.sqrt ((m : ℝ) * (r : ℝ))
          ≤ Real.sqrt ((n : ℝ) ^ 2 / 3) := Real.sqrt_le_sqrt hmr_ub
        _ = Real.sqrt ((n : ℝ) ^ 2) / Real.sqrt 3 := Real.sqrt_div (by positivity) 3
        _ = (n : ℝ) / Real.sqrt 3 := by rw [Real.sqrt_sq hn_pos.le]
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg n) (by positivity) hsq_mr).trans'
      (le_of_eq ?_)
    rw [rpow_neg_half_eq hn_pos]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
  have hpow_lb : (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n ≤
      (n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r) := by
    rw [pow_div_pow_mul_pow_eq hm hr hsum]
    have hprod_ge := (third_ratio_prod_bounds hm hr hdivmod hsum).1
    have hexp_le : (r : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) + 2 / 3 := by
      have : 3 * (r : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 * r ≤ 2 * n + 2)
      linarith
    have h2pow : (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) := by
      calc (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast 2 r).symm
        _ ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ) + 2 / 3) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) * 2 := by
            gcongr
            calc (2 : ℝ) ^ (2 / 3 : ℝ)
                ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
        _ = 2 * (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) := by ring
    have h32_ge : (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n ≤ (3 : ℝ) ^ n / (2 : ℝ) ^ r := by
      rw [rpow_base_mul_div]
      have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
      refine (div_le_div_of_nonneg_left h3n (by positivity) h2pow).trans' (le_of_eq ?_)
      ring
    calc (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n
        = (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) := by ring
      _ ≤ _ := mul_le_mul hprod_ge h32_ge (by positivity) (by positivity)
  calc (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 * Real.sqrt 3 * (1 / 6)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n
      = (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
          (Real.sqrt 3 * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
          (Real.sqrt (n : ℝ) / Real.sqrt ((m : ℝ) * (r : ℝ))) *
          ((n : ℝ) ^ n / ((m : ℝ) ^ m * (r : ℝ) ^ r)) := by gcongr
    _ ≤ (n.choose m : ℝ) := hchoose_ge

/-- Exact asymptotic order of the central-third binomial coefficient:
`n.choose (n / 3) =Θ[atTop] n ^ (-1 / 2) * (3 / 2 ^ (2 / 3)) ^ n`. -/
theorem choose_third_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ ↦ (n.choose (n / 3) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) := by
  let Cup : ℝ := Real.exp 1 / (2 * Real.pi) * Real.sqrt (15 / 2)
  let Clo : ℝ := Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 * Real.sqrt 3 * (1 / 6)
  have hClo_pos : 0 < Clo := by positivity
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound Cup (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simpa [Cup, mul_assoc] using choose_third_le_rpow_stirling hn
  · refine Asymptotics.IsBigO.of_bound Clo⁻¹ (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hle : Clo * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) ≤
        (n.choose (n / 3) : ℝ) := by
      simpa [Clo, mul_assoc] using choose_third_ge_rpow_stirling hn
    exact (le_inv_mul_iff₀ hClo_pos).mpr hle

/-- **Asymptotic Naslund–Sawin Bound**: there exist `C > 0` and `N₀ : ℕ` such that for all
`n ≥ N₀`, every `3`-sunflower-free family `ℱ` on `Fin n` satisfies
`(ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n`. -/
theorem naslund_sawin_asymptotic :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree →
        (ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  let Cup : ℝ := Real.exp 1 / (2 * Real.pi) * Real.sqrt (15 / 2)
  refine ⟨6 * Cup, by positivity, 3, fun n hn ℱ hℱ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : ℱ.card ≤ 3 * n * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j :=
    naslund_sawin_explicit_of_pos (by omega) hℱ
  have h2 : ℱ.card ≤ 6 * n * n.choose (n / 3) := by
    calc ℱ.card ≤ 3 * n * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := h1
      _ ≤ 3 * n * (2 * n.choose (n / 3)) := Nat.mul_le_mul_left _ (sum_choose_third_le n)
      _ = 6 * n * n.choose (n / 3) := by ring
  have h2R : (ℱ.card : ℝ) ≤ 6 * (n : ℝ) * (n.choose (n / 3) : ℝ) := by exact_mod_cast h2
  have h3 := choose_third_le_rpow_stirling hn
  have hrpow_id : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  calc (ℱ.card : ℝ)
      ≤ 6 * (n : ℝ) * (n.choose (n / 3) : ℝ) := h2R
    _ ≤ 6 * (n : ℝ) *
          (Cup * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) := by gcongr
    _ = 6 * Cup * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
        ring
    _ = 6 * Cup * (n : ℝ) ^ (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by rw [hrpow_id]

end

end Papers.arxiv_2606_30593
