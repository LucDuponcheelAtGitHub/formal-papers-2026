module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2610_00375.Defs

import Mathlib.Order.Interval.Finset.Fin
import Papers.arxiv_2610_00375.PrefixHalfplanes

/-!
# Corners, Interfixes, and Discrepancy of Triangles with a Vertical Side

This module formalizes the geometric building blocks in Section 5 of Gleb Smirnov, *Optimal
discrepancy for triangles* (`arXiv:2610.00375`, `arXiv:2610.00375v2`), proved under standard Lean
axioms:

1. **First-coordinate ordering and downward-closed prefix cutoffs** (`IsFirstCoordOrdered`,
   `isFirstCoordOrdered_comp_sort`, `setColoringSum_sdiff_of_subset`,
   `setColoringSum_union_of_disjoint`): permuting `p : Fin n → ℝ²` by `Tuple.sort` so `i ≤ j`
   implies `q i 0 ≤ q j 0`, ensuring that both `{i | q i 0 ≤ c}` and `{i | q i 0 < c}` form index
   prefixes `{i | i < k}` even in the presence of shared `x`-coordinates.
2. **Corners and interfixes** (`cornerRegion`, `abs_setColoringSum_cornerRegion_le`,
   `interfixRegion`, `interfixRegion_eq_diff_cornerRegion`, `abs_setColoringSum_interfixRegion_le`):
   left-bounded halfplane wedges `Γ(ℓ, c) = {(x, y) ∈ ℝ² | x ≤ c ∧ y ≤ ℓ(x)}` with discrepancy at
   most `B`, and vertical strips `interfixRegion ℓ a b = cornerRegion ℓ b \ cornerRegion ℓ a` with
   discrepancy at most `2 B`.
3. **Triangles with a vertical side** (`HasVerticalSide`, `HasVerticalSide.isTriangle`,
   `mem_convexHull_triple_iff`, `abs_setColoringSum_of_hasVerticalSide`,
   `abs_setColoringSum_leftVertical_strict_le`): exact strip characterization of convex hulls
   `convexHull ℝ {p₁, p₂, r}` with `p₁ 0 = p₂ 0` between ordered affine secant lines and discrepancy
   bound `4 B` on both closed and left-strict vertical slices.

## Main declarations

* `Papers.arxiv_2610_00375.IsFirstCoordOrdered`,
  `Papers.arxiv_2610_00375.isFirstCoordOrdered_comp_sort`
* `Papers.arxiv_2610_00375.cornerRegion`,
  `Papers.arxiv_2610_00375.abs_setColoringSum_cornerRegion_le`
* `Papers.arxiv_2610_00375.interfixRegion`,
  `Papers.arxiv_2610_00375.interfixRegion_eq_diff_cornerRegion`,
  `Papers.arxiv_2610_00375.abs_setColoringSum_interfixRegion_le`
* `Papers.arxiv_2610_00375.HasVerticalSide`,
  `Papers.arxiv_2610_00375.HasVerticalSide.isTriangle`,
  `Papers.arxiv_2610_00375.abs_setColoringSum_of_hasVerticalSide`,
  `Papers.arxiv_2610_00375.abs_setColoringSum_leftVertical_strict_le`

## Source correspondence

Corresponds to the *Corners*, *Interfixes*, and *Triangles with a vertical side* subsections of §5
(`main.tex:669-766`, including ) of
`arXiv:2610.00375v2`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace
open Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. First-Coordinate Ordering and Set-Additivity Helpers -/

/-- A planar point family `q : Fin n → ℝ²` is *ordered by its first coordinate* if `i ≤ j` implies
`q i 0 ≤ q j 0`. -/
def IsFirstCoordOrdered {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Monotone fun i : Fin n ↦ q i 0

lemma isFirstCoordOrdered_def {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordOrdered q = Monotone fun i : Fin n ↦ q i 0 := by rfl

@[simp]
lemma isFirstCoordOrdered_iff {n : ℕ} {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsFirstCoordOrdered q ↔ Monotone fun i : Fin n ↦ q i 0 := by rfl

/-- Permuting any planar point family `p : Fin n → ℝ²` by `Tuple.sort (fun i ↦ p i 0)` orders it by
its first coordinate. -/
lemma isFirstCoordOrdered_comp_sort {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordOrdered (p ∘ Tuple.sort (fun i : Fin n ↦ p i 0)) := by
  rw [isFirstCoordOrdered_iff]
  exact Tuple.monotone_sort (fun i : Fin n ↦ p i 0)

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

private lemma downward_closed_iff_lt_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hdown : ∀ i₁ i₂ : Fin n, i₁ ≤ i₂ → P i₂ → P i₁) (i : Fin n) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, hdown t i (Finset.mem_Iic.mp ht) hi⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hni
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun t ht ↦ by
      rw [Finset.mem_Iio]
      by_contra hge
      exact hni (hdown i t (not_lt.mp hge) (Finset.mem_filter.mp ht).2)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private lemma abs_setColoringSum_downward_halfplane_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {xPred : ℝ → Prop} (hdown : ∀ a b : ℝ, a ≤ b → xPred b → xPred a)
    (hq : IsFirstCoordOrdered q) {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P) :
    |setColoringSum q χ {z | xPred (z 0) ∧ z ∈ P}| ≤ B := by
  classical
  let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ xPred (q i 0)).card
  have hk_iff : ∀ i : Fin n, xPred (q i 0) ↔ (i : ℕ) < k :=
    downward_closed_iff_lt_card
      (fun i₁ i₂ hij hi₂ ↦ hdown (q i₁ 0) (q i₂ 0) (isFirstCoordOrdered_iff.mp hq hij) hi₂)
  have heq : setColoringSum q χ {z | xPred (z 0) ∧ z ∈ P} =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k ∧ q i ∈ P), χ i := by
    rw [setColoringSum_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hk_iff i]
  rw [heq]
  exact abs_sum_prefix_of_isHalfplane_le hχ hP k

/-- Additivity of `setColoringSum` on nested set differences `S₂ \ S₁` (`S₁ ⊆ S₂`). -/
lemma setColoringSum_sdiff_of_subset {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂) :
    setColoringSum q χ (S₂ \ S₁) = setColoringSum q χ S₂ - setColoringSum q χ S₁ := by
  classical
  rw [setColoringSum_eq_sum_filter, setColoringSum_eq_sum_filter, setColoringSum_eq_sum_filter]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₂ \ S₁)
      (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₁) := by
    rw [Finset.disjoint_filter]
    exact fun _ _ h₁ h₂ ↦ h₁.2 h₂
  have hunion : (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₂ \ S₁) ∪
      (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₁) =
      Finset.univ.filter (fun i : Fin n ↦ q i ∈ S₂) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) fun h' ↦ hsub h',
      fun h₂ ↦ if h₁ : q i ∈ S₁ then Or.inr h₁ else Or.inl ⟨h₂, h₁⟩⟩
  have hadd := Finset.sum_union hdisj (f := χ)
  rw [hunion] at hadd
  linarith

/-- Additivity of `setColoringSum` on disjoint planar sets `S₁` and `S₂`. -/
lemma setColoringSum_union_of_disjoint {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint S₁ S₂) :
    setColoringSum q χ (S₁ ∪ S₂) = setColoringSum q χ S₁ + setColoringSum q χ S₂ := by
  classical
  rw [setColoringSum_eq_sum_filter, setColoringSum_eq_sum_filter, setColoringSum_eq_sum_filter]
  have hf_disj : Disjoint (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₁)
      (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₂) := by
    rw [Finset.disjoint_filter]
    exact fun _ _ h₁ h₂ ↦ Set.disjoint_left.mp hdisj h₁ h₂
  have hunion : (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₁) ∪
      (Finset.univ.filter fun i : Fin n ↦ q i ∈ S₂) =
      Finset.univ.filter (fun i : Fin n ↦ q i ∈ S₁ ∪ S₂) := by
    ext i
    simp [Set.mem_union]
  rw [← hunion, Finset.sum_union hf_disj]

/-- Nonnegativity of any uniform prefix-halfplane discrepancy bound `B`. -/
lemma nonneg_of_prefix_bound {n : ℕ} {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B) :
    0 ≤ B :=
  (abs_nonneg _).trans (hχ ∅ (empty_mem_halfplaneTraces (pointSet q)) 0)

/-! ### 2. Nonvertical Lines, Corner Regions, and Interfix Strips -/

private lemma affineMap_real_eq (ℓ : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) :
    ℓ x = ℓ.linear 1 * x + ℓ 0 := by
  have hx : x = (x -ᵥ (0 : ℝ)) +ᵥ (0 : ℝ) := by simp
  conv_lhs => rw [hx]
  rw [AffineMap.map_vadd, vsub_eq_sub, sub_zero]
  have hlin : ℓ.linear x = x * ℓ.linear 1 := by
    simpa [smul_eq_mul] using ℓ.linear.map_smul x (1 : ℝ)
  rw [hlin, vadd_eq_add]
  ring

private lemma isHalfplane_le_affineMap (ℓ : ℝ →ᵃ[ℝ] ℝ) :
    IsHalfplane {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ ℓ (z 0)} := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-ℓ.linear 1, 1]
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun u ↦ u 1) h0
    simp [v] at h1
  refine isHalfplane_iff.mpr ⟨v, ℓ 0, hv, Or.inl ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    conj_trivial, affineMap_real_eq ℓ (z 0)]
  constructor <;> intro h <;> linarith

private lemma isHalfplane_lt_affineMap (ℓ : ℝ →ᵃ[ℝ] ℝ) :
    IsHalfplane {z : EuclideanSpace ℝ (Fin 2) | z 1 < ℓ (z 0)} := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-ℓ.linear 1, 1]
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun u ↦ u 1) h0
    simp [v] at h1
  refine isHalfplane_iff.mpr ⟨v, ℓ 0, hv, Or.inr ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    conj_trivial, affineMap_real_eq ℓ (z 0)]
  constructor <;> intro h <;> linarith

/-- The planar *corner region* `Γ(ℓ, c) = {(x, y) ∈ ℝ² | x ≤ c ∧ y ≤ ℓ(x)}` below a nonvertical
affine line `y = ℓ(x)` and to the left of `x = c`. -/
def cornerRegion (ℓ : ℝ →ᵃ[ℝ] ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ≤ c ∧ z 1 ≤ ℓ (z 0)}

lemma cornerRegion_def (ℓ : ℝ →ᵃ[ℝ] ℝ) (c : ℝ) :
    cornerRegion ℓ c = {z | z 0 ≤ c ∧ z 1 ≤ ℓ (z 0)} := by rfl

@[simp]
lemma mem_cornerRegion_iff {ℓ : ℝ →ᵃ[ℝ] ℝ} {c : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ cornerRegion ℓ c ↔ z 0 ≤ c ∧ z 1 ≤ ℓ (z 0) := by rfl

lemma cornerRegion_mono (ℓ : ℝ →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a ≤ b) :
    cornerRegion ℓ a ⊆ cornerRegion ℓ b :=
  fun _ ⟨hxa, hy⟩ ↦ ⟨hxa.trans hab, hy⟩

/-- Corner discrepancy bound: when `q : Fin n → ℝ²` is ordered by its first coordinate and every
prefix halfplane trace has discrepancy at most `B`, every corner `Γ(ℓ, c)` satisfies
`|setColoringSum q χ (cornerRegion ℓ c)| ≤ B`. -/
theorem abs_setColoringSum_cornerRegion_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    (ℓ : ℝ →ᵃ[ℝ] ℝ) (c : ℝ) :
    |setColoringSum q χ (cornerRegion ℓ c)| ≤ B :=
  abs_setColoringSum_downward_halfplane_le hχ (fun _ _ hab hbc ↦ hab.trans hbc) hq
    (isHalfplane_le_affineMap ℓ)

/-- The *interfix strip* `{(x, y) ∈ ℝ² | a < x ≤ b ∧ y ≤ ℓ(x)}` below a nonvertical affine line
`y = ℓ(x)` and between the vertical lines `x = a` and `x = b`. -/
def interfixRegion (ℓ : ℝ →ᵃ[ℝ] ℝ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | a < z 0 ∧ z 0 ≤ b ∧ z 1 ≤ ℓ (z 0)}

lemma interfixRegion_def (ℓ : ℝ →ᵃ[ℝ] ℝ) (a b : ℝ) :
    interfixRegion ℓ a b = {z | a < z 0 ∧ z 0 ≤ b ∧ z 1 ≤ ℓ (z 0)} := by rfl

@[simp]
lemma mem_interfixRegion_iff {ℓ : ℝ →ᵃ[ℝ] ℝ} {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ interfixRegion ℓ a b ↔ a < z 0 ∧ z 0 ≤ b ∧ z 1 ≤ ℓ (z 0) := by rfl

/-- Exact set-difference identity `interfixRegion ℓ a b = cornerRegion ℓ b \ cornerRegion ℓ a`. -/
theorem interfixRegion_eq_diff_cornerRegion (ℓ : ℝ →ᵃ[ℝ] ℝ) (a b : ℝ) :
    interfixRegion ℓ a b = cornerRegion ℓ b \ cornerRegion ℓ a := by
  ext z
  simp only [mem_interfixRegion_iff, mem_sdiff, mem_cornerRegion_iff]
  exact ⟨fun ⟨ha, hb, hy⟩ ↦ ⟨⟨hb, hy⟩, fun ⟨hza, _⟩ ↦ not_le.mpr ha hza⟩,
    fun ⟨⟨hb, hy⟩, hna⟩ ↦ ⟨lt_of_not_ge fun hza ↦ hna ⟨hza, hy⟩, hb, hy⟩⟩

/-- Interfix discrepancy bound: when `q : Fin n → ℝ²` is ordered by its first coordinate and every
prefix halfplane trace has discrepancy at most `B`, every interfix strip satisfies
`|setColoringSum q χ (interfixRegion ℓ a b)| ≤ 2 * B`. -/
theorem abs_setColoringSum_interfixRegion_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    (ℓ : ℝ →ᵃ[ℝ] ℝ) (a b : ℝ) :
    |setColoringSum q χ (interfixRegion ℓ a b)| ≤ 2 * B := by
  have hB : 0 ≤ B := nonneg_of_prefix_bound hχ
  rcases le_or_gt a b with hab | hba
  · rw [interfixRegion_eq_diff_cornerRegion,
      setColoringSum_sdiff_of_subset q χ (cornerRegion_mono ℓ hab)]
    calc |setColoringSum q χ (cornerRegion ℓ b) - setColoringSum q χ (cornerRegion ℓ a)|
        ≤ |setColoringSum q χ (cornerRegion ℓ b)| +
            |setColoringSum q χ (cornerRegion ℓ a)| := abs_sub _ _
      _ ≤ B + B := add_le_add (abs_setColoringSum_cornerRegion_le hq hχ ℓ b)
            (abs_setColoringSum_cornerRegion_le hq hχ ℓ a)
      _ = 2 * B := by ring
  · have hemp : interfixRegion ℓ a b = ∅ := by
      ext z
      simp only [mem_interfixRegion_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ha, hb, _⟩
      linarith
    rw [hemp]
    have h0 : setColoringSum q χ ∅ = 0 := by
      classical
      rw [setColoringSum_eq_sum_filter]
      simp
    rw [h0, abs_zero]
    linarith

private lemma abs_setColoringSum_closedX_strip_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P) {a b : ℝ} (hab : a ≤ b) :
    |setColoringSum q χ {z | a ≤ z 0 ∧ z 0 ≤ b ∧ z ∈ P}| ≤ 2 * B := by
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ b ∧ z ∈ P}
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 < a ∧ z ∈ P}
  have hsub : S₁ ⊆ S₂ := fun _ ⟨hxa, hP'⟩ ↦ ⟨hxa.le.trans hab, hP'⟩
  have hdiff : {z | a ≤ z 0 ∧ z 0 ≤ b ∧ z ∈ P} = S₂ \ S₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_sdiff, S₂, S₁]
    exact ⟨fun ⟨ha, hb, hp⟩ ↦ ⟨⟨hb, hp⟩, fun ⟨hlt, _⟩ ↦ not_le.mpr hlt ha⟩,
      fun ⟨⟨hb, hp⟩, hna⟩ ↦ ⟨le_of_not_gt fun hlt ↦ hna ⟨hlt, hp⟩, hb, hp⟩⟩
  rw [hdiff, setColoringSum_sdiff_of_subset q χ hsub]
  have h₂ := abs_setColoringSum_downward_halfplane_le (xPred := fun x ↦ x ≤ b) hχ
    (fun _ _ hxy hy ↦ hxy.trans hy) hq hP
  have h₁ := abs_setColoringSum_downward_halfplane_le (xPred := fun x ↦ x < a) hχ
    (fun _ _ hxy hy ↦ lt_of_le_of_lt hxy hy) hq hP
  calc |setColoringSum q χ S₂ - setColoringSum q χ S₁|
      ≤ |setColoringSum q χ S₂| + |setColoringSum q χ S₁| := abs_sub _ _
    _ ≤ B + B := add_le_add h₂ h₁
    _ = 2 * B := by ring

private lemma abs_setColoringSum_halfOpenX_strip_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P) {a b : ℝ} (hab : a ≤ b) :
    |setColoringSum q χ {z | a < z 0 ∧ z 0 ≤ b ∧ z ∈ P}| ≤ 2 * B := by
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ b ∧ z ∈ P}
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ a ∧ z ∈ P}
  have hsub : S₁ ⊆ S₂ := fun _ ⟨hxa, hP'⟩ ↦ ⟨hxa.trans hab, hP'⟩
  have hdiff : {z | a < z 0 ∧ z 0 ≤ b ∧ z ∈ P} = S₂ \ S₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_sdiff, S₂, S₁]
    exact ⟨fun ⟨ha, hb, hp⟩ ↦ ⟨⟨hb, hp⟩, fun ⟨hle, _⟩ ↦ not_lt.mpr hle ha⟩,
      fun ⟨⟨hb, hp⟩, hna⟩ ↦ ⟨lt_of_not_ge fun hle ↦ hna ⟨hle, hp⟩, hb, hp⟩⟩
  rw [hdiff, setColoringSum_sdiff_of_subset q χ hsub]
  have h₂ := abs_setColoringSum_downward_halfplane_le (xPred := fun x ↦ x ≤ b) hχ
    (fun _ _ hxy hy ↦ hxy.trans hy) hq hP
  have h₁ := abs_setColoringSum_downward_halfplane_le (xPred := fun x ↦ x ≤ a) hχ
    (fun _ _ hxy hy ↦ hxy.trans hy) hq hP
  calc |setColoringSum q χ S₂ - setColoringSum q χ S₁|
      ≤ |setColoringSum q χ S₂| + |setColoringSum q χ S₁| := abs_sub _ _
    _ ≤ B + B := add_le_add h₂ h₁
    _ = 2 * B := by ring

/-! ### 3. Three-Point Convex Hulls and Triangles with a Vertical Side -/

/-- Barycentric characterization of membership in the convex hull of three vectors over `ℝ`. -/
lemma mem_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p₁ p₂ p₃ x : E} :
    x ∈ convexHull ℝ {p₁, p₂, p₃} ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = x := by
  let S : Set E := {y | ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
    w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = y}
  constructor
  · intro hx
    have hsub : ({p₁, p₂, p₃} : Set E) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum_a, rfl⟩
        y₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsum_b, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * b₁, u * a₂ + v * b₂, u * a₃ + v * b₃,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · calc (u * a₁ + v * b₁) + (u * a₂ + v * b₂) + (u * a₃ + v * b₃)
            = u * (a₁ + a₂ + a₃) + v * (b₁ + b₂ + b₃) := by ring
          _ = u * 1 + v * 1 := by rw [hsum_a, hsum_b]
          _ = 1 := by linarith
      · module
    exact convexHull_min hsub hconv hx
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hp₁ : p₁ ∈ convexHull ℝ {p₁, p₂, p₃} := subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ convexHull ℝ {p₁, p₂, p₃} := subset_convexHull ℝ _ (by simp)
    have hp₃ : p₃ ∈ convexHull ℝ {p₁, p₂, p₃} := subset_convexHull ℝ _ (by simp)
    have hcvx := convex_convexHull ℝ ({p₁, p₂, p₃} : Set E)
    by_cases hw12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₃1 : w₃ = 1 := by linarith
      simpa [hw₁0, hw₂0, hw₃1] using hp₃
    · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      have hmid : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈
          convexHull ℝ {p₁, p₂, p₃} := by
        refine hcvx hp₁ hp₂ (by positivity) (by positivity) ?_
        field_simp [hw12_pos.ne']
      have hcomb := hcvx hmid hp₃ (a := w₁ + w₂) (b := w₃) (by linarith) hw₃ hsum
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ =
          w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12_pos.ne',
          mul_div_cancel₀ _ hw12_pos.ne', add_assoc]
      rwa [heq] at hcomb

/-- Affine line `ℓ : ℝ →ᵃ[ℝ] ℝ` interpolating `(x₁, y₁)` and `(x₂, y₂)` when `x₁ ≠ x₂`. -/
private def secantLine (x₁ y₁ x₂ y₂ : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := y₁ + (y₂ - y₁) / (x₂ - x₁) * (x - x₁)
  linear := ((y₂ - y₁) / (x₂ - x₁)) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

private lemma secantLine_apply (x₁ y₁ x₂ y₂ x : ℝ) :
    secantLine x₁ y₁ x₂ y₂ x = y₁ + (y₂ - y₁) / (x₂ - x₁) * (x - x₁) := by rfl

private lemma convexHull_vertical_collinear_eq {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    {a : ℝ} (h₁ : p₁ 0 = a) (h₂ : p₂ 0 = a) (h₃ : p₃ 0 = a) :
    convexHull ℝ {p₁, p₂, p₃} =
      {z | a ≤ z 0 ∧ z 0 ≤ a ∧ min (p₁ 1) (min (p₂ 1) (p₃ 1)) ≤ z 1 ∧
        z 1 ≤ max (p₁ 1) (max (p₂ 1) (p₃ 1))} := by
  set yMin := min (p₁ 1) (min (p₂ 1) (p₃ 1))
  set yMax := max (p₁ 1) (max (p₂ 1) (p₃ 1))
  ext z
  rw [mem_convexHull_triple_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hz0 : (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 0 = a := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁, h₂, h₃]
      calc w₁ * a + w₂ * a + w₃ * a = (w₁ + w₂ + w₃) * a := by ring
        _ = a := by rw [hsum, one_mul]
    have hz1 : (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 1 = w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * p₃ 1 := by
      simp [smul_eq_mul]
    have hmin₁ : yMin ≤ p₁ 1 := min_le_left _ _
    have hmin₂ : yMin ≤ p₂ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hmin₃ : yMin ≤ p₃ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hmax₁ : p₁ 1 ≤ yMax := le_max_left _ _
    have hmax₂ : p₂ 1 ≤ yMax := (le_max_left _ _).trans (le_max_right _ _)
    have hmax₃ : p₃ 1 ≤ yMax := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hz0.ge, hz0.le, ?_, ?_⟩
    · rw [hz1]
      calc yMin = (w₁ + w₂ + w₃) * yMin := by rw [hsum, one_mul]
        _ = w₁ * yMin + w₂ * yMin + w₃ * yMin := by ring
        _ ≤ w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * p₃ 1 := add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hmin₁ hw₁)
              (mul_le_mul_of_nonneg_left hmin₂ hw₂))
            (mul_le_mul_of_nonneg_left hmin₃ hw₃)
    · rw [hz1]
      calc w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * p₃ 1
          ≤ w₁ * yMax + w₂ * yMax + w₃ * yMax := add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hmax₁ hw₁)
              (mul_le_mul_of_nonneg_left hmax₂ hw₂))
            (mul_le_mul_of_nonneg_left hmax₃ hw₃)
        _ = (w₁ + w₂ + w₃) * yMax := by ring
        _ = yMax := by rw [hsum, one_mul]
  · rintro ⟨hza₁, hza₂, hzMin, hzMax⟩
    have hz0 : z 0 = a := le_antisymm hza₂ hza₁
    have hexMin : (p₁ 1 = yMin ∨ p₂ 1 = yMin ∨ p₃ 1 = yMin) := by
      rcases min_choice (p₁ 1) (min (p₂ 1) (p₃ 1)) with h | h
      · exact Or.inl h.symm
      · rcases min_choice (p₂ 1) (p₃ 1) with h' | h'
        · exact Or.inr (Or.inl (h.trans h').symm)
        · exact Or.inr (Or.inr (h.trans h').symm)
    have hexMax : (p₁ 1 = yMax ∨ p₂ 1 = yMax ∨ p₃ 1 = yMax) := by
      rcases max_choice (p₁ 1) (max (p₂ 1) (p₃ 1)) with h | h
      · exact Or.inl h.symm
      · rcases max_choice (p₂ 1) (p₃ 1) with h' | h'
        · exact Or.inr (Or.inl (h.trans h').symm)
        · exact Or.inr (Or.inr (h.trans h').symm)
    obtain ⟨u, hu_mem, hu0, hu1⟩ :
        ∃ u ∈ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))), u 0 = a ∧ u 1 = yMin := by
      rcases hexMin with h | h | h
      · exact ⟨p₁, by simp, h₁, h⟩
      · exact ⟨p₂, by simp, h₂, h⟩
      · exact ⟨p₃, by simp, h₃, h⟩
    obtain ⟨v, hv_mem, hv0, hv1⟩ :
        ∃ v ∈ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))), v 0 = a ∧ v 1 = yMax := by
      rcases hexMax with h | h | h
      · exact ⟨p₁, by simp, h₁, h⟩
      · exact ⟨p₂, by simp, h₂, h⟩
      · exact ⟨p₃, by simp, h₃, h⟩
    have huv_sub : convexHull ℝ {u, v} ⊆ convexHull ℝ {p₁, p₂, p₃} :=
      convexHull_mono (by intro w hw; rcases hw with rfl | rfl <;> assumption)
    rw [← mem_convexHull_triple_iff]
    apply huv_sub
    rcases eq_or_lt_of_le (hzMin.trans hzMax) with heq | hlt
    · have hzu : z = u := ext_fin2 (hz0.trans hu0.symm) (by linarith)
      rw [hzu]
      exact subset_convexHull ℝ _ (by simp)
    · set t : ℝ := (z 1 - yMin) / (yMax - yMin)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : 0 ≤ 1 - t := by
        have hle : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hcomb : (1 - t) • u + t • v = z := by
        refine ext_fin2 ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hv0, hz0]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1, t]
          have hden : yMax - yMin ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hden]
          ring
      rw [← hcomb]
      exact (convex_convexHull ℝ {u, v})
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ht1 ht0 (by ring)

private lemma convexHull_verticalSide_noncollinear_eq {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (h₁ : p₁ 0 = a) (h₂ : p₂ 0 = a) (hq : q 0 = b)
    (hy : p₁ 1 ≤ p₂ 1) (hab_ne : a ≠ b) :
    convexHull ℝ {p₁, p₂, q} =
      {z | min a b ≤ z 0 ∧ z 0 ≤ max a b ∧ secantLine a (p₁ 1) b (q 1) (z 0) ≤ z 1 ∧
        z 1 ≤ secantLine a (p₂ 1) b (q 1) (z 0)} ∧
      ∀ x ∈ Set.Icc (min a b) (max a b),
        secantLine a (p₁ 1) b (q 1) x ≤ secantLine a (p₂ 1) b (q 1) x := by
  let ℓ₁ := secantLine a (p₁ 1) b (q 1)
  let ℓ₂ := secantLine a (p₂ 1) b (q 1)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab_ne.symm
  have h_ident : ∀ y₀ x : ℝ, secantLine a y₀ b (q 1) x =
      (b - x) / (b - a) * y₀ + (x - a) / (b - a) * q 1 := by
    intro y₀ x
    rw [secantLine_apply]
    field_simp [hba]
    ring
  have hcoeff_in_Icc : ∀ x ∈ Set.Icc (min a b) (max a b),
      0 ≤ (b - x) / (b - a) ∧ 0 ≤ (x - a) / (b - a) := by
    rintro x ⟨hlo, hhi⟩
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · rw [min_eq_left hlt.le] at hlo
      rw [max_eq_right hlt.le] at hhi
      exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
    · rw [min_eq_right hgt.le] at hlo
      rw [max_eq_left hgt.le] at hhi
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        div_nonneg_of_nonpos (by linarith) (by linarith)⟩
  have horder : ∀ x ∈ Set.Icc (min a b) (max a b), ℓ₁ x ≤ ℓ₂ x := by
    intro x hx
    dsimp only [ℓ₁, ℓ₂]
    rw [h_ident (p₁ 1) x, h_ident (p₂ 1) x]
    have hc := (hcoeff_in_Icc x hx).1
    nlinarith
  refine ⟨?_, horder⟩
  ext z
  rw [mem_convexHull_triple_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hw12 : w₁ + w₂ = 1 - w₃ := by linarith
    have hz0 : (w₁ • p₁ + w₂ • p₂ + w₃ • q) 0 = (w₁ + w₂) * a + w₃ * b := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁, h₂, hq]
      ring
    have hz1 : (w₁ • p₁ + w₂ • p₂ + w₃ • q) 1 = w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * q 1 := by
      simp [smul_eq_mul]
    have hmin_a : min a b ≤ a := min_le_left a b
    have hmin_b : min a b ≤ b := min_le_right a b
    have hmax_a : a ≤ max a b := le_max_left a b
    have hmax_b : b ≤ max a b := le_max_right a b
    have hlo : min a b ≤ (w₁ • p₁ + w₂ • p₂ + w₃ • q) 0 := by
      rw [hz0]
      calc min a b = ((w₁ + w₂) + w₃) * min a b := by rw [hw12]; ring
        _ = (w₁ + w₂) * min a b + w₃ * min a b := by ring
        _ ≤ (w₁ + w₂) * a + w₃ * b := add_le_add
            (mul_le_mul_of_nonneg_left hmin_a (by linarith))
            (mul_le_mul_of_nonneg_left hmin_b hw₃)
    have hhi : (w₁ • p₁ + w₂ • p₂ + w₃ • q) 0 ≤ max a b := by
      rw [hz0]
      calc (w₁ + w₂) * a + w₃ * b
          ≤ (w₁ + w₂) * max a b + w₃ * max a b := add_le_add
            (mul_le_mul_of_nonneg_left hmax_a (by linarith))
            (mul_le_mul_of_nonneg_left hmax_b hw₃)
        _ = ((w₁ + w₂) + w₃) * max a b := by ring
        _ = max a b := by rw [hw12]; ring
    have hℓ₁ : ℓ₁ ((w₁ • p₁ + w₂ • p₂ + w₃ • q) 0) = (w₁ + w₂) * p₁ 1 + w₃ * q 1 := by
      dsimp only [ℓ₁]
      rw [hz0, secantLine_apply, hw12]
      field_simp [hba]
      ring
    have hℓ₂ : ℓ₂ ((w₁ • p₁ + w₂ • p₂ + w₃ • q) 0) = (w₁ + w₂) * p₂ 1 + w₃ * q 1 := by
      dsimp only [ℓ₂]
      rw [hz0, secantLine_apply, hw12]
      field_simp [hba]
      ring
    refine ⟨hlo, hhi, ?_, ?_⟩
    · rw [hℓ₁, hz1]; nlinarith
    · rw [hℓ₂, hz1]; nlinarith
  · rintro ⟨hlo, hhi, hz₁, hz₂⟩
    obtain ⟨ht1, ht0⟩ := hcoeff_in_Icc (z 0) ⟨hlo, hhi⟩
    set t : ℝ := (z 0 - a) / (b - a)
    have h1t_eq : 1 - t = (b - z 0) / (b - a) := by
      dsimp [t]; field_simp [hba]; ring
    have ht1' : 0 ≤ 1 - t := h1t_eq ▸ ht1
    have hℓ₁_eq : ℓ₁ (z 0) = (1 - t) * p₁ 1 + t * q 1 := by
      dsimp only [ℓ₁, t]; rw [secantLine_apply]; ring
    have hℓ₂_eq : ℓ₂ (z 0) = (1 - t) * p₂ 1 + t * q 1 := by
      dsimp only [ℓ₂, t]; rw [secantLine_apply]; ring
    rcases eq_or_lt_of_le (hz₁.trans hz₂) with heq | hlt
    · refine ⟨1 - t, 0, t, ht1', le_rfl, ht0, by ring, ?_⟩
      refine ext_fin2 ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁, h₂, hq, t]
        field_simp [hba]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hz1_eq : z 1 = ℓ₁ (z 0) := le_antisymm (hz₂.trans_eq heq.symm) hz₁
        linarith [hℓ₁_eq, hz1_eq]
    · set s : ℝ := (z 1 - ℓ₁ (z 0)) / (ℓ₂ (z 0) - ℓ₁ (z 0))
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hz₁) (sub_pos.mpr hlt).le
      have hs1 : 0 ≤ 1 - s := by
        have hle : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hz₂ _)
        linarith
      refine ⟨(1 - t) * (1 - s), (1 - t) * s, t,
        by positivity, by positivity, ht0, by ring, ?_⟩
      refine ext_fin2 ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁, h₂, hq]
        calc (1 - t) * (1 - s) * a + (1 - t) * s * a + t * b
            = (1 - t) * a + t * b := by ring
          _ = z 0 := by dsimp [t]; field_simp [hba]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hden : ℓ₂ (z 0) - ℓ₁ (z 0) ≠ 0 := (sub_pos.mpr hlt).ne'
        calc (1 - t) * (1 - s) * p₁ 1 + (1 - t) * s * p₂ 1 + t * q 1
            = (1 - s) * ((1 - t) * p₁ 1 + t * q 1) + s * ((1 - t) * p₂ 1 + t * q 1) := by ring
          _ = (1 - s) * ℓ₁ (z 0) + s * ℓ₂ (z 0) := by rw [← hℓ₁_eq, ← hℓ₂_eq]
          _ = z 1 := by dsimp [s]; field_simp [hden]; ring

/-- A planar subset `T ⊆ ℝ²` is a *triangle with a vertical side* if `T = convexHull ℝ {p₁, p₂, q}`
for three points `p₁, p₂, q ∈ ℝ²` of which `p₁` and `p₂` share the same first coordinate
(`p₁ 0 = p₂ 0`). -/
def HasVerticalSide (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p₁ p₂ q : EuclideanSpace ℝ (Fin 2), p₁ 0 = p₂ 0 ∧ T = convexHull ℝ {p₁, p₂, q}

lemma hasVerticalSide_def (T : Set (EuclideanSpace ℝ (Fin 2))) :
    HasVerticalSide T =
      ∃ p₁ p₂ q : EuclideanSpace ℝ (Fin 2), p₁ 0 = p₂ 0 ∧ T = convexHull ℝ {p₁, p₂, q} := by rfl

@[simp]
lemma hasVerticalSide_iff {T : Set (EuclideanSpace ℝ (Fin 2))} :
    HasVerticalSide T ↔
      ∃ p₁ p₂ q : EuclideanSpace ℝ (Fin 2), p₁ 0 = p₂ 0 ∧ T = convexHull ℝ {p₁, p₂, q} := by rfl

/-- Every triangle with a vertical side is a planar triangle (`IsTriangle`). -/
lemma HasVerticalSide.isTriangle {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : HasVerticalSide T) :
    IsTriangle T := by
  rcases hT with ⟨p₁, p₂, q, _, rfl⟩
  exact isTriangle_convexHull p₁ p₂ q

private lemma abs_setColoringSum_between_lines_closed_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {a b : ℝ} (hab : a ≤ b) (ℓ₁ ℓ₂ : ℝ →ᵃ[ℝ] ℝ)
    (hord : ∀ x ∈ Set.Icc a b, ℓ₁ x ≤ ℓ₂ x) :
    |setColoringSum q χ {z | a ≤ z 0 ∧ z 0 ≤ b ∧ ℓ₁ (z 0) ≤ z 1 ∧ z 1 ≤ ℓ₂ (z 0)}| ≤ 4 * B := by
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | a ≤ z 0 ∧ z 0 ≤ b ∧ z 1 ≤ ℓ₂ (z 0)}
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | a ≤ z 0 ∧ z 0 ≤ b ∧ z 1 < ℓ₁ (z 0)}
  have hsub : U₁ ⊆ U₂ := fun z ⟨ha, hb, hlt⟩ ↦ ⟨ha, hb, hlt.le.trans (hord (z 0) ⟨ha, hb⟩)⟩
  have hdiff : {z | a ≤ z 0 ∧ z 0 ≤ b ∧ ℓ₁ (z 0) ≤ z 1 ∧ z 1 ≤ ℓ₂ (z 0)} = U₂ \ U₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_sdiff, U₂, U₁]
    exact ⟨fun ⟨ha, hb, h₁, h₂⟩ ↦ ⟨⟨ha, hb, h₂⟩, fun ⟨_, _, hlt⟩ ↦ not_le.mpr hlt h₁⟩,
      fun ⟨⟨ha, hb, h₂⟩, hna⟩ ↦ ⟨ha, hb, le_of_not_gt fun hlt ↦ hna ⟨ha, hb, hlt⟩, h₂⟩⟩
  rw [hdiff, setColoringSum_sdiff_of_subset q χ hsub]
  have h₂ := abs_setColoringSum_closedX_strip_le hq hχ (isHalfplane_le_affineMap ℓ₂) hab
  have h₁ := abs_setColoringSum_closedX_strip_le hq hχ (isHalfplane_lt_affineMap ℓ₁) hab
  calc |setColoringSum q χ U₂ - setColoringSum q χ U₁|
      ≤ |setColoringSum q χ U₂| + |setColoringSum q χ U₁| := abs_sub _ _
    _ ≤ 2 * B + 2 * B := add_le_add h₂ h₁
    _ = 4 * B := by ring

private lemma abs_setColoringSum_between_lines_halfOpen_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {a b : ℝ} (hab : a ≤ b) (ℓ₁ ℓ₂ : ℝ →ᵃ[ℝ] ℝ)
    (hord : ∀ x ∈ Set.Icc a b, ℓ₁ x ≤ ℓ₂ x) :
    |setColoringSum q χ {z | a < z 0 ∧ z 0 ≤ b ∧ ℓ₁ (z 0) ≤ z 1 ∧ z 1 ≤ ℓ₂ (z 0)}| ≤ 4 * B := by
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | a < z 0 ∧ z 0 ≤ b ∧ z 1 ≤ ℓ₂ (z 0)}
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | a < z 0 ∧ z 0 ≤ b ∧ z 1 < ℓ₁ (z 0)}
  have hsub : U₁ ⊆ U₂ := fun z ⟨ha, hb, hlt⟩ ↦ ⟨ha, hb, hlt.le.trans (hord (z 0) ⟨ha.le, hb⟩)⟩
  have hdiff : {z | a < z 0 ∧ z 0 ≤ b ∧ ℓ₁ (z 0) ≤ z 1 ∧ z 1 ≤ ℓ₂ (z 0)} = U₂ \ U₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_sdiff, U₂, U₁]
    exact ⟨fun ⟨ha, hb, h₁, h₂⟩ ↦ ⟨⟨ha, hb, h₂⟩, fun ⟨_, _, hlt⟩ ↦ not_le.mpr hlt h₁⟩,
      fun ⟨⟨ha, hb, h₂⟩, hna⟩ ↦ ⟨ha, hb, le_of_not_gt fun hlt ↦ hna ⟨ha, hb, hlt⟩, h₂⟩⟩
  rw [hdiff, setColoringSum_sdiff_of_subset q χ hsub]
  have h₂ := abs_setColoringSum_halfOpenX_strip_le hq hχ (isHalfplane_le_affineMap ℓ₂) hab
  have h₁ := abs_setColoringSum_halfOpenX_strip_le hq hχ (isHalfplane_lt_affineMap ℓ₁) hab
  calc |setColoringSum q χ U₂ - setColoringSum q χ U₁|
      ≤ |setColoringSum q χ U₂| + |setColoringSum q χ U₁| := abs_sub _ _
    _ ≤ 2 * B + 2 * B := add_le_add h₂ h₁
    _ = 4 * B := by ring

private lemma abs_setColoringSum_verticalSide_ordered_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {p₁ p₂ r : EuclideanSpace ℝ (Fin 2)} (hvert : p₁ 0 = p₂ 0) (hy : p₁ 1 ≤ p₂ 1) :
    |setColoringSum q χ (convexHull ℝ {p₁, p₂, r})| ≤ 4 * B := by
  by_cases heq : p₁ 0 = r 0
  · have hEq := convexHull_vertical_collinear_eq rfl hvert.symm heq.symm
    rw [hEq]
    let ℓ₁ : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (min (p₁ 1) (min (p₂ 1) (r 1)))
    let ℓ₂ : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (max (p₁ 1) (max (p₂ 1) (r 1)))
    have hord : ∀ x ∈ Set.Icc (p₁ 0) (p₁ 0), ℓ₁ x ≤ ℓ₂ x := fun _ _ ↦
      (min_le_left _ _).trans (le_max_left _ _)
    exact abs_setColoringSum_between_lines_closed_le hq hχ le_rfl ℓ₁ ℓ₂ hord
  · obtain ⟨hEq, hord⟩ := convexHull_verticalSide_noncollinear_eq rfl hvert.symm rfl hy heq
    rw [hEq]
    exact abs_setColoringSum_between_lines_closed_le hq hχ (min_le_max) _ _ hord

/-- Discrepancy bound for triangles with a vertical side: when `q : Fin n → ℝ²` is ordered by its
first coordinate and every prefix halfplane trace has discrepancy at most `B`, every triangle `T`
with `HasVerticalSide T` satisfies `|setColoringSum q χ T| ≤ 4 * B`. -/
theorem abs_setColoringSum_of_hasVerticalSide {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : HasVerticalSide T) :
    |setColoringSum q χ T| ≤ 4 * B := by
  rcases hT with ⟨p₁, p₂, r, hvert, rfl⟩
  rcases le_total (p₁ 1) (p₂ 1) with hy | hy
  · exact abs_setColoringSum_verticalSide_ordered_le hq hχ hvert hy
  · have hswap : ({p₁, p₂, r} : Set (EuclideanSpace ℝ (Fin 2))) = {p₂, p₁, r} := by
      ext z; simp [or_left_comm]
    rw [hswap]
    exact abs_setColoringSum_verticalSide_ordered_le hq hχ hvert.symm hy

/-- Discrepancy bound for the strict right-of-vertical-side slice
`convexHull ℝ {p₁, p₂, r} ∩ {z | p₁ 0 < z 0}` when `p₁ 0 = p₂ 0 ≤ r 0`. -/
theorem abs_setColoringSum_leftVertical_strict_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {p₁ p₂ r : EuclideanSpace ℝ (Fin 2)} (hvert : p₁ 0 = p₂ 0) (hr : p₁ 0 ≤ r 0) :
    |setColoringSum q χ (convexHull ℝ {p₁, p₂, r} ∩ {z | p₁ 0 < z 0})| ≤ 4 * B := by
  have hB : 0 ≤ B := nonneg_of_prefix_bound hχ
  have h_ord : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2), u₁ 0 = u₂ 0 → u₁ 0 ≤ r 0 → u₁ 1 ≤ u₂ 1 →
      |setColoringSum q χ (convexHull ℝ {u₁, u₂, r} ∩ {z | u₁ 0 < z 0})| ≤ 4 * B := by
    intro u₁ u₂ hu hr' hy
    rcases eq_or_lt_of_le hr' with heq | hlt
    · have hEq := convexHull_vertical_collinear_eq rfl hu.symm heq.symm
      have hemp : convexHull ℝ {u₁, u₂, r} ∩ {z | u₁ 0 < z 0} = ∅ := by
        ext z
        rw [Set.mem_inter_iff, hEq]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hle, _, _⟩, hgt⟩
        linarith
      rw [hemp]
      have h0 : setColoringSum q χ ∅ = 0 := by
        classical
        rw [setColoringSum_eq_sum_filter]; simp
      rw [h0, abs_zero]
      linarith
    · obtain ⟨hEq, hord⟩ := convexHull_verticalSide_noncollinear_eq rfl hu.symm rfl hy hlt.ne
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at hEq hord
      have hset : convexHull ℝ {u₁, u₂, r} ∩ {z | u₁ 0 < z 0} =
          {z | u₁ 0 < z 0 ∧ z 0 ≤ r 0 ∧ secantLine (u₁ 0) (u₁ 1) (r 0) (r 1) (z 0) ≤ z 1 ∧
            z 1 ≤ secantLine (u₁ 0) (u₂ 1) (r 0) (r 1) (z 0)} := by
        ext z
        rw [Set.mem_inter_iff, hEq]
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, hb, h₁, h₂⟩, ha⟩ ↦ ⟨ha, hb, h₁, h₂⟩,
          fun ⟨ha, hb, h₁, h₂⟩ ↦ ⟨⟨ha.le, hb, h₁, h₂⟩, ha⟩⟩
      rw [hset]
      exact abs_setColoringSum_between_lines_halfOpen_le hq hχ hlt.le _ _ hord
  rcases le_total (p₁ 1) (p₂ 1) with hy | hy
  · exact h_ord p₁ p₂ hvert hr hy
  · have hswap : ({p₁, p₂, r} : Set (EuclideanSpace ℝ (Fin 2))) = {p₂, p₁, r} := by
      ext z; simp [or_left_comm]
    rw [hswap, hvert]
    exact h_ord p₂ p₁ hvert.symm (hvert ▸ hr) hy

end

end Papers.arxiv_2610_00375
