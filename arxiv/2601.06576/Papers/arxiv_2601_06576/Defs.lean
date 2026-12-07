module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Geetika Gudwani,
   Mohammadi El Hamdoui, "Commutativity criteria for prime rings with involution via pairs of
   endomorphisms", arXiv:2601.06576v2 (arXiv:2601.06576), https://arxiv.org/abs/2601.06576.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Algebra.Ring.Center
import Mathlib.Tactic.Abel

/-!
# Central `⋆`-Identities `(A₁)`–`(A₄)` and Algebraic Helper API

Defines the four central `⋆`-identities `(A₁)`–`(A₄)` for pairs of non-unital ring
endomorphisms `g₁ g₂ : R →ₙ+* R` on an associative (possibly non-unital) `⋆`-ring `R`, together
with their polarization identities, central-element arithmetic, and self-adjoint / skew-adjoint
central scaling lemmas used throughout the paper formalization. All results hold under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06576.CondA1`, `Papers.arxiv_2601_06576.CondA2`,
  `Papers.arxiv_2601_06576.CondA3`, `Papers.arxiv_2601_06576.CondA4`: the central
  `⋆`-identities `(A₁)`–`(A₄)`, with `condA1_def`..`condA4_def`,
  `@[simp, grind =] condA1_iff`..`condA4_iff`, `CondA1.apply`..`CondA4.apply`,
  `CondA1.polarize`..`CondA4.polarize`,
  `CondA1.mul_selfAdjoint_center_mem_center`..`CondA4.mul_selfAdjoint_center_mem_center`, and
  `CondA1.mul_star_sub_star_mul_mem_center`..`CondA4.mul_star_sub_star_mul_mem_center`.
* Central arithmetic and square dichotomy: `zero_mem_center`, `sub_mem_center`,
  `nsmul_mem_center`, `mem_center_comm`, `add_mem_center_right_iff`, `sub_mem_center_right_iff`,
  `eq_or_eq_neg_of_sub_mul_add_eq_zero`, `eq_or_eq_neg_of_add_mul_sub_eq_zero`,
  `eq_or_eq_neg_of_sq_eq_sq_center`, `mul_center_mul_self`.
* Self-adjoint and skew-adjoint central scaling helpers: `star_sub_star`,
  `sub_star_mem_skewAdjoint`, `star_add_star`, `add_star_mem_selfAdjoint`,
  `sub_star_mul_star_sub_star`, `star_sub_star_mul_sub_star`, `star_mul_selfAdjoint`,
  `star_mul_selfAdjoint_center`, `map_star_mul_selfAdjoint`, `map_star_mul_selfAdjoint_center`,
  `mul_selfAdjoint_mul_star`, `star_mul_selfAdjoint_mul`, `star_mul_skewAdjoint`,
  `star_mul_skewAdjoint_center`, `map_star_mul_skewAdjoint`, `map_star_mul_skewAdjoint_center`,
  `mul_skewAdjoint_mul_star`, `star_mul_skewAdjoint_mul`, `star_mul_skewAdjoint_sq`.

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  standing ring and involution conventions (lines 136–143, 199) and central `⋆`-identities
  `(A₁)`–`(A₄)` (lines 170–174).
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Center arithmetic and prime-ring square dichotomy -/

section CenterHelpers

variable {R : Type*} [NonUnitalRing R]

/-- Zero belongs to `Set.center R` in any non-unital ring `R`. -/
theorem zero_mem_center : (0 : R) ∈ Set.center R :=
  Semigroup.mem_center_iff.mpr fun g ↦ by rw [zero_mul, mul_zero]

/-- `Set.center R` is closed under subtraction. -/
theorem sub_mem_center {a b : R} (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) :
    a - b ∈ Set.center R := by
  rw [sub_eq_add_neg]
  exact Set.add_mem_center ha (Set.neg_mem_center hb)

/-- `Set.center R` is closed under natural-number scalar multiplication. -/
theorem nsmul_mem_center (n : ℕ) {a : R} (ha : a ∈ Set.center R) : n • a ∈ Set.center R :=
  Semigroup.mem_center_iff.mpr fun g ↦ by
    rw [mul_smul_comm, Semigroup.mem_center_iff.mp ha g, smul_mul_assoc]

/-- Left-to-right commutation with a central element `z ∈ Set.center R`. -/
theorem mem_center_comm {z : R} (hz : z ∈ Set.center R) (x : R) : z * x = x * z :=
  (Semigroup.mem_center_iff.mp hz x).symm

/-- If `b ∈ Set.center R`, then `a + b ∈ Set.center R` if and only if `a ∈ Set.center R`. -/
theorem add_mem_center_right_iff {a b : R} (hb : b ∈ Set.center R) :
    a + b ∈ Set.center R ↔ a ∈ Set.center R :=
  ⟨fun hab ↦ by simpa only [add_sub_cancel_right] using sub_mem_center hab hb,
    fun ha ↦ Set.add_mem_center ha hb⟩

/-- If `b ∈ Set.center R`, then `a - b ∈ Set.center R` if and only if `a ∈ Set.center R`. -/
theorem sub_mem_center_right_iff {a b : R} (hb : b ∈ Set.center R) :
    a - b ∈ Set.center R ↔ a ∈ Set.center R :=
  ⟨fun hab ↦ by simpa only [sub_add_cancel] using Set.add_mem_center hab hb,
    fun ha ↦ sub_mem_center ha hb⟩

/-- In a prime ring `R`, if `a, b ∈ Set.center R` satisfy `(a - b) * (a + b) = 0`, then
`a = b` or `a = -b`. -/
theorem eq_or_eq_neg_of_sub_mul_add_eq_zero [IsPrimeRing R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) (h : (a - b) * (a + b) = 0) :
    a = b ∨ a = -b := by
  rcases IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero (sub_mem_center ha hb) h with
    hsub | hadd
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)

/-- In a prime ring `R`, if `a, b ∈ Set.center R` satisfy `(a + b) * (a - b) = 0`, then
`a = b` or `a = -b`. -/
theorem eq_or_eq_neg_of_add_mul_sub_eq_zero [IsPrimeRing R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) (h : (a + b) * (a - b) = 0) :
    a = b ∨ a = -b := by
  rcases IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero (Set.add_mem_center ha hb) h
    with hadd | hsub
  · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  · exact Or.inl (sub_eq_zero.mp hsub)

/-- In a prime ring `R`, if `a, b ∈ Set.center R` satisfy `a * a = b * b`, then `a = b` or
`a = -b`. -/
theorem eq_or_eq_neg_of_sq_eq_sq_center [IsPrimeRing R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) (hsq : a * a = b * b) :
    a = b ∨ a = -b := by
  refine eq_or_eq_neg_of_sub_mul_add_eq_zero ha hb ?_
  have hcomm : a * b = b * a := mem_center_comm ha b
  rw [sub_mul, mul_add, mul_add, hcomm, hsq]
  abel

/-- Square scaling `(x * k) * (x * k) = (x * x) * (k * k)` for any central `k`. -/
theorem mul_center_mul_self {x k : R} (hz : k ∈ Set.center R) :
    (x * k) * (x * k) = (x * x) * (k * k) := by
  rw [mul_assoc x k (x * k), ← mul_assoc k x k, mem_center_comm hz x, mul_assoc x k k,
    ← mul_assoc x x (k * k)]

end CenterHelpers

/-! ### 2. Involution, self-adjoint, and skew-adjoint central scaling helpers -/

section StarScaling

variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- `star (x - star x) = -(x - star x)` for every `x : R`. -/
theorem star_sub_star (x : R) : star (x - star x) = -(x - star x) := by
  rw [star_sub, star_star, neg_sub]

/-- Every element `x - star x` is skew-adjoint. -/
theorem sub_star_mem_skewAdjoint (x : R) : x - star x ∈ skewAdjoint R :=
  skewAdjoint.mem_iff.mpr (star_sub_star x)

/-- `star (x + star x) = x + star x` for every `x : R`. -/
theorem star_add_star (x : R) : star (x + star x) = x + star x := by
  rw [star_add, star_star, add_comm]

/-- Every element `x + star x` is self-adjoint. -/
theorem add_star_mem_selfAdjoint (x : R) : x + star x ∈ selfAdjoint R :=
  selfAdjoint.mem_iff.mpr (star_add_star x)

/-- Product of `x - star x` with its adjoint: `(x - star x) * star (x - star x) =
-((x - star x) * (x - star x))`. -/
theorem sub_star_mul_star_sub_star (x : R) :
    (x - star x) * star (x - star x) = -((x - star x) * (x - star x)) := by
  rw [star_sub_star, mul_neg]

/-- Product of the adjoint of `x - star x` with itself: `star (x - star x) * (x - star x) =
-((x - star x) * (x - star x))`. -/
theorem star_sub_star_mul_sub_star (x : R) :
    star (x - star x) * (x - star x) = -((x - star x) * (x - star x)) := by
  rw [star_sub_star, neg_mul]

/-- Adjoint of right multiplication by a self-adjoint element `h ∈ selfAdjoint R`. -/
theorem star_mul_selfAdjoint {x h : R} (hh : h ∈ selfAdjoint R) :
    star (x * h) = h * star x := by
  rw [star_mul, selfAdjoint.mem_iff.mp hh]

/-- Adjoint of right multiplication by a central self-adjoint element `h`. -/
theorem star_mul_selfAdjoint_center {x h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    star (x * h) = star x * h := by
  rw [star_mul_selfAdjoint hh, mem_center_comm hz (star x)]

/-- Endomorphism evaluation on `star (x * h)` for a self-adjoint element `h ∈ selfAdjoint R`. -/
theorem map_star_mul_selfAdjoint (g : R →ₙ+* R) {x h : R} (hh : h ∈ selfAdjoint R) :
    g (star (x * h)) = g h * g (star x) := by
  rw [star_mul_selfAdjoint hh, map_mul]

/-- Endomorphism evaluation on `star (x * h)` for a central self-adjoint element `h`. -/
theorem map_star_mul_selfAdjoint_center (g : R →ₙ+* R) {x h : R}
    (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    g (star (x * h)) = g (star x) * g h := by
  rw [star_mul_selfAdjoint_center hh hz, map_mul]

/-- Norm-trace scaling `(x * h) * star (x * h) = (x * star x) * (h * h)` for central
self-adjoint `h`. -/
theorem mul_selfAdjoint_mul_star {x h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    (x * h) * star (x * h) = (x * star x) * (h * h) := by
  rw [star_mul_selfAdjoint_center hh hz, mul_assoc x h (star x * h),
    ← mul_assoc h (star x) h, mem_center_comm hz (star x), mul_assoc (star x) h h,
    ← mul_assoc x (star x) (h * h)]

/-- Reversed norm-trace scaling `star (x * h) * (x * h) = (star x * x) * (h * h)` for central
self-adjoint `h`. -/
theorem star_mul_selfAdjoint_mul {x h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    star (x * h) * (x * h) = (star x * x) * (h * h) := by
  rw [star_mul_selfAdjoint_center hh hz, mul_assoc (star x) h (x * h),
    ← mul_assoc h x h, mem_center_comm hz x, mul_assoc x h h,
    ← mul_assoc (star x) x (h * h)]

/-- Adjoint of right multiplication by a skew-adjoint element `k ∈ skewAdjoint R`. -/
theorem star_mul_skewAdjoint {x k : R} (hk : k ∈ skewAdjoint R) :
    star (x * k) = -(k * star x) := by
  rw [star_mul, skewAdjoint.mem_iff.mp hk, neg_mul]

/-- Adjoint of right multiplication by a central skew-adjoint element `k`. -/
theorem star_mul_skewAdjoint_center {x k : R} (hk : k ∈ skewAdjoint R) (hz : k ∈ Set.center R) :
    star (x * k) = -(star x * k) := by
  rw [star_mul_skewAdjoint hk, mem_center_comm hz (star x)]

/-- Endomorphism evaluation on `star (x * k)` for a skew-adjoint element `k ∈ skewAdjoint R`. -/
theorem map_star_mul_skewAdjoint (g : R →ₙ+* R) {x k : R} (hk : k ∈ skewAdjoint R) :
    g (star (x * k)) = -(g k * g (star x)) := by
  rw [star_mul_skewAdjoint hk, map_neg, map_mul]

/-- Endomorphism evaluation on `star (x * k)` for a central skew-adjoint element `k`. -/
theorem map_star_mul_skewAdjoint_center (g : R →ₙ+* R) {x k : R}
    (hk : k ∈ skewAdjoint R) (hz : k ∈ Set.center R) :
    g (star (x * k)) = -(g (star x) * g k) := by
  rw [star_mul_skewAdjoint_center hk hz, map_neg, map_mul]

/-- Norm-trace scaling `(x * k) * star (x * k) = -(x * star x) * (k * k)` for central
skew-adjoint `k`. -/
theorem mul_skewAdjoint_mul_star {x k : R} (hk : k ∈ skewAdjoint R) (hz : k ∈ Set.center R) :
    (x * k) * star (x * k) = -(x * star x) * (k * k) := by
  rw [star_mul_skewAdjoint_center hk hz, mul_neg, neg_mul, mul_assoc x k (star x * k),
    ← mul_assoc k (star x) k, mem_center_comm hz (star x), mul_assoc (star x) k k,
    ← mul_assoc x (star x) (k * k)]

/-- Reversed norm-trace scaling `star (x * k) * (x * k) = -(star x * x) * (k * k)` for central
skew-adjoint `k`. -/
theorem star_mul_skewAdjoint_mul {x k : R} (hk : k ∈ skewAdjoint R) (hz : k ∈ Set.center R) :
    star (x * k) * (x * k) = -(star x * x) * (k * k) := by
  rw [star_mul_skewAdjoint_center hk hz, neg_mul, neg_mul, mul_assoc (star x) k (x * k),
    ← mul_assoc k x k, mem_center_comm hz x, mul_assoc x k k,
    ← mul_assoc (star x) x (k * k)]

/-- Adjoint square scaling `star (x * k) * star (x * k) = (star x * star x) * (k * k)` for
central skew-adjoint `k`. -/
theorem star_mul_skewAdjoint_sq {x k : R} (hk : k ∈ skewAdjoint R) (hz : k ∈ Set.center R) :
    star (x * k) * star (x * k) = (star x * star x) * (k * k) := by
  rw [star_mul_skewAdjoint_center hk hz, neg_mul_neg, mul_center_mul_self hz]

end StarScaling

/-! ### 3. The central `⋆`-identities `(A₁)`–`(A₄)` and their polarization API -/

section Identities

variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- Central `⋆`-identity `(A₁)`: for every `x : R`, `g₁ x * g₂ (star x) - x * star x` lies
in `Set.center R`. -/
def CondA1 (g₁ g₂ : R →ₙ+* R) : Prop :=
  ∀ x : R, g₁ x * g₂ (star x) - x * star x ∈ Set.center R

/-- Definitional equality for `CondA1`. -/
theorem condA1_def (g₁ g₂ : R →ₙ+* R) :
    CondA1 g₁ g₂ = ∀ x : R, g₁ x * g₂ (star x) - x * star x ∈ Set.center R := by rfl

/-- Pointwise characterization of `CondA1`. -/
@[simp, grind =]
theorem condA1_iff {g₁ g₂ : R →ₙ+* R} :
    CondA1 g₁ g₂ ↔ ∀ x : R, g₁ x * g₂ (star x) - x * star x ∈ Set.center R := Iff.rfl

/-- Applying `CondA1 g₁ g₂` at an element `x : R`. -/
theorem CondA1.apply {g₁ g₂ : R →ₙ+* R} (h : CondA1 g₁ g₂) (x : R) :
    g₁ x * g₂ (star x) - x * star x ∈ Set.center R := h x

/-- Central `⋆`-identity `(A₂)`: for every `x : R`, `g₁ x * g₂ (star x) + x * star x` lies
in `Set.center R`. -/
def CondA2 (g₁ g₂ : R →ₙ+* R) : Prop :=
  ∀ x : R, g₁ x * g₂ (star x) + x * star x ∈ Set.center R

/-- Definitional equality for `CondA2`. -/
theorem condA2_def (g₁ g₂ : R →ₙ+* R) :
    CondA2 g₁ g₂ = ∀ x : R, g₁ x * g₂ (star x) + x * star x ∈ Set.center R := by rfl

/-- Pointwise characterization of `CondA2`. -/
@[simp, grind =]
theorem condA2_iff {g₁ g₂ : R →ₙ+* R} :
    CondA2 g₁ g₂ ↔ ∀ x : R, g₁ x * g₂ (star x) + x * star x ∈ Set.center R := Iff.rfl

/-- Applying `CondA2 g₁ g₂` at an element `x : R`. -/
theorem CondA2.apply {g₁ g₂ : R →ₙ+* R} (h : CondA2 g₁ g₂) (x : R) :
    g₁ x * g₂ (star x) + x * star x ∈ Set.center R := h x

/-- Central `⋆`-identity `(A₃)`: for every `x : R`, `g₁ x * g₂ (star x) - star x * x` lies
in `Set.center R`. -/
def CondA3 (g₁ g₂ : R →ₙ+* R) : Prop :=
  ∀ x : R, g₁ x * g₂ (star x) - star x * x ∈ Set.center R

/-- Definitional equality for `CondA3`. -/
theorem condA3_def (g₁ g₂ : R →ₙ+* R) :
    CondA3 g₁ g₂ = ∀ x : R, g₁ x * g₂ (star x) - star x * x ∈ Set.center R := by rfl

/-- Pointwise characterization of `CondA3`. -/
@[simp, grind =]
theorem condA3_iff {g₁ g₂ : R →ₙ+* R} :
    CondA3 g₁ g₂ ↔ ∀ x : R, g₁ x * g₂ (star x) - star x * x ∈ Set.center R := Iff.rfl

/-- Applying `CondA3 g₁ g₂` at an element `x : R`. -/
theorem CondA3.apply {g₁ g₂ : R →ₙ+* R} (h : CondA3 g₁ g₂) (x : R) :
    g₁ x * g₂ (star x) - star x * x ∈ Set.center R := h x

/-- Central `⋆`-identity `(A₄)`: for every `x : R`, `g₁ x * g₂ (star x) + star x * x` lies
in `Set.center R`. -/
def CondA4 (g₁ g₂ : R →ₙ+* R) : Prop :=
  ∀ x : R, g₁ x * g₂ (star x) + star x * x ∈ Set.center R

/-- Definitional equality for `CondA4`. -/
theorem condA4_def (g₁ g₂ : R →ₙ+* R) :
    CondA4 g₁ g₂ = ∀ x : R, g₁ x * g₂ (star x) + star x * x ∈ Set.center R := by rfl

/-- Pointwise characterization of `CondA4`. -/
@[simp, grind =]
theorem condA4_iff {g₁ g₂ : R →ₙ+* R} :
    CondA4 g₁ g₂ ↔ ∀ x : R, g₁ x * g₂ (star x) + star x * x ∈ Set.center R := Iff.rfl

/-- Applying `CondA4 g₁ g₂` at an element `x : R`. -/
theorem CondA4.apply {g₁ g₂ : R →ₙ+* R} (h : CondA4 g₁ g₂) (x : R) :
    g₁ x * g₂ (star x) + star x * x ∈ Set.center R := h x

/-- Polarization of `(A₁)`: for all `x y : R`,
`g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x ∈ Set.center R`. -/
theorem CondA1.polarize {g₁ g₂ : R →ₙ+* R} (h : CondA1 g₁ g₂) (x y : R) :
    g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x ∈ Set.center R := by
  have hpol := sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  have heq :
      (g₁ (x + y) * g₂ (star (x + y)) - (x + y) * star (x + y)) -
        (g₁ x * g₂ (star x) - x * star x) - (g₁ y * g₂ (star y) - y * star y) =
      g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x := by
    simp only [map_add, star_add, mul_add, add_mul]
    abel
  rwa [heq] at hpol

/-- Polarization of `(A₂)`: for all `x y : R`,
`g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + x * star y + y * star x ∈ Set.center R`. -/
theorem CondA2.polarize {g₁ g₂ : R →ₙ+* R} (h : CondA2 g₁ g₂) (x y : R) :
    g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + x * star y + y * star x ∈ Set.center R := by
  have hpol := sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  have heq :
      (g₁ (x + y) * g₂ (star (x + y)) + (x + y) * star (x + y)) -
        (g₁ x * g₂ (star x) + x * star x) - (g₁ y * g₂ (star y) + y * star y) =
      g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + x * star y + y * star x := by
    simp only [map_add, star_add, mul_add, add_mul]
    abel
  rwa [heq] at hpol

/-- Polarization of `(A₃)`: for all `x y : R`,
`g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x ∈ Set.center R`. -/
theorem CondA3.polarize {g₁ g₂ : R →ₙ+* R} (h : CondA3 g₁ g₂) (x y : R) :
    g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x ∈ Set.center R := by
  have hpol := sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  have heq :
      (g₁ (x + y) * g₂ (star (x + y)) - star (x + y) * (x + y)) -
        (g₁ x * g₂ (star x) - star x * x) - (g₁ y * g₂ (star y) - star y * y) =
      g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x := by
    simp only [map_add, star_add, mul_add, add_mul]
    abel
  rwa [heq] at hpol

/-- Polarization of `(A₄)`: for all `x y : R`,
`g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x ∈ Set.center R`. -/
theorem CondA4.polarize {g₁ g₂ : R →ₙ+* R} (h : CondA4 g₁ g₂) (x y : R) :
    g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x ∈ Set.center R := by
  have hpol := sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  have heq :
      (g₁ (x + y) * g₂ (star (x + y)) + star (x + y) * (x + y)) -
        (g₁ x * g₂ (star x) + star x * x) - (g₁ y * g₂ (star y) + star y * y) =
      g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x := by
    simp only [map_add, star_add, mul_add, add_mul]
    abel
  rwa [heq] at hpol

/-- Evaluating `(A₁)` at a central self-adjoint element `h` yields
`g₁ h * g₂ h ∈ Set.center R`. -/
theorem CondA1.mul_selfAdjoint_center_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA1 g₁ g₂)
    {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    g₁ h * g₂ h ∈ Set.center R := by
  have h1 := hA h
  rw [selfAdjoint.mem_iff.mp hh] at h1
  exact (sub_mem_center_right_iff (Set.mul_mem_center hz hz)).mp h1

/-- Evaluating `(A₂)` at a central self-adjoint element `h` yields
`g₁ h * g₂ h ∈ Set.center R`. -/
theorem CondA2.mul_selfAdjoint_center_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂)
    {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    g₁ h * g₂ h ∈ Set.center R := by
  have h2 := hA h
  rw [selfAdjoint.mem_iff.mp hh] at h2
  exact (add_mem_center_right_iff (Set.mul_mem_center hz hz)).mp h2

/-- Evaluating `(A₃)` at a central self-adjoint element `h` yields
`g₁ h * g₂ h ∈ Set.center R`. -/
theorem CondA3.mul_selfAdjoint_center_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA3 g₁ g₂)
    {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    g₁ h * g₂ h ∈ Set.center R := by
  have h3 := hA h
  rw [selfAdjoint.mem_iff.mp hh] at h3
  exact (sub_mem_center_right_iff (Set.mul_mem_center hz hz)).mp h3

/-- Evaluating `(A₄)` at a central self-adjoint element `h` yields
`g₁ h * g₂ h ∈ Set.center R`. -/
theorem CondA4.mul_selfAdjoint_center_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂)
    {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    g₁ h * g₂ h ∈ Set.center R := by
  have h4 := hA h
  rw [selfAdjoint.mem_iff.mp hh] at h4
  exact (add_mem_center_right_iff (Set.mul_mem_center hz hz)).mp h4

/-- Under `(A₁)`, if `g₁ x * g₂ (star x) ∈ Set.center R` for all `x`, then
`x * star x - star x * x ∈ Set.center R` for all `x`. -/
theorem CondA1.mul_star_sub_star_mul_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA1 g₁ g₂)
    (hc : ∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) (x : R) :
    x * star x - star x * x ∈ Set.center R := by
  have h1 : x * star x ∈ Set.center R := by
    have := sub_mem_center (hc x) (hA x)
    rwa [sub_sub_cancel] at this
  have h2 : star x * x ∈ Set.center R := by
    have := sub_mem_center (hc (star x)) (hA (star x))
    rwa [star_star, sub_sub_cancel] at this
  exact sub_mem_center h1 h2

/-- Under `(A₂)`, if `g₁ x * g₂ (star x) ∈ Set.center R` for all `x`, then
`x * star x - star x * x ∈ Set.center R` for all `x`. -/
theorem CondA2.mul_star_sub_star_mul_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂)
    (hc : ∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) (x : R) :
    x * star x - star x * x ∈ Set.center R := by
  have h1 : x * star x ∈ Set.center R := by
    have := sub_mem_center (hA x) (hc x)
    rwa [add_sub_cancel_left] at this
  have h2 : star x * x ∈ Set.center R := by
    have := sub_mem_center (hA (star x)) (hc (star x))
    rwa [star_star, add_sub_cancel_left] at this
  exact sub_mem_center h1 h2

/-- Under `(A₃)`, if `g₁ x * g₂ (star x) ∈ Set.center R` for all `x`, then
`x * star x - star x * x ∈ Set.center R` for all `x`. -/
theorem CondA3.mul_star_sub_star_mul_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA3 g₁ g₂)
    (hc : ∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) (x : R) :
    x * star x - star x * x ∈ Set.center R := by
  have h1 : star x * x ∈ Set.center R := by
    have := sub_mem_center (hc x) (hA x)
    rwa [sub_sub_cancel] at this
  have h2 : x * star x ∈ Set.center R := by
    have := sub_mem_center (hc (star x)) (hA (star x))
    rwa [star_star, sub_sub_cancel] at this
  exact sub_mem_center h2 h1

/-- Under `(A₄)`, if `g₁ x * g₂ (star x) ∈ Set.center R` for all `x`, then
`x * star x - star x * x ∈ Set.center R` for all `x`. -/
theorem CondA4.mul_star_sub_star_mul_mem_center {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂)
    (hc : ∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) (x : R) :
    x * star x - star x * x ∈ Set.center R := by
  have h1 : star x * x ∈ Set.center R := by
    have := sub_mem_center (hA x) (hc x)
    rwa [add_sub_cancel_left] at this
  have h2 : x * star x ∈ Set.center R := by
    have := sub_mem_center (hA (star x)) (hc (star x))
    rwa [star_star, add_sub_cancel_left] at this
  exact sub_mem_center h2 h1

end Identities

end Papers.arxiv_2601_06576
