module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases

/-!
# Regular Polygon Squared-Chord Threshold and Cyclic Averaging Geometry

This module formalizes the geometric threshold for regular-polygon squared chordal distances and
the cyclic step-distance geometry used for Goemans–Linial semidefinite programming bounds on finite
Abelian Cayley graphs (`arXiv:2609.05368v1`) under standard Lean axioms.

For a positive integer `q`, the standard primitive additive character `ZMod.stdAddChar` embeds
`ZMod q` onto the regular `q`-gon of `q`-th roots of unity in `ℂ`, inducing the squared chordal
semimetric `chordalDist q a b = ‖ω^a - ω^b‖^2`. In any real inner product space, the squared-norm
triangle inequality `‖u - w‖^2 ≤ ‖u - v‖^2 + ‖v - w‖^2` is equivalent to nonobtuseness
`0 ≤ ⟪u - v, w - v⟫_ℝ`. On a regular `q`-gon (`q ≥ 2`), all triangle inequalities hold if and only
if `q ≤ 4`:
- for `q = 3`, every pair of distinct vertices has squared distance `3` (an acute equilateral
  triangle);
- for `q = 4`, adjacent vertices have squared distance `2`, opposite vertices have squared distance
  `4` with right-angle equality along the diagonal, and `chordalDist 4` decomposes pointwise as
  twice the sum of the two half-circle cut metrics `{0, 1}` and `{1, 2}`;
- for `q ≥ 5`, consecutive vertices `0, 1, 2` span an obtuse angle and strictly violate the
  squared-chordal triangle inequality.

For arbitrary cycle lengths `r`, we also formalize the cyclic step distance
`cycleDist r l = min l (r - l)`, Jordan's lower bound relating `chordalDist` to `cycleDist`, the
average cyclic distance `avgCycleDist r` with its even/odd closed forms, monotonicity, and
asymptotic `r / 4` comparison, and the exact crossing count `2 * cycleDist r l` of the half-circle
interval cut `halfCircleZMod r = {x : ZMod r | x.val < r / 2}`.

## Main declarations

- `Papers.arxiv_2609_05368.sq_norm_sub_le_add_iff_inner_nonneg`: nonobtuse inner-product
  characterization of the squared Euclidean triangle inequality.
- `Papers.arxiv_2609_05368.chordalDist`: squared chordal semimetric on `ZMod q` induced by
  `ZMod.stdAddChar`, together with real-part, cosine, and squared-sine identities.
- `Papers.arxiv_2609_05368.chordalDist_triangle_iff_le_four` and
  `Papers.arxiv_2609_05368.chordalDist_triangle_of_le_four`: triangle inequality threshold
  `q ≤ 4` for regular-polygon squared chordal distances.
- `Papers.arxiv_2609_05368.chordalDist_three_of_ne`,
  `Papers.arxiv_2609_05368.chordalDist_four_zero_two_eq_add`,
  `Papers.arxiv_2609_05368.chordalDist_gt_add_of_five_le`, and
  `Papers.arxiv_2609_05368.chordalDist_four_eq_two_mul_halfCircle`: explicit geometry at
  `q = 3`, `q = 4` (including the two-half-circle cut decomposition), and `q ≥ 5`.
- `Papers.arxiv_2609_05368.cycleDist`,
  `Papers.arxiv_2609_05368.cos_two_pi_div_le_cos_two_pi_mul_div`, and
  `Papers.arxiv_2609_05368.sixteen_mul_cycleDist_sq_le_chordalDist`: cyclic step distance,
  cosine spectral gap bound, and Jordan chordal lower bound.
- `Papers.arxiv_2609_05368.avgCycleDist`,
  `Papers.arxiv_2609_05368.avgCycleDist_of_even`,
  `Papers.arxiv_2609_05368.avgCycleDist_of_odd`, and
  `Papers.arxiv_2609_05368.avgCycleDist_monotone`: average cyclic distance closed forms,
  positivity, monotonicity, and `r / 4` bounds.
- `Papers.arxiv_2609_05368.halfCircleZMod`,
  `Papers.arxiv_2609_05368.card_halfCircleZMod`, and
  `Papers.arxiv_2609_05368.card_crossing_halfCircleZMod`: half-circle interval cut on `ZMod r`
  and its symmetric-difference crossing count `2 * cycleDist r l`.

## Source correspondence

- Lemma 4.1: `chordalDist_triangle_iff_le_four`,
  `chordalDist_triangle_of_le_four`.
- Remark 4.2: `sq_norm_sub_le_add_iff_inner_nonneg`,
  `sq_norm_sub_eq_add_iff_inner_eq_zero`.
- Figure 1: `chordalDist_three_of_ne`,
  `chordalDist_four_zero_two_eq_add`, `chordalDist_gt_add_of_five_le`, `chordalDist_five_gt_add`.
- Section 4.2 (`q = 4` half-circle cut decomposition, line 717): `zmodFourHalf0`, `zmodFourHalf1`,
  `chordalDist_four_eq_two_mul_halfCircle`.
- Section 5.1 (Eq. (15), Eq. (16)): `cycleDist`, `avgCycleDist`,
  `avgCycleDist_of_even`, `avgCycleDist_of_odd`, `avgCycleDist_pos`, `avgCycleDist_monotone`,
  `avgCycleDist_le_div_four`, `div_four_sub_avgCycleDist_le`.
- Section 5.6 (proof of Theorem 5.12): `halfCircleZMod`, `card_halfCircleZMod`,
  `card_crossing_halfCircleZMod`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_05368

/-! ### Nonobtuse Angle Criterion for Squared Euclidean Distances -/

/-- Polarization identity expanding `‖u - w‖ ^ 2` around an intermediate point `v` in a real inner
product space. -/
theorem sq_norm_sub_eq_add_sub_two_mul_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 - 2 * ⟪u - v, w - v⟫_ℝ := by
  have hsub : u - w = (u - v) - (w - v) := by abel
  rw [hsub, norm_sub_sq_real, norm_sub_rev w v]
  ring

/-- In a real inner product space, the squared-norm triangle inequality
`‖u - w‖ ^ 2 ≤ ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2` holds if and only if the vectors `u - v` and `w - v`
form a nonobtuse angle (`0 ≤ ⟪u - v, w - v⟫_ℝ`). -/
theorem sq_norm_sub_le_add_iff_inner_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ‖u - w‖ ^ 2 ≤ ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 ↔ 0 ≤ ⟪u - v, w - v⟫_ℝ := by
  rw [sq_norm_sub_eq_add_sub_two_mul_inner u v w]
  constructor <;> intro h <;> linarith

/-- In a real inner product space, equality `‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2` holds if and
only if `u - v` and `w - v` are orthogonal (`⟪u - v, w - v⟫_ℝ = 0`). -/
theorem sq_norm_sub_eq_add_iff_inner_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 ↔ ⟪u - v, w - v⟫_ℝ = 0 := by
  rw [sq_norm_sub_eq_add_sub_two_mul_inner u v w]
  constructor <;> intro h <;> linarith

/-! ### Squared Chordal Semimetric on Regular Polygons -/

/-- Squared chordal semimetric on `ZMod q` (`q ≠ 0`), given by the squared Euclidean distance
between the `q`-th roots of unity `ZMod.stdAddChar a` and `ZMod.stdAddChar b` on the unit circle
in `ℂ`. -/
noncomputable def chordalDist (q : ℕ) [NeZero q] (a b : ZMod q) : ℝ :=
  ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖ ^ 2

/-- Unfolding lemma for `chordalDist`. -/
theorem chordalDist_def (q : ℕ) [NeZero q] (a b : ZMod q) :
    chordalDist q a b = ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖ ^ 2 := by rfl

private theorem norm_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem stdAddChar_eq_exp {q : ℕ} [NeZero q] (a : ZMod q) :
    ZMod.stdAddChar a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- `chordalDist q` vanishes on the diagonal. -/
@[simp, grind =]
theorem chordalDist_self {q : ℕ} [NeZero q] (a : ZMod q) : chordalDist q a a = 0 := by
  simp [chordalDist]

/-- `chordalDist q` is symmetric. -/
theorem chordalDist_comm {q : ℕ} [NeZero q] (a b : ZMod q) :
    chordalDist q a b = chordalDist q b a := by
  simp only [chordalDist, norm_sub_rev]

/-- `chordalDist q` is nonnegative everywhere. -/
theorem chordalDist_nonneg {q : ℕ} [NeZero q] (a b : ZMod q) : 0 ≤ chordalDist q a b :=
  sq_nonneg _

/-- `chordalDist q` is invariant under right translation in `ZMod q`. -/
@[simp, grind =]
theorem chordalDist_add_right {q : ℕ} [NeZero q] (a b c : ZMod q) :
    chordalDist q (a + c) (b + c) = chordalDist q a b := by
  simp only [chordalDist, AddChar.map_add_eq_mul, ← sub_mul, norm_mul, norm_stdAddChar, mul_one]

/-- `chordalDist q` is invariant under left translation in `ZMod q`. -/
@[simp, grind =]
theorem chordalDist_add_left {q : ℕ} [NeZero q] (c a b : ZMod q) :
    chordalDist q (c + a) (c + b) = chordalDist q a b := by
  rw [add_comm c a, add_comm c b, chordalDist_add_right]

/-- Translation reduction expressing `chordalDist q a b` as distance from `0` to `b - a`. -/
theorem chordalDist_eq_zero_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    chordalDist q a b = chordalDist q 0 (b - a) := by
  calc
    chordalDist q a b = chordalDist q (0 + a) (b - a + a) := by rw [zero_add, sub_add_cancel]
    _ = chordalDist q 0 (b - a) := chordalDist_add_right 0 (b - a) a

/-- Real-part formula `chordalDist q a b = 2 * (1 - (ZMod.stdAddChar (b - a)).re)` for the squared
chordal distance on `ZMod q`. -/
theorem chordalDist_eq_two_mul_one_sub_re {q : ℕ} [NeZero q] (a b : ZMod q) :
    chordalDist q a b = 2 * (1 - (ZMod.stdAddChar (b - a)).re) := by
  rw [chordalDist_eq_zero_sub, chordalDist, AddChar.map_zero_eq_one, norm_sub_sq_real, norm_one,
    norm_stdAddChar, Complex.inner, map_one, mul_one]
  ring

/-- Cosine formula `chordalDist q a b = 2 * (1 - cos(2π * (b - a).val / q))` for the squared
chordal distance on `ZMod q`. -/
theorem chordalDist_eq_two_mul_one_sub_cos {q : ℕ} [NeZero q] (a b : ZMod q) :
    chordalDist q a b = 2 * (1 - Real.cos (2 * Real.pi * ((b - a).val : ℝ) / (q : ℝ))) := by
  rw [chordalDist_eq_two_mul_one_sub_re, stdAddChar_eq_exp]
  set θ : ℝ := 2 * Real.pi * ((b - a).val : ℝ) / (q : ℝ)
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((b - a).val : ℕ) : ℂ) / (q : ℂ) =
      (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

/-- Squared-sine formula `chordalDist q a b = 4 * sin(π * (b - a).val / q) ^ 2` for the squared
chordal distance on `ZMod q`. -/
theorem chordalDist_eq_four_mul_sin_sq {q : ℕ} [NeZero q] (a b : ZMod q) :
    chordalDist q a b = 4 * Real.sin (Real.pi * ((b - a).val : ℝ) / (q : ℝ)) ^ 2 := by
  rw [chordalDist_eq_two_mul_one_sub_cos]
  set θ : ℝ := Real.pi * ((b - a).val : ℝ) / (q : ℝ)
  have h2θ : 2 * Real.pi * ((b - a).val : ℝ) / (q : ℝ) = 2 * θ := by
    dsimp [θ]
    ring
  rw [h2θ, Real.cos_two_mul, Real.sin_sq]
  ring

/-! ### Explicit Polygon Geometry at `q = 3`, `q = 4`, and `q ≥ 5` -/

/-- On `ZMod 3`, every pair of distinct vertices has squared chordal distance `3`, realizing an
equilateral triangle inscribed in the unit circle. -/
theorem chordalDist_three_of_ne {a b : ZMod 3} (hab : a ≠ b) : chordalDist 3 a b = 3 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rw [chordalDist_eq_two_mul_one_sub_cos]
  rcases h3 (b - a) with hd | hd | hd
  · exact absurd hd hne
  · have hv : (1 : ZMod 3).val = 1 := rfl
    rw [hd, hv]
    push_cast
    have hangle : 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · have hv : (2 : ZMod 3).val = 2 := rfl
    rw [hd, hv]
    push_cast
    have hangle : 2 * Real.pi * (2 : ℝ) / (3 : ℝ) = Real.pi + Real.pi / 3 := by ring
    rw [hangle, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    norm_num

/-- On `ZMod 4`, adjacent vertices `0` and `1` have squared chordal distance `2`. -/
@[simp, grind =]
theorem chordalDist_four_zero_one : chordalDist 4 0 1 = 2 := by
  have hv : (1 : ZMod 4).val = 1 := rfl
  rw [chordalDist_eq_two_mul_one_sub_cos, sub_zero, hv]
  push_cast
  have hangle : 2 * Real.pi * (1 : ℝ) / (4 : ℝ) = Real.pi / 2 := by ring
  rw [hangle, Real.cos_pi_div_two]
  norm_num

/-- On `ZMod 4`, adjacent vertices `1` and `2` have squared chordal distance `2`. -/
@[simp, grind =]
theorem chordalDist_four_one_two : chordalDist 4 1 2 = 2 := by
  simpa [one_add_one_eq_two] using chordalDist_add_right (q := 4) 0 1 1

/-- On `ZMod 4`, opposite vertices `0` and `2` have squared chordal distance `4`. -/
@[simp, grind =]
theorem chordalDist_four_zero_two : chordalDist 4 0 2 = 4 := by
  have hv : (2 : ZMod 4).val = 2 := rfl
  rw [chordalDist_eq_two_mul_one_sub_cos, sub_zero, hv]
  push_cast
  have hangle : 2 * Real.pi * (2 : ℝ) / (4 : ℝ) = Real.pi := by ring
  rw [hangle, Real.cos_pi]
  norm_num

/-- On `ZMod 4`, adjacent vertices `0` and `3` have squared chordal distance `2`. -/
@[simp, grind =]
theorem chordalDist_four_zero_three : chordalDist 4 0 3 = 2 := by
  have h := chordalDist_add_right (q := 4) 0 1 3
  have h13 : (1 : ZMod 4) + 3 = 0 := by decide
  rw [zero_add, h13, chordalDist_comm] at h
  exact h.trans chordalDist_four_zero_one

/-- Right-angle equality along the diagonal of the regular `4`-gon:
`chordalDist 4 0 2 = chordalDist 4 0 1 + chordalDist 4 1 2`. -/
theorem chordalDist_four_zero_two_eq_add :
    chordalDist 4 0 2 = chordalDist 4 0 1 + chordalDist 4 1 2 := by
  rw [chordalDist_four_zero_two, chordalDist_four_zero_one, chordalDist_four_one_two]
  norm_num

/-- First half-circle cut `{0, 1}` on `ZMod 4`. -/
def zmodFourHalf0 : Set (ZMod 4) := {0, 1}

/-- Second half-circle cut `{1, 2}` on `ZMod 4`. -/
def zmodFourHalf1 : Set (ZMod 4) := {1, 2}

/-- Membership characterization for `zmodFourHalf0`. -/
@[simp, grind =]
theorem mem_zmodFourHalf0_iff (x : ZMod 4) : x ∈ zmodFourHalf0 ↔ x = 0 ∨ x = 1 :=
  by rfl

/-- Membership characterization for `zmodFourHalf1`. -/
@[simp, grind =]
theorem mem_zmodFourHalf1_iff (x : ZMod 4) : x ∈ zmodFourHalf1 ↔ x = 1 ∨ x = 2 :=
  by rfl

/-- Computable decidability of membership in `zmodFourHalf0`. -/
instance instDecidableMemZModFourHalf0 (x : ZMod 4) : Decidable (x ∈ zmodFourHalf0) :=
  inferInstanceAs (Decidable (x = 0 ∨ x = 1))

/-- Computable decidability of membership in `zmodFourHalf1`. -/
instance instDecidableMemZModFourHalf1 (x : ZMod 4) : Decidable (x ∈ zmodFourHalf1) :=
  inferInstanceAs (Decidable (x = 1 ∨ x = 2))

private theorem chordalDist_four_zero_eq (d : ZMod 4) :
    chordalDist 4 0 d = if d = 0 then 0 else if d = 2 then 4 else 2 := by
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 d with rfl | rfl | rfl | rfl
  · simp
  · have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    simp [h10, h12, chordalDist_four_zero_one]
  · have h20 : (2 : ZMod 4) ≠ 0 := by decide
    simp [h20, chordalDist_four_zero_two]
  · have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    simp [h30, h32, chordalDist_four_zero_three]

/-- Pointwise decomposition of the regular-square squared chordal distance `chordalDist 4` as twice
the sum of the two half-circle cut semimetrics associated with `zmodFourHalf0` and
`zmodFourHalf1`. -/
theorem chordalDist_four_eq_two_mul_halfCircle (a b : ZMod 4) :
    chordalDist 4 a b =
      2 * |(if a ∈ zmodFourHalf0 then (1 : ℝ) else 0) -
        (if b ∈ zmodFourHalf0 then 1 else 0)| +
      2 * |(if a ∈ zmodFourHalf1 then (1 : ℝ) else 0) -
        (if b ∈ zmodFourHalf1 then 1 else 0)| := by
  rw [chordalDist_eq_zero_sub, chordalDist_four_zero_eq]
  have hint : ∀ x y : ZMod 4,
      (if y - x = 0 then (0 : ℤ) else if y - x = 2 then 4 else 2) =
        2 * |(if x ∈ zmodFourHalf0 then (1 : ℤ) else 0) -
          (if y ∈ zmodFourHalf0 then 1 else 0)| +
        2 * |(if x ∈ zmodFourHalf1 then (1 : ℤ) else 0) -
          (if y ∈ zmodFourHalf1 then 1 else 0)| := by decide
  have hR := congrArg (Int.cast (R := ℝ)) (hint a b)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_sub,
    apply_ite (Int.cast (R := ℝ)), Int.cast_zero, Int.cast_one, Int.cast_ofNat] using hR

/-- For `q ≥ 5`, three consecutive vertices `0, 1, 2` of the regular `q`-gon span an obtuse angle
and strictly violate the squared-chordal triangle inequality. -/
theorem chordalDist_gt_add_of_five_le {q : ℕ} [NeZero q] (hq : 5 ≤ q) :
    chordalDist q 0 1 + chordalDist q 1 2 < chordalDist q 0 2 := by
  have h12 : chordalDist q 1 2 = chordalDist q 0 1 := by
    simpa [one_add_one_eq_two] using chordalDist_add_right (q := q) 0 1 1
  rw [h12, chordalDist_eq_four_mul_sin_sq 0 1, chordalDist_eq_four_mul_sin_sq 0 2, sub_zero,
    sub_zero]
  have hval1 : ((1 : ZMod q).val : ℝ) = 1 := by
    have hlt1 : 1 < q := by omega
    exact_mod_cast ZMod.val_natCast_of_lt hlt1
  have hval2 : ((2 : ZMod q).val : ℝ) = 2 := by
    have hlt2 : 2 < q := by omega
    exact_mod_cast ZMod.val_natCast_of_lt hlt2
  rw [hval1, hval2]
  set θ : ℝ := Real.pi / (q : ℝ)
  have hθ1 : Real.pi * (1 : ℝ) / (q : ℝ) = θ := by dsimp [θ]; ring
  have hθ2 : Real.pi * (2 : ℝ) / (q : ℝ) = 2 * θ := by dsimp [θ]; ring
  rw [hθ1, hθ2, Real.sin_two_mul]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by omega : 0 < q)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hq_pos
  have hθ_lt_pi_div_four : θ < Real.pi / 4 := by
    dsimp [θ]
    refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
    exact_mod_cast (by omega : 4 < q)
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_sq_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos]) hθ_lt_pi_div_four
  rw [Real.cos_pi_div_four] at hcos_gt
  have hsqrt_nonneg : (0 : ℝ) ≤ √2 / 2 := by positivity
  have hcos_sq_gt : (√2 / 2) ^ 2 < Real.cos θ ^ 2 :=
    pow_lt_pow_left₀ hcos_gt hsqrt_nonneg (by decide)
  have hhalf : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hhalf] at hcos_sq_gt
  nlinarith

/-- On the regular pentagon (`q = 5`), consecutive vertices `0, 1, 2` strictly violate the
squared-chordal triangle inequality. -/
theorem chordalDist_five_gt_add :
    chordalDist 5 0 1 + chordalDist 5 1 2 < chordalDist 5 0 2 :=
  chordalDist_gt_add_of_five_le (by decide)

/-! ### Polygon Triangle-Inequality Threshold (`q ≤ 4`) -/

private theorem chordalDist_two_triangle (a b c : ZMod 2) :
    chordalDist 2 a c ≤ chordalDist 2 a b + chordalDist 2 b c := by
  have h2 : ∀ x y z : ZMod 2, x = z ∨ x = y ∨ y = z := by decide
  rcases h2 a b c with rfl | rfl | rfl
  · rw [chordalDist_self]
    exact add_nonneg (chordalDist_nonneg a b) (chordalDist_nonneg b a)
  · simp
  · simp

private theorem chordalDist_three_triangle (a b c : ZMod 3) :
    chordalDist 3 a c ≤ chordalDist 3 a b + chordalDist 3 b c := by
  by_cases hac : a = c
  · subst hac
    rw [chordalDist_self]
    exact add_nonneg (chordalDist_nonneg a b) (chordalDist_nonneg b a)
  · by_cases hab : a = b
    · subst hab
      simp
    · by_cases hbc : b = c
      · subst hbc
        simp
      · rw [chordalDist_three_of_ne hac, chordalDist_three_of_ne hab, chordalDist_three_of_ne hbc]
        norm_num

private theorem chordalDist_four_triangle (a b c : ZMod 4) :
    chordalDist 4 a c ≤ chordalDist 4 a b + chordalDist 4 b c := by
  rw [chordalDist_four_eq_two_mul_halfCircle a c, chordalDist_four_eq_two_mul_halfCircle a b,
    chordalDist_four_eq_two_mul_halfCircle b c]
  have h0 := abs_sub_le
    (if a ∈ zmodFourHalf0 then (1 : ℝ) else 0)
    (if b ∈ zmodFourHalf0 then (1 : ℝ) else 0)
    (if c ∈ zmodFourHalf0 then (1 : ℝ) else 0)
  have h1 := abs_sub_le
    (if a ∈ zmodFourHalf1 then (1 : ℝ) else 0)
    (if b ∈ zmodFourHalf1 then (1 : ℝ) else 0)
    (if c ∈ zmodFourHalf1 then (1 : ℝ) else 0)
  linarith

/-- For `q ≥ 2`, the regular-polygon squared chordal semimetric `chordalDist q` satisfies all
triangle inequalities on `ZMod q` if and only if `q ≤ 4`. -/
theorem chordalDist_triangle_iff_le_four {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ a b c : ZMod q, chordalDist q a c ≤ chordalDist q a b + chordalDist q b c) ↔ q ≤ 4 := by
  constructor
  · intro htri
    by_contra! hgt
    have h5 : 5 ≤ q := by omega
    linarith [htri 0 1 2, chordalDist_gt_add_of_five_le h5]
  · intro hle
    interval_cases q
    · exact chordalDist_two_triangle
    · exact chordalDist_three_triangle
    · exact chordalDist_four_triangle

/-- For every nonzero `q ≤ 4`, `chordalDist q` satisfies the triangle inequality on `ZMod q`. -/
theorem chordalDist_triangle_of_le_four {q : ℕ} [NeZero q] (hq : q ≤ 4) (a b c : ZMod q) :
    chordalDist q a c ≤ chordalDist q a b + chordalDist q b c := by
  have hq0 : q ≠ 0 := NeZero.ne q
  rcases lt_or_ge q 2 with hq1 | hq2
  · have hq_eq : q = 1 := by omega
    subst hq_eq
    rw [Subsingleton.elim a c, Subsingleton.elim b c, chordalDist_self]
    linarith
  · exact (chordalDist_triangle_iff_le_four hq2).mpr hq a b c

/-! ### Cyclic Step Distance and Jordan Chordal Lower Bound -/

/-- Shortest `±1` step distance `min l (r - l)` from `0` to `l` along a cycle of length `r`. -/
def cycleDist (r l : ℕ) : ℕ := min l (r - l)

/-- Unfolding lemma for `cycleDist`. -/
theorem cycleDist_def (r l : ℕ) : cycleDist r l = min l (r - l) := by rfl

/-- `cycleDist r 0` is zero. -/
@[simp, grind =]
theorem cycleDist_zero (r : ℕ) : cycleDist r 0 = 0 := by
  simp [cycleDist]

/-- `cycleDist r r` is zero. -/
@[simp, grind =]
theorem cycleDist_self (r : ℕ) : cycleDist r r = 0 := by
  simp [cycleDist]

/-- Reflection symmetry `cycleDist r (r - l) = cycleDist r l` for `l ≤ r`. -/
theorem cycleDist_symm {r l : ℕ} (hl : l ≤ r) : cycleDist r (r - l) = cycleDist r l := by
  simp only [cycleDist, Nat.sub_sub_self hl, Nat.min_comm]

/-- Twice the cyclic step distance never exceeds the cycle length `r`. -/
theorem two_mul_cycleDist_le (r l : ℕ) : 2 * cycleDist r l ≤ r := by
  dsimp [cycleDist]
  omega

/-- The cyclic step distance never exceeds `r / 2`. -/
theorem cycleDist_le_div_two (r l : ℕ) : cycleDist r l ≤ r / 2 := by
  have h := two_mul_cycleDist_le r l
  omega

private theorem cos_two_pi_mul_div_eq_cycleDist {r l : ℕ} (hr : r ≠ 0) (hl : l ≤ r) :
    Real.cos (2 * Real.pi * (l : ℝ) / (r : ℝ)) =
      Real.cos (2 * Real.pi * (cycleDist r l : ℝ) / (r : ℝ)) := by
  dsimp [cycleDist]
  rcases le_total l (r - l) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, Nat.cast_sub hl]
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    have hangle :
        2 * Real.pi * ((r : ℝ) - (l : ℝ)) / (r : ℝ) =
          -(2 * Real.pi * (l : ℝ) / (r : ℝ)) + 2 * Real.pi := by
      field_simp
      ring
    rw [hangle, Real.cos_add_two_pi, Real.cos_neg]

/-- For `2 ≤ r` and `1 ≤ l < r`, `cos(2π l / r) ≤ cos(2π / r)`, witnessing that the fundamental
mode attains the largest nontrivial cosine on the `r`-cycle. -/
theorem cos_two_pi_div_le_cos_two_pi_mul_div {r l : ℕ} (hr : 2 ≤ r) (hl1 : 1 ≤ l) (hl2 : l < r) :
    Real.cos (2 * Real.pi * (l : ℝ) / (r : ℝ)) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
  have hr0 : r ≠ 0 := by omega
  rw [cos_two_pi_mul_div_eq_cycleDist hr0 hl2.le]
  set m : ℕ := cycleDist r l
  have hm1 : 1 ≤ m := by dsimp [m, cycleDist]; omega
  have hm2 : 2 * m ≤ r := two_mul_cycleDist_le r l
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
  · positivity
  · rw [div_le_iff₀ hr_pos]
    have hm2R : 2 * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hm2
    nlinarith [Real.pi_pos]
  · refine div_le_div_of_nonneg_right ?_ hr_pos.le
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]

/-- Squared-sine representation of `chordalDist q 0 a` in terms of `cycleDist q a.val`. -/
theorem chordalDist_zero_left_eq_four_mul_sin_sq_cycleDist {q : ℕ} [NeZero q] (a : ZMod q) :
    chordalDist q 0 a = 4 * Real.sin (Real.pi * (cycleDist q a.val : ℝ) / (q : ℝ)) ^ 2 := by
  rw [chordalDist_eq_four_mul_sin_sq 0 a, sub_zero]
  dsimp [cycleDist]
  rcases le_total a.val (q - a.val) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, Nat.cast_sub (ZMod.val_lt a).le]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hangle :
        Real.pi * ((q : ℝ) - (a.val : ℝ)) / (q : ℝ) =
          Real.pi - Real.pi * (a.val : ℝ) / (q : ℝ) := by
      field_simp
    rw [hangle, Real.sin_pi_sub]

/-- Jordan lower bound `16 * (cycleDist q a.val / q) ^ 2 ≤ chordalDist q 0 a` comparing squared
chordal distance on `ZMod q` with the normalized cyclic step distance. -/
theorem sixteen_mul_cycleDist_sq_le_chordalDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (a : ZMod q) :
    16 * ((cycleDist q a.val : ℝ) / (q : ℝ)) ^ 2 ≤ chordalDist q 0 a := by
  rw [chordalDist_zero_left_eq_four_mul_sin_sq_cycleDist]
  have hq_pos : (0 : ℝ) < (q : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)
  set L : ℝ := (cycleDist q a.val : ℝ)
  set θ : ℝ := Real.pi * L / (q : ℝ)
  have hL_nonneg : 0 ≤ L := Nat.cast_nonneg _
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_le_div_iff₀ hq_pos (by norm_num)]
    have h2L : 2 * L ≤ (q : ℝ) := by
      dsimp [L]
      exact_mod_cast two_mul_cycleDist_le q a.val
    nlinarith [Real.pi_pos]
  have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nonneg hθ_le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : 2 / Real.pi * θ = 2 * (L / (q : ℝ)) := by
    dsimp [θ]
    field_simp
  rw [hsimp] at hjordan
  have hsq : (2 * (L / (q : ℝ))) ^ 2 ≤ Real.sin θ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjordan 2
  linarith

/-! ### Average Cyclic Distance -/

/-- Average cyclic distance `(1 / r) * ∑ l ∈ Finset.range r, cycleDist r l` around a cycle of
length `r`. -/
noncomputable def avgCycleDist (r : ℕ) : ℝ :=
  (1 / (r : ℝ)) * ∑ l ∈ Finset.range r, (cycleDist r l : ℝ)

/-- Unfolding lemma for `avgCycleDist`. -/
theorem avgCycleDist_def (r : ℕ) :
    avgCycleDist r = (1 / (r : ℝ)) * ∑ l ∈ Finset.range r, (cycleDist r l : ℝ) := by rfl

private theorem sum_cycleDist_even (k : ℕ) :
    ∑ l ∈ Finset.range (2 * k), cycleDist (2 * k) l = k ^ 2 := by
  have h2k : 2 * k = k + k := Nat.two_mul k
  rw [h2k, Finset.sum_range_add]
  have hleft :
      ∑ l ∈ Finset.range k, cycleDist (k + k) l = ∑ l ∈ Finset.range k, l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    dsimp [cycleDist]
    omega
  have hright :
      ∑ j ∈ Finset.range k, cycleDist (k + k) (k + j) = ∑ j ∈ Finset.range k, (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    dsimp [cycleDist]
    omega
  rw [hleft, hright, ← Finset.sum_add_distrib]
  have hpair : ∑ j ∈ Finset.range k, (j + (k - j)) = ∑ _j ∈ Finset.range k, k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    omega
  rw [hpair, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]

private theorem sum_cycleDist_odd (k : ℕ) :
    ∑ l ∈ Finset.range (2 * k + 1), cycleDist (2 * k + 1) l = k * (k + 1) := by
  have hsplit : 2 * k + 1 = (k + 1) + k := by omega
  rw [hsplit, Finset.sum_range_add]
  have hleft :
      ∑ l ∈ Finset.range (k + 1), cycleDist ((k + 1) + k) l =
        ∑ j ∈ Finset.range k, (j + 1) := by
    have hcongr :
        ∑ l ∈ Finset.range (k + 1), cycleDist ((k + 1) + k) l =
          ∑ l ∈ Finset.range (k + 1), l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      dsimp [cycleDist]
      omega
    rw [hcongr, Finset.sum_range_succ', add_zero]
  have hright :
      ∑ j ∈ Finset.range k, cycleDist ((k + 1) + k) ((k + 1) + j) =
        ∑ j ∈ Finset.range k, (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    dsimp [cycleDist]
    omega
  rw [hleft, hright, ← Finset.sum_add_distrib]
  have hpair : ∑ j ∈ Finset.range k, ((j + 1) + (k - j)) = ∑ _j ∈ Finset.range k, (k + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    omega
  rw [hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- For even `r`, the average cyclic distance equals `r / 4`. -/
theorem avgCycleDist_of_even {r : ℕ} (hr : Even r) : avgCycleDist r = (r : ℝ) / 4 := by
  rcases hr with ⟨k, rfl⟩
  rw [← two_mul]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [avgCycleDist]
  · rw [avgCycleDist, ← Nat.cast_sum, sum_cycleDist_even]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    push_cast
    field_simp
    ring

/-- For odd `r`, the average cyclic distance equals `(r ^ 2 - 1) / (4 * r)`. -/
theorem avgCycleDist_of_odd {r : ℕ} (hr : Odd r) :
    avgCycleDist r = ((r : ℝ) ^ 2 - 1) / (4 * (r : ℝ)) := by
  rcases hr with ⟨k, rfl⟩
  rw [avgCycleDist, ← Nat.cast_sum, sum_cycleDist_odd]
  have hrR : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- For `r ≥ 2`, the average cyclic distance `avgCycleDist r` is strictly positive. -/
theorem avgCycleDist_pos {r : ℕ} (hr : 2 ≤ r) : 0 < avgCycleDist r := by
  rcases Nat.even_or_odd r with heven | hodd
  · rw [avgCycleDist_of_even heven]
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  · rw [avgCycleDist_of_odd hodd]
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine div_pos ?_ (by linarith)
    nlinarith

/-- `avgCycleDist` is monotone nondecreasing on `ℕ`. -/
theorem avgCycleDist_monotone : Monotone avgCycleDist := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  rcases Nat.even_or_odd r with heven | hodd
  · rcases heven with ⟨k, rfl⟩
    have heven' : Even (k + k) := ⟨k, rfl⟩
    have hodd' : Odd (k + k + 1) := ⟨k, by ring⟩
    rw [avgCycleDist_of_even heven', avgCycleDist_of_odd hodd']
    have hden : (0 : ℝ) < 4 * ((k + k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  · rcases hodd with ⟨k, rfl⟩
    have hodd' : Odd (2 * k + 1) := ⟨k, rfl⟩
    have heven' : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    rw [avgCycleDist_of_odd hodd', avgCycleDist_of_even heven']
    have hden : (0 : ℝ) < 4 * ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- For every `r : ℕ`, `avgCycleDist r ≤ r / 4`. -/
theorem avgCycleDist_le_div_four (r : ℕ) : avgCycleDist r ≤ (r : ℝ) / 4 := by
  rcases Nat.even_or_odd r with heven | hodd
  · rw [avgCycleDist_of_even heven]
  · rw [avgCycleDist_of_odd hodd]
    rcases hodd with ⟨k, rfl⟩
    have hden : (0 : ℝ) < 4 * ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    push_cast
    nlinarith

/-- For `1 ≤ r`, `r / 4 - avgCycleDist r ≤ 1 / 4`, showing `avgCycleDist r = r / 4 + O(1)`. -/
theorem div_four_sub_avgCycleDist_le {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) / 4 - avgCycleDist r ≤ 1 / 4 := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rcases Nat.even_or_odd r with heven | hodd
  · rw [avgCycleDist_of_even heven, sub_self]
    norm_num
  · rw [avgCycleDist_of_odd hodd]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hdiff : (r : ℝ) / 4 - ((r : ℝ) ^ 2 - 1) / (4 * (r : ℝ)) = 1 / (4 * (r : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-! ### Half-Circle Interval Cut on `ZMod r` -/

/-- Half-circle interval cut `{x : ZMod r | x.val < r / 2}` consisting of the first `⌊r / 2⌋`
residues in `ZMod r`. -/
def halfCircleZMod (r : ℕ) : Set (ZMod r) :=
  {x : ZMod r | x.val < r / 2}

/-- Membership characterization for `halfCircleZMod`. -/
@[simp, grind =]
theorem mem_halfCircleZMod_iff {r : ℕ} (x : ZMod r) :
    x ∈ halfCircleZMod r ↔ x.val < r / 2 :=
  by rfl

/-- Computable decidability of membership in `halfCircleZMod r`. -/
instance instDecidableMemHalfCircleZMod (r : ℕ) (x : ZMod r) :
    Decidable (x ∈ halfCircleZMod r) :=
  inferInstanceAs (Decidable (x.val < r / 2))

private theorem card_filter_val_lt {r : ℕ} [NeZero r] {m : ℕ} (hm : m ≤ r) :
    ((Finset.univ : Finset (ZMod r)).filter fun x : ZMod r ↦ x.val < m).card = m := by
  have himg :
      ((Finset.univ : Finset (ZMod r)).filter fun x : ZMod r ↦ x.val < m) =
        Finset.image (fun i : ℕ ↦ (i : ZMod r)) (Finset.range m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hm)]
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hvi := ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hm)
  have hvj := ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hm)
  calc
    i = (i : ZMod r).val := hvi.symm
    _ = (j : ZMod r).val := congrArg ZMod.val hij
    _ = j := hvj

/-- For `2 ≤ r`, the half-circle interval cut `halfCircleZMod r` has cardinality `r / 2`. -/
theorem card_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    Nat.card (halfCircleZMod r) = r / 2 := by
  have hr_lt : r / 2 < r := Nat.div_lt_self (Nat.zero_lt_of_lt hr) (by decide)
  rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  convert card_filter_val_lt (r := r) hr_lt.le using 2
  ext x
  simp

private theorem card_crossing_neg {r : ℕ} [NeZero r] (m : ℕ) (a : ZMod r) :
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x.val < m) ≠ ((x + (-a)).val < m)).card =
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x.val < m) ≠ ((x + a).val < m)).card := by
  let S : ZMod r → Finset (ZMod r) := fun b ↦
    (Finset.univ : Finset (ZMod r)).filter fun x ↦ (x.val < m) ≠ ((x + b).val < m)
  change (S (-a)).card = (S a).card
  have himg : S (-a) = Finset.image (fun x : ZMod r ↦ x + a) (S a) := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨y + (-a), ?_, by abel⟩
      have hcancel : y + (-a) + a = y := by abel
      rw [hcancel]
      exact hy.symm
    · rintro ⟨x, hx, rfl⟩
      have hcancel : x + a + (-a) = x := by abel
      rw [hcancel]
      exact hx.symm
  rw [himg, Finset.card_image_of_injective _ (add_left_injective a)]

private theorem card_crossing_of_le_div_two {r : ℕ} [NeZero r] (hr : 2 ≤ r) {k : ℕ}
    (hk : k ≤ r / 2) :
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x.val < r / 2) ≠ ((x + (k : ZMod r)).val < r / 2)).card = 2 * k := by
  set m : ℕ := r / 2
  have hr_lt : m < r := Nat.div_lt_self (Nat.zero_lt_of_lt hr) (by decide)
  have hk_lt : k < r := lt_of_le_of_lt hk hr_lt
  have hval_k : ((k : ZMod r)).val = k := ZMod.val_natCast_of_lt hk_lt
  have h2m : 2 * m ≤ r := Nat.mul_div_le r 2
  let S : Finset (ZMod r) :=
    (Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x.val < m) ≠ ((x + (k : ZMod r)).val < m)
  change S.card = 2 * k
  have hinj : Function.Injective (ZMod.val : ZMod r → ℕ) := ZMod.val_injective r
  rw [← Finset.card_image_of_injective S hinj]
  have himg : Finset.image ZMod.val S = Finset.Ico (m - k) m ∪ Finset.Ico (r - k) r := by
    ext i
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_lt : x.val < r := ZMod.val_lt x
      rw [ne_eq, eq_iff_iff] at hx
      rcases lt_or_ge (x.val + k) r with hsum_lt | hsum_ge
      · have hadd : (x + (k : ZMod r)).val = x.val + k := by
          rw [ZMod.val_add_of_lt (by simpa [hval_k] using hsum_lt), hval_k]
        rw [hadd] at hx
        omega
      · have hadd : (x + (k : ZMod r)).val = x.val + k - r := by
          rw [ZMod.val_add_of_le (by simpa [hval_k] using hsum_ge), hval_k]
        rw [hadd] at hx
        omega
    · intro hi
      have hi_lt : i < r := by omega
      refine ⟨(i : ZMod r), ?_, ZMod.val_natCast_of_lt hi_lt⟩
      have hvi : ((i : ZMod r)).val = i := ZMod.val_natCast_of_lt hi_lt
      rw [ne_eq, eq_iff_iff, hvi]
      rcases lt_or_ge (i + k) r with hsum_lt | hsum_ge
      · have hadd : ((i : ZMod r) + (k : ZMod r)).val = i + k := by
          rw [ZMod.val_add_of_lt (by simpa [hvi, hval_k] using hsum_lt), hvi, hval_k]
        rw [hadd]
        omega
      · have hadd : ((i : ZMod r) + (k : ZMod r)).val = i + k - r := by
          rw [ZMod.val_add_of_le (by simpa [hvi, hval_k] using hsum_ge), hvi, hval_k]
        rw [hadd]
        omega
  have hdisj : Disjoint (Finset.Ico (m - k) m) (Finset.Ico (r - k) r) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_Ico] at hi1 hi2
    omega
  rw [himg, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
  omega

/-- For `2 ≤ r` and `l < r`, shifting the half-circle interval cut `halfCircleZMod r` by `l`
separates exactly `2 * cycleDist r l` vertices of `ZMod r`. -/
theorem card_crossing_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) {l : ℕ} (hl : l < r) :
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x.val < r / 2) ≠ ((x + (l : ZMod r)).val < r / 2)).card = 2 * cycleDist r l := by
  dsimp [cycleDist]
  rcases le_total l (r - l) with hle | hge
  · rw [min_eq_left hle]
    have hl_div : l ≤ r / 2 := by omega
    exact card_crossing_of_le_div_two hr hl_div
  · rw [min_eq_right hge]
    have hrl_div : r - l ≤ r / 2 := by omega
    have hneg : (l : ZMod r) = -((r - l : ℕ) : ZMod r) := by
      apply eq_neg_of_add_eq_zero_left
      have hadd : l + (r - l) = r := Nat.add_sub_of_le hl.le
      calc
        (l : ZMod r) + ((r - l : ℕ) : ZMod r) = ((l + (r - l) : ℕ) : ZMod r) :=
          (Nat.cast_add l (r - l)).symm
        _ = (r : ZMod r) := by rw [hadd]
        _ = 0 := ZMod.natCast_self r
    rw [hneg, card_crossing_neg]
    exact card_crossing_of_le_div_two hr hrl_div

/-- Set-membership reformulation of `card_crossing_halfCircleZMod` for `halfCircleZMod r`. -/
theorem card_crossing_halfCircleZMod_mem {r : ℕ} [NeZero r] (hr : 2 ≤ r) {l : ℕ} (hl : l < r) :
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (x ∈ halfCircleZMod r) ≠ (x + (l : ZMod r) ∈ halfCircleZMod r)).card =
    2 * cycleDist r l :=
  card_crossing_halfCircleZMod hr hl

end Papers.arxiv_2609_05368
