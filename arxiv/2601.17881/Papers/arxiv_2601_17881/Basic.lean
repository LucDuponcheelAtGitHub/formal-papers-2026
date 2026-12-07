module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, Francisco Javier García
   Capitán, "Some Geometric Properties of the Yff Points of a Triangle", arXiv:2601.17881 (v2),
   https://arxiv.org/abs/2601.17881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.BarycentricLine
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Triangle Sides, Area, ETC Centers, Barycentric Inner Products, and Side Reflection

Foundational definitions and barycentric coordinate identities for Euclidean triangles
`T : Affine.Triangle ℝ P` used throughout the formalization of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`).

## Main declarations
* `Papers.arxiv_2601_17881.sideA`, `Papers.arxiv_2601_17881.sideB`,
  `Papers.arxiv_2601_17881.sideC`: side lengths $a = BC$, $b = CA$, $c = AB$.
* `Papers.arxiv_2601_17881.triangleArea`: triangle area $K = \frac{1}{2} a b \sin C$ and Heron
  and circumradius identities.
* `Papers.arxiv_2601_17881.incenterCenter`, `Papers.arxiv_2601_17881.centroidCenter`,
  `Papers.arxiv_2601_17881.circumcenterCenter`, `Papers.arxiv_2601_17881.orthocenterCenter`,
  `Papers.arxiv_2601_17881.ninePointCenter`, `Papers.arxiv_2601_17881.symmedianCenter`,
  `Papers.arxiv_2601_17881.gergonneCenter`, `Papers.arxiv_2601_17881.nagelCenter`,
  `Papers.arxiv_2601_17881.mittenpunktCenter`, `Papers.arxiv_2601_17881.deLongchampsCenter`,
  `Papers.arxiv_2601_17881.schifflerCenter`, `Papers.arxiv_2601_17881.etc28Center`,
  `Papers.arxiv_2601_17881.etc513InfiniteTriple`: ETC triangle centers $X_1, \dots, X_{513}$ and
  their homogeneous barycentric coordinates.
* `Papers.arxiv_2601_17881.baryInfiniteTriple`: infinite point $(q - r : r - p : p - q)$ of a
  barycentric line $px + qy + rz = 0$.
* `Papers.arxiv_2601_17881.reflectAcrossBC`: reflection across side $BC$ and its homogeneous
  barycentric formula.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - `\label{lemma:inf}`: `baryInfiniteTriple`, `baryInfiniteTriple_sum`,
    `baryInfiniteTriple_on_line`, `baryLine_direction_eq_baryInfiniteTriple`,
    `baryLine_parallel_iff_baryInfiniteTriple`.
  - `\label{lemma:BCreflect}`: `reflectAcrossBC`, `reflectAcrossBC_baryPoint`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section SideLengthsAndArea

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Side length $a = \mathrm{dist}(B, C)$ opposite vertex $A = T_0$. -/
noncomputable def sideA (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 1) (T.points 2)

/-- Definitional unfolding of `sideA`. -/
theorem sideA_def (T : Affine.Triangle ℝ P) :
    sideA T = dist (T.points 1) (T.points 2) := rfl

/-- Side length $b = \mathrm{dist}(C, A)$ opposite vertex $B = T_1$. -/
noncomputable def sideB (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 2) (T.points 0)

/-- Definitional unfolding of `sideB`. -/
theorem sideB_def (T : Affine.Triangle ℝ P) :
    sideB T = dist (T.points 2) (T.points 0) := rfl

/-- Side length $c = \mathrm{dist}(A, B)$ opposite vertex $C = T_2$. -/
noncomputable def sideC (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 0) (T.points 1)

/-- Definitional unfolding of `sideC`. -/
theorem sideC_def (T : Affine.Triangle ℝ P) :
    sideC T = dist (T.points 0) (T.points 1) := rfl

/-- Side length $a = \mathrm{dist}(B, C)$ is strictly positive for an `Affine.Triangle`. -/
theorem sideA_pos (T : Affine.Triangle ℝ P) : 0 < sideA T :=
  dist_pos.mpr (T.independent.injective.ne (by decide))

/-- Side length $b = \mathrm{dist}(C, A)$ is strictly positive for an `Affine.Triangle`. -/
theorem sideB_pos (T : Affine.Triangle ℝ P) : 0 < sideB T :=
  dist_pos.mpr (T.independent.injective.ne (by decide))

/-- Side length $c = \mathrm{dist}(A, B)$ is strictly positive for an `Affine.Triangle`. -/
theorem sideC_pos (T : Affine.Triangle ℝ P) : 0 < sideC T :=
  dist_pos.mpr (T.independent.injective.ne (by decide))

/-- Strict positivity of the 16-times-squared-area Heron polynomial from Gram determinant
positivity of an affinely independent triangle. -/
theorem heronPoly16_sides_pos (T : Affine.Triangle ℝ P) :
    0 < heronPoly16 (sideA T) (sideB T) (sideC T) := by
  have hgram := gram_det_pos (triangle_affineIndependent T)
  have h2SA := two_mul_innerFactorA (T.points 0) (T.points 1) (T.points 2)
  rw [innerFactorA_apply] at h2SA
  rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply, sideA_def, sideB_def, sideC_def]
  rw [dist_eq_norm_vsub V (T.points 0) (T.points 1),
    dist_eq_norm_vsub V (T.points 2) (T.points 0),
    dist_eq_norm_vsub V (T.points 1) (T.points 2)] at h2SA ⊢
  rw [show T.points 0 -ᵥ T.points 1 = -(T.points 1 -ᵥ T.points 0) from
      (neg_vsub_eq_vsub_rev _ _).symm,
    show T.points 2 -ᵥ T.points 0 = -(T.points 0 -ᵥ T.points 2) from
      (neg_vsub_eq_vsub_rev _ _).symm,
    norm_neg, norm_neg] at h2SA ⊢
  have hid :
      4 * ‖T.points 0 -ᵥ T.points 2‖ ^ 2 * ‖T.points 1 -ᵥ T.points 0‖ ^ 2 -
          (‖T.points 0 -ᵥ T.points 2‖ ^ 2 + ‖T.points 1 -ᵥ T.points 0‖ ^ 2 -
            ‖T.points 1 -ᵥ T.points 2‖ ^ 2) ^ 2 =
        4 * (‖T.points 1 -ᵥ T.points 0‖ ^ 2 * ‖T.points 2 -ᵥ T.points 0‖ ^ 2 -
          ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫_ℝ ^ 2) := by
    rw [show T.points 2 -ᵥ T.points 0 = -(T.points 0 -ᵥ T.points 2) from
      (neg_vsub_eq_vsub_rev _ _).symm, norm_neg]
    rw [inner_neg_right] at h2SA ⊢
    linear_combination (-2 * ⟪T.points 1 -ᵥ T.points 0, T.points 0 -ᵥ T.points 2⟫_ℝ +
      ‖T.points 1 -ᵥ T.points 0‖ ^ 2 + ‖T.points 0 -ᵥ T.points 2‖ ^ 2 -
      ‖T.points 1 -ᵥ T.points 2‖ ^ 2) * h2SA
  rw [hid]
  linarith

private theorem lt_add_of_heronPoly16_pos {x y z : ℝ}
    (hy : 0 < y) (hz : 0 < z) (hh : 0 < heronPoly16 x y z) :
    x < y + z := by
  rw [heronPoly16_eq_factored] at hh
  by_contra hle
  push Not at hle
  have h1 : -x + y + z ≤ 0 := by linarith
  have h2 : 0 < x - y + z := by linarith
  have h3 : 0 < x + y - z := by linarith
  have h0 : 0 < x + y + z := by linarith
  have hnonpos :
      (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos h0.le h1) h2.le) h3.le
  linarith

/-- Strict triangle inequality $a < b + c$ for an affinely independent triangle. -/
theorem sideA_lt_sideB_add_sideC (T : Affine.Triangle ℝ P) :
    sideA T < sideB T + sideC T :=
  lt_add_of_heronPoly16_pos (sideB_pos T) (sideC_pos T) (heronPoly16_sides_pos T)

/-- Strict triangle inequality $b < c + a$ for an affinely independent triangle. -/
theorem sideB_lt_sideC_add_sideA (T : Affine.Triangle ℝ P) :
    sideB T < sideC T + sideA T := by
  refine lt_add_of_heronPoly16_pos (sideC_pos T) (sideA_pos T) ?_
  have hh := heronPoly16_sides_pos T
  rw [heronPoly16_apply] at hh ⊢
  linarith [show 2 * sideB T ^ 2 * sideC T ^ 2 + 2 * sideC T ^ 2 * sideA T ^ 2 +
      2 * sideA T ^ 2 * sideB T ^ 2 - sideB T ^ 4 - sideC T ^ 4 - sideA T ^ 4 =
    2 * sideA T ^ 2 * sideB T ^ 2 + 2 * sideB T ^ 2 * sideC T ^ 2 +
      2 * sideC T ^ 2 * sideA T ^ 2 - sideA T ^ 4 - sideB T ^ 4 - sideC T ^ 4 by ring]

/-- Strict triangle inequality $c < a + b$ for an affinely independent triangle. -/
theorem sideC_lt_sideA_add_sideB (T : Affine.Triangle ℝ P) :
    sideC T < sideA T + sideB T := by
  refine lt_add_of_heronPoly16_pos (sideA_pos T) (sideB_pos T) ?_
  have hh := heronPoly16_sides_pos T
  rw [heronPoly16_apply] at hh ⊢
  linarith [show 2 * sideC T ^ 2 * sideA T ^ 2 + 2 * sideA T ^ 2 * sideB T ^ 2 +
      2 * sideB T ^ 2 * sideC T ^ 2 - sideC T ^ 4 - sideA T ^ 4 - sideB T ^ 4 =
    2 * sideA T ^ 2 * sideB T ^ 2 + 2 * sideB T ^ 2 * sideC T ^ 2 +
      2 * sideC T ^ 2 * sideA T ^ 2 - sideA T ^ 4 - sideB T ^ 4 - sideC T ^ 4 by ring]

/-- Strict positivity of $b + c - a$. -/
theorem sideB_add_sideC_sub_sideA_pos (T : Affine.Triangle ℝ P) :
    0 < sideB T + sideC T - sideA T :=
  sub_pos.mpr (sideA_lt_sideB_add_sideC T)

/-- Strict positivity of $c + a - b$. -/
theorem sideC_add_sideA_sub_sideB_pos (T : Affine.Triangle ℝ P) :
    0 < sideC T + sideA T - sideB T :=
  sub_pos.mpr (sideB_lt_sideC_add_sideA T)

/-- Strict positivity of $a + b - c$. -/
theorem sideA_add_sideB_sub_sideC_pos (T : Affine.Triangle ℝ P) :
    0 < sideA T + sideB T - sideC T :=
  sub_pos.mpr (sideC_lt_sideA_add_sideB T)

/-- Area $K = \frac{1}{2} a b \sin C$ of a Euclidean triangle `T : Affine.Triangle ℝ P`. -/
noncomputable def triangleArea (T : Affine.Triangle ℝ P) : ℝ :=
  (1 / 2 : ℝ) * sideA T * sideB T * Real.sin (∠ (T.points 0) (T.points 2) (T.points 1))

/-- Definitional unfolding of `triangleArea`. -/
theorem triangleArea_def (T : Affine.Triangle ℝ P) :
    triangleArea T =
      (1 / 2 : ℝ) * sideA T * sideB T * Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) := rfl

/-- Sine of the interior angle at vertex $C$ is strictly positive. -/
theorem sin_angle_C_pos (T : Affine.Triangle ℝ P) :
    0 < Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) := by
  have hnonneg : 0 ≤ Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  have hsq : 0 < Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) ^ 2 := by
    have ha := sideA_pos T
    have hb := sideB_pos T
    have hh := heronPoly16_sides_pos T
    rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply] at hh
    have hcos : sideC T ^ 2 = sideA T ^ 2 + sideB T ^ 2 -
        2 * sideA T * sideB T * Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) := by
      have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (T.points 0) (T.points 2) (T.points 1)
      rw [dist_comm (T.points 0) (T.points 2)] at h
      rw [sideA_def, sideB_def, sideC_def]
      simp only [sq] at *
      linarith
    have h4 :
        4 * sideA T ^ 2 * sideB T ^ 2 *
          Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) ^ 2 =
        4 * sideB T ^ 2 * sideC T ^ 2 - (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2) ^ 2 := by
      rw [Real.sin_sq]
      linear_combination -(2 * sideA T * sideB T *
        Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) +
        sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2) * hcos
    have hab : 0 < 4 * sideA T ^ 2 * sideB T ^ 2 := by positivity
    nlinarith
  exact lt_of_le_of_ne hnonneg (by intro h0; rw [← h0] at hsq; norm_num at hsq)

/-- Area $K$ of an `Affine.Triangle ℝ P` is strictly positive. -/
theorem triangleArea_pos (T : Affine.Triangle ℝ P) : 0 < triangleArea T := by
  rw [triangleArea_def]
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hs := sin_angle_C_pos T
  positivity

/-- Symmetric area formula $K = \frac{1}{2} b c \sin A$. -/
theorem triangleArea_eq_half_sideB_sideC_sin_A (T : Affine.Triangle ℝ P) :
    triangleArea T =
      (1 / 2 : ℝ) * sideB T * sideC T * Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) := by
  rw [triangleArea_def, sideA_def, sideB_def, sideC_def]
  have hsin := sin_angle_mul_dist_eq_sin_angle_mul_dist (T.points 0) (T.points 2) (T.points 1)
  rw [dist_comm (T.points 2) (T.points 1), dist_comm (T.points 1) (T.points 0)] at hsin
  calc
    1 / 2 * dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
        Real.sin (∠ (T.points 0) (T.points 2) (T.points 1))
      = 1 / 2 * dist (T.points 2) (T.points 0) *
          (Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) *
            dist (T.points 1) (T.points 2)) := by ring
    _ = 1 / 2 * dist (T.points 2) (T.points 0) *
          (Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) *
            dist (T.points 0) (T.points 1)) := by rw [hsin]
    _ = 1 / 2 * dist (T.points 2) (T.points 0) * dist (T.points 0) (T.points 1) *
          Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) := by ring

/-- Symmetric area formula $K = \frac{1}{2} c a \sin B$. -/
theorem triangleArea_eq_half_sideC_sideA_sin_B (T : Affine.Triangle ℝ P) :
    triangleArea T =
      (1 / 2 : ℝ) * sideC T * sideA T * Real.sin (∠ (T.points 2) (T.points 1) (T.points 0)) := by
  rw [triangleArea_def, sideA_def, sideB_def, sideC_def]
  have hsin := sin_angle_mul_dist_eq_sin_angle_mul_dist (T.points 2) (T.points 1) (T.points 0)
  rw [dist_comm (T.points 1) (T.points 0), dist_comm (T.points 0) (T.points 2)] at hsin
  calc
    1 / 2 * dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
        Real.sin (∠ (T.points 0) (T.points 2) (T.points 1))
      = 1 / 2 * dist (T.points 1) (T.points 2) *
          (Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) *
            dist (T.points 2) (T.points 0)) := by ring
    _ = 1 / 2 * dist (T.points 1) (T.points 2) *
          (Real.sin (∠ (T.points 2) (T.points 1) (T.points 0)) *
            dist (T.points 0) (T.points 1)) := by rw [← hsin]
    _ = 1 / 2 * dist (T.points 0) (T.points 1) * dist (T.points 1) (T.points 2) *
          Real.sin (∠ (T.points 2) (T.points 1) (T.points 0)) := by ring

/-- Heron's identity $16 K^2 = 2a^2 b^2 + 2b^2 c^2 + 2c^2 a^2 - a^4 - b^4 - c^4$. -/
theorem sixteen_mul_triangleArea_sq (T : Affine.Triangle ℝ P) :
    16 * triangleArea T ^ 2 = heronPoly16 (sideA T) (sideB T) (sideC T) := by
  rw [triangleArea_def, heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply]
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set C := ∠ (T.points 0) (T.points 2) (T.points 1)
  have hcos : c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos C := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 0) (T.points 2) (T.points 1)
    rw [dist_comm (T.points 0) (T.points 2)] at h
    dsimp [a, b, c, C]
    rw [sideA_def, sideB_def, sideC_def]
    simp only [sq] at *
    linarith
  have hsin2 : Real.sin C ^ 2 = 1 - Real.cos C ^ 2 := Real.sin_sq C
  calc
    16 * (1 / 2 * a * b * Real.sin C) ^ 2
      = 4 * a ^ 2 * b ^ 2 * Real.sin C ^ 2 := by ring
    _ = 4 * a ^ 2 * b ^ 2 * (1 - Real.cos C ^ 2) := by rw [hsin2]
    _ = 4 * a ^ 2 * b ^ 2 - (2 * a * b * Real.cos C) ^ 2 := by ring
    _ = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
        rw [show 2 * a * b * Real.cos C = a ^ 2 + b ^ 2 - c ^ 2 by linarith]
    _ = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by ring

/-- Circumradius formula $R = \frac{abc}{4K}$. -/
theorem circumradius_eq_prod_sides_div_four_area (T : Affine.Triangle ℝ P) :
    T.circumradius = sideA T * sideB T * sideC T / (4 * triangleArea T) := by
  have hR_nonneg : 0 ≤ T.circumradius := T.circumradius_nonneg
  have hK_pos : 0 < 4 * triangleArea T := by have := triangleArea_pos T; positivity
  have hrhs_pos : 0 < sideA T * sideB T * sideC T / (4 * triangleArea T) := by
    have := sideA_pos T; have := sideB_pos T; have := sideC_pos T; positivity
  have hsq : T.circumradius ^ 2 = (sideA T * sideB T * sideC T / (4 * triangleArea T)) ^ 2 := by
    have hd : dist (T.points 0) T.circumcenter = T.circumradius :=
      T.dist_circumcenter_eq_circumradius 0
    rw [← hd, ← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def]
    have h2SA : 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2) =
        sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 := by
      rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorA]; ring
    have h2SB : 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2) =
        sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2 := by
      rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorB]; ring
    have h2SC : 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2) =
        sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 := by
      rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorC]; ring
    have h16K := sixteen_mul_triangleArea_sq T
    have hHeron := heronPoly16_sides_pos T
    set a := sideA T
    set b := sideB T
    set c := sideC T
    set SA := innerFactorA (T.points 0) (T.points 1) (T.points 2)
    set SB := innerFactorB (T.points 0) (T.points 1) (T.points 2)
    set SC := innerFactorC (T.points 0) (T.points 1) (T.points 2)
    have hDelta : a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC = (1 / 2 : ℝ) * heronPoly16 a b c := by
      rw [heronPoly16_apply]
      linear_combination (1 / 2 : ℝ) * a ^ 2 * h2SA + (1 / 2 : ℝ) * b ^ 2 * h2SB +
        (1 / 2 : ℝ) * c ^ 2 * h2SC
    have hDne : a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC ≠ 0 := by rw [hDelta]; positivity
    have hsc :
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (‖T.points 1 -ᵥ T.points 2‖ ^ 2 * SA)
          (‖T.points 2 -ᵥ T.points 0‖ ^ 2 * SB)
          (‖T.points 0 -ᵥ T.points 1‖ ^ 2 * SC) =
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA))
          ((a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB))
          ((a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (c ^ 2 * SC)) := by
      rw [← dist_eq_norm_vsub V (T.points 1) (T.points 2),
        ← dist_eq_norm_vsub V (T.points 2) (T.points 0),
        ← dist_eq_norm_vsub V (T.points 0) (T.points 1),
        ← sideA_def, ← sideB_def, ← sideC_def,
        baryPoint_smul (T.points 0) (T.points 1) (T.points 2) (inv_ne_zero hDne)]
    rw [hsc]
    conv_lhs =>
      arg 1
      arg 1
      rw [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [dist_baryPoint_sq_of_sum_eq_one (T.points 0) (T.points 1) (T.points 2)
      (by norm_num) (by field_simp [hDne]),
      ← sideA_def, ← sideB_def, ← sideC_def]
    have hnum :
        a ^ 2 * (0 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB)) *
            (0 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (c ^ 2 * SC)) +
          b ^ 2 * (0 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (c ^ 2 * SC)) *
            (1 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA)) +
          c ^ 2 * (1 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA)) *
            (0 - (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB)) =
        -(a ^ 2 * b ^ 2 * c ^ 2) / (16 * triangleArea T ^ 2) := by
      have hid2 : a ^ 2 * b ^ 2 * c ^ 2 * (SA * SB + SB * SC + SC * SA) =
          a ^ 2 * b ^ 2 * c ^ 2 * ((1 / 4 : ℝ) * heronPoly16 a b c) := by
        rw [heronPoly16_apply]
        linear_combination (1 / 4 : ℝ) * a ^ 2 * b ^ 2 * c ^ 2 *
          (2 * SB * h2SC + (a ^ 2 + b ^ 2 - c ^ 2) * h2SB +
            2 * SC * h2SA + (b ^ 2 + c ^ 2 - a ^ 2) * h2SC +
            2 * SA * h2SB + (c ^ 2 + a ^ 2 - b ^ 2) * h2SA)
      have h16ne : (16 : ℝ) * triangleArea T ^ 2 ≠ 0 := by rw [h16K]; positivity
      rw [hDelta] at hDne ⊢
      rw [h16K]
      field_simp [hDne, hHeron.ne']
      linear_combination 4 * hid2 - heronPoly16 a b c * b ^ 2 * c ^ 2 * (h2SB + h2SC)
    rw [hnum]; field_simp [hK_pos.ne']; ring
  nlinarith

/-- Conway's formula $2 S_A = b^2 + c^2 - a^2$ in terms of triangle side lengths. -/
theorem two_mul_innerFactorA_sides (T : Affine.Triangle ℝ P) :
    2 * innerFactorA (T.points 0) (T.points 1) (T.points 2) =
      sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 := by
  rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorA]; ring

/-- Conway's formula $2 S_B = c^2 + a^2 - b^2$ in terms of triangle side lengths. -/
theorem two_mul_innerFactorB_sides (T : Affine.Triangle ℝ P) :
    2 * innerFactorB (T.points 0) (T.points 1) (T.points 2) =
      sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2 := by
  rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorB]; ring

/-- Conway's formula $2 S_C = a^2 + b^2 - c^2$ in terms of triangle side lengths. -/
theorem two_mul_innerFactorC_sides (T : Affine.Triangle ℝ P) :
    2 * innerFactorC (T.points 0) (T.points 1) (T.points 2) =
      sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 := by
  rw [sideA_def, sideB_def, sideC_def, two_mul_innerFactorC]; ring

/-- Normalization sum
$a^2 S_A + b^2 S_B + c^2 S_C = 8 K^2 = \frac{1}{2} \text{heronPoly16}(a, b, c)$. -/
theorem sum_sq_mul_innerFactor_eq (T : Affine.Triangle ℝ P) :
    sideA T ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2) +
      sideB T ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2) +
      sideC T ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2) =
    (1 / 2 : ℝ) * heronPoly16 (sideA T) (sideB T) (sideC T) := by
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  rw [heronPoly16_apply]
  linear_combination (1 / 2 : ℝ) * sideA T ^ 2 * h2SA + (1 / 2 : ℝ) * sideB T ^ 2 * h2SB +
    (1 / 2 : ℝ) * sideC T ^ 2 * h2SC

end SideLengthsAndArea

section ETCCenters

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- ETC center $X_1$: the incenter `T.incenter` of triangle `T`. -/
noncomputable def incenterCenter (T : Affine.Triangle ℝ P) : P :=
  T.incenter

/-- Definitional unfolding of `incenterCenter`. -/
theorem incenterCenter_def (T : Affine.Triangle ℝ P) :
    incenterCenter T = T.incenter := rfl

/-- Homogeneous barycentric coordinates $(a : b : c)$ of the incenter $X_1$. -/
theorem incenterCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    incenterCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (sideA T) (sideB T) (sideC T) := by
  rw [incenterCenter_def, T.incenter_eq_affineCombination, baryPoint_def]
  have hp : T.points = ![T.points 0, T.points 1, T.points 2] := by
    ext i; fin_cases i <;> rfl
  rw [hp]
  congr 1
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have habc : sideA T + sideB T + sideC T ≠ 0 := by positivity
  have hh0 : T.height 0 * sideA T = 2 * triangleArea T := by
    rw [T.height_eq_sin_mul_dist (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
      triangleArea_eq_half_sideC_sideA_sin_B, sideA_def, sideC_def,
      angle_comm (T.points 0) (T.points 1) (T.points 2)]
    ring
  have hh1 : T.height 1 * sideB T = 2 * triangleArea T := by
    rw [T.height_eq_sin_mul_dist (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide),
      triangleArea_def, sideA_def, sideB_def,
      angle_comm (T.points 1) (T.points 2) (T.points 0)]
    ring
  have hh2 : T.height 2 * sideC T = 2 * triangleArea T := by
    rw [T.height_eq_sin_mul_dist (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide),
      triangleArea_eq_half_sideB_sideC_sin_A, sideB_def, sideC_def,
      angle_comm (T.points 2) (T.points 0) (T.points 1)]
    ring
  have hK : 2 * triangleArea T ≠ 0 := mul_ne_zero two_ne_zero (triangleArea_pos T).ne'
  have hinv0 : (T.height 0)⁻¹ = sideA T / (2 * triangleArea T) := by
    rw [eq_div_iff hK, inv_mul_eq_iff_eq_mul₀]
    · exact hh0.symm
    · intro h0; rw [h0, zero_mul] at hh0; exact hK hh0.symm
  have hinv1 : (T.height 1)⁻¹ = sideB T / (2 * triangleArea T) := by
    rw [eq_div_iff hK, inv_mul_eq_iff_eq_mul₀]
    · exact hh1.symm
    · intro h1; rw [h1, zero_mul] at hh1; exact hK hh1.symm
  have hinv2 : (T.height 2)⁻¹ = sideC T / (2 * triangleArea T) := by
    rw [eq_div_iff hK, inv_mul_eq_iff_eq_mul₀]
    · exact hh2.symm
    · intro h2; rw [h2, zero_mul] at hh2; exact hK hh2.symm
  ext i
  rw [Affine.Simplex.excenterWeights, baryWeights_def, Fin.sum_univ_three]
  simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, hinv0, hinv1, hinv2]
  fin_cases i <;> simp <;> field_simp [habc, hK] <;> linarith [hh0, hh1, hh2]

/-- ETC center $X_2$: the centroid `T.centroid` of triangle `T`. -/
noncomputable def centroidCenter (T : Affine.Triangle ℝ P) : P :=
  T.centroid

/-- Definitional unfolding of `centroidCenter`. -/
theorem centroidCenter_def (T : Affine.Triangle ℝ P) :
    centroidCenter T = T.centroid := rfl

/-- Homogeneous barycentric coordinates $(1 : 1 : 1)$ of the centroid $X_2$. -/
theorem centroidCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    centroidCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1 :=
  (baryPoint_triangle_one_one_one T).symm

/-- ETC center $X_3$: the circumcenter `T.circumcenter` of triangle `T`. -/
noncomputable def circumcenterCenter (T : Affine.Triangle ℝ P) : P :=
  T.circumcenter

/-- Definitional unfolding of `circumcenterCenter`. -/
theorem circumcenterCenter_def (T : Affine.Triangle ℝ P) :
    circumcenterCenter T = T.circumcenter := rfl

/-- Homogeneous barycentric coordinates $(a^2 S_A : b^2 S_B : c^2 S_C)$ of $X_3$. -/
theorem circumcenterCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    circumcenterCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (sideA T ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2))
        (sideB T ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2))
        (sideC T ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2)) := by
  rw [circumcenterCenter_def, ← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def,
    sideA_def, sideB_def, sideC_def, dist_eq_norm_vsub V (T.points 1) (T.points 2),
    dist_eq_norm_vsub V (T.points 2) (T.points 0), dist_eq_norm_vsub V (T.points 0) (T.points 1)]

/-- ETC center $X_4$: the orthocenter `T.orthocenter` of triangle `T`. -/
noncomputable def orthocenterCenter (T : Affine.Triangle ℝ P) : P :=
  T.orthocenter

/-- Definitional unfolding of `orthocenterCenter`. -/
theorem orthocenterCenter_def (T : Affine.Triangle ℝ P) :
    orthocenterCenter T = T.orthocenter := rfl

/-- Homogeneous barycentric coordinates $(S_B S_C : S_C S_A : S_A S_B)$ of $X_4$. -/
theorem orthocenterCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    orthocenterCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (innerFactorB (T.points 0) (T.points 1) (T.points 2) *
          innerFactorC (T.points 0) (T.points 1) (T.points 2))
        (innerFactorC (T.points 0) (T.points 1) (T.points 2) *
          innerFactorA (T.points 0) (T.points 1) (T.points 2))
        (innerFactorA (T.points 0) (T.points 1) (T.points 2) *
          innerFactorB (T.points 0) (T.points 1) (T.points 2)) := by
  rw [orthocenterCenter_def, ← baryOrthocenter_eq_orthocenter T, baryOrthocenter_def]

/-- ETC center $X_5$: the nine-point center `T.ninePointCircle.center` of triangle `T`. -/
noncomputable def ninePointCenter (T : Affine.Triangle ℝ P) : P :=
  T.ninePointCircle.center

/-- Definitional unfolding of `ninePointCenter`. -/
theorem ninePointCenter_def (T : Affine.Triangle ℝ P) :
    ninePointCenter T = T.ninePointCircle.center := rfl

/-- Homogeneous barycentric coordinates
$(a^2(b^2+c^2) - (b^2-c^2)^2 : b^2(c^2+a^2) - (c^2-a^2)^2 : c^2(a^2+b^2) - (a^2-b^2)^2)$
of the nine-point center $X_5$. -/
theorem ninePointCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    ninePointCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (sideA T ^ 2 * (sideB T ^ 2 + sideC T ^ 2) - (sideB T ^ 2 - sideC T ^ 2) ^ 2)
        (sideB T ^ 2 * (sideC T ^ 2 + sideA T ^ 2) - (sideC T ^ 2 - sideA T ^ 2) ^ 2)
        (sideC T ^ 2 * (sideA T ^ 2 + sideB T ^ 2) - (sideA T ^ 2 - sideB T ^ 2) ^ 2) := by
  rw [ninePointCenter_def, T.ninePointCircle_center]
  norm_num only [Nat.cast_ofNat]
  have hO : T.circumcenter =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (sideA T ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2))
        (sideB T ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2))
        (sideC T ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2)) :=
    circumcenterCenter_eq_baryPoint T
  have hG : T.centroid = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1 :=
    (baryPoint_triangle_one_one_one T).symm
  have hHeron := heronPoly16_sides_pos T
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  have hDelta := sum_sq_mul_innerFactor_eq T
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set SA := innerFactorA A B C
  set SB := innerFactorB A B C
  set SC := innerFactorC A B C
  have hKpos : 0 < a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC := by
    rw [hDelta]; positivity
  have hK : a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC ≠ 0 := hKpos.ne'
  have hsum5 :
      (a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2) +
        (b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2) +
        (c ^ 2 * (a ^ 2 + b ^ 2) - (a ^ 2 - b ^ 2) ^ 2) =
      4 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) := by
    linear_combination -2 * a ^ 2 * h2SA - 2 * b ^ 2 * h2SB - 2 * c ^ 2 * h2SC
  have hsum5_ne :
      (a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2) +
        (b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2) +
        (c ^ 2 * (a ^ 2 + b ^ 2) - (a ^ 2 - b ^ 2) ^ 2) ≠ 0 := by
    rw [hsum5]; exact mul_ne_zero (by norm_num) hK
  have hGO :
      ((3 / 2 : ℝ)) • (T.centroid -ᵥ T.circumcenter) =
        ((3 / 2 : ℝ) * (((1 : ℝ) + 1 + 1)⁻¹ * 1 -
          (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA))) • (A -ᵥ C) +
        ((3 / 2 : ℝ) * (((1 : ℝ) + 1 + 1)⁻¹ * 1 -
          (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB))) • (B -ᵥ C) := by
    rw [hG, hO, baryPoint_vsub_baryPoint A B C (by norm_num : (1 : ℝ) + 1 + 1 ≠ 0) hK,
      smul_add, smul_smul, smul_smul]
  have h5O :
      baryPoint A B C
        (a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2)
        (b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2)
        (c ^ 2 * (a ^ 2 + b ^ 2) - (a ^ 2 - b ^ 2) ^ 2) -ᵥ T.circumcenter =
      ((4 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ *
        (a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2) -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA)) • (A -ᵥ C) +
      ((4 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ *
        (b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2) -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB)) • (B -ᵥ C) := by
    rw [hO, baryPoint_vsub_baryPoint A B C hsum5_ne hK, hsum5]
  have hwA :
      (4 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ *
        (a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2) -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA) =
      (3 / 2 : ℝ) * (((1 : ℝ) + 1 + 1)⁻¹ * 1 -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA)) := by
    have h1 : a ^ 2 * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2) ^ 2 =
        2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) - 2 * (a ^ 2 * SA) := by
      linear_combination -b ^ 2 * h2SB - c ^ 2 * h2SC
    rw [h1]; field_simp [hK]; ring
  have hwB :
      (4 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ *
        (b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2) -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB) =
      (3 / 2 : ℝ) * (((1 : ℝ) + 1 + 1)⁻¹ * 1 -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB)) := by
    have h1 : b ^ 2 * (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) ^ 2 =
        2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) - 2 * (b ^ 2 * SB) := by
      linear_combination -c ^ 2 * h2SC - a ^ 2 * h2SA
    rw [h1]; field_simp [hK]; ring
  rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev (baryPoint A B C _ _ _) T.circumcenter, hGO, h5O, hwA, hwB]
  module

/-- ETC center $X_6$: the symmedian point $(a^2 : b^2 : c^2)$. -/
noncomputable def symmedianCenter (T : Affine.Triangle ℝ P) : P :=
  symmedianPoint (T.points 0) (T.points 1) (T.points 2)

/-- Definitional unfolding of `symmedianCenter`. -/
theorem symmedianCenter_def (T : Affine.Triangle ℝ P) :
    symmedianCenter T = symmedianPoint (T.points 0) (T.points 1) (T.points 2) := rfl

/-- ETC center $X_7$: the Gergonne point
$((c + a - b)(a + b - c) : (b + c - a)(a + b - c) : (b + c - a)(c + a - b))$. -/
noncomputable def gergonneCenter (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    ((sideC T + sideA T - sideB T) * (sideA T + sideB T - sideC T))
    ((sideB T + sideC T - sideA T) * (sideA T + sideB T - sideC T))
    ((sideB T + sideC T - sideA T) * (sideC T + sideA T - sideB T))

/-- Definitional unfolding of `gergonneCenter`. -/
theorem gergonneCenter_def (T : Affine.Triangle ℝ P) :
    gergonneCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      ((sideC T + sideA T - sideB T) * (sideA T + sideB T - sideC T))
      ((sideB T + sideC T - sideA T) * (sideA T + sideB T - sideC T))
      ((sideB T + sideC T - sideA T) * (sideC T + sideA T - sideB T)) := rfl

/-- ETC center $X_8$: the Nagel point $(b + c - a : c + a - b : a + b - c)$. -/
noncomputable def nagelCenter (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (sideB T + sideC T - sideA T) (sideC T + sideA T - sideB T) (sideA T + sideB T - sideC T)

/-- Definitional unfolding of `nagelCenter`. -/
theorem nagelCenter_def (T : Affine.Triangle ℝ P) :
    nagelCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (sideB T + sideC T - sideA T) (sideC T + sideA T - sideB T) (sideA T + sideB T - sideC T) :=
  rfl

/-- ETC center $X_9$: the Mittenpunkt $(a(b + c - a) : b(c + a - b) : c(a + b - c))$. -/
noncomputable def mittenpunktCenter (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (sideA T * (sideB T + sideC T - sideA T))
    (sideB T * (sideC T + sideA T - sideB T))
    (sideC T * (sideA T + sideB T - sideC T))

/-- Definitional unfolding of `mittenpunktCenter`. -/
theorem mittenpunktCenter_def (T : Affine.Triangle ℝ P) :
    mittenpunktCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (sideA T * (sideB T + sideC T - sideA T))
      (sideB T * (sideC T + sideA T - sideB T))
      (sideC T * (sideA T + sideB T - sideC T)) := rfl

/-- ETC center $X_{20}$: the de Longchamps point, obtained by reflecting the orthocenter $X_4$
across the circumcenter $X_3$. -/
noncomputable def deLongchampsCenter (T : Affine.Triangle ℝ P) : P :=
  EuclideanGeometry.reflection (affineSpan ℝ ({T.circumcenter} : Set P)) T.orthocenter

/-- Definitional unfolding of `deLongchampsCenter`. -/
theorem deLongchampsCenter_def (T : Affine.Triangle ℝ P) :
    deLongchampsCenter T =
      EuclideanGeometry.reflection (affineSpan ℝ ({T.circumcenter} : Set P)) T.orthocenter := rfl

/-- Homogeneous barycentric coordinates
$(3a^4 - 2a^2b^2 - 2a^2c^2 - b^4 + 2b^2c^2 - c^4 ::)$ of the de Longchamps point $X_{20}$. -/
theorem deLongchampsCenter_eq_baryPoint (T : Affine.Triangle ℝ P) :
    deLongchampsCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (3 * sideA T ^ 4 - 2 * sideA T ^ 2 * sideB T ^ 2 - 2 * sideA T ^ 2 * sideC T ^ 2 -
          sideB T ^ 4 + 2 * sideB T ^ 2 * sideC T ^ 2 - sideC T ^ 4)
        (3 * sideB T ^ 4 - 2 * sideB T ^ 2 * sideC T ^ 2 - 2 * sideB T ^ 2 * sideA T ^ 2 -
          sideC T ^ 4 + 2 * sideC T ^ 2 * sideA T ^ 2 - sideA T ^ 4)
        (3 * sideC T ^ 4 - 2 * sideC T ^ 2 * sideA T ^ 2 - 2 * sideC T ^ 2 * sideB T ^ 2 -
          sideA T ^ 4 + 2 * sideA T ^ 2 * sideB T ^ 2 - sideB T ^ 4) := by
  rw [deLongchampsCenter_def]
  have hrefl :
      EuclideanGeometry.reflection (affineSpan ℝ ({T.circumcenter} : Set P)) T.orthocenter =
        (T.circumcenter -ᵥ T.orthocenter) +ᵥ T.circumcenter := by
    have hmem : T.circumcenter ∈ affineSpan ℝ ({T.circumcenter} : Set P) :=
      subset_affineSpan ℝ _ (Set.mem_singleton _)
    have horth :
        T.orthocenter -ᵥ T.circumcenter ∈
          (affineSpan ℝ ({T.circumcenter} : Set P)).directionᗮ := by
      rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_orthogonal]
      intro u hu
      simp only [Submodule.mem_bot] at hu
      simp [hu]
    calc
      EuclideanGeometry.reflection (affineSpan ℝ ({T.circumcenter} : Set P)) T.orthocenter
        = EuclideanGeometry.reflection (affineSpan ℝ ({T.circumcenter} : Set P))
            ((T.orthocenter -ᵥ T.circumcenter) +ᵥ T.circumcenter) := by
          rw [vsub_vadd]
      _ = -(T.orthocenter -ᵥ T.circumcenter) +ᵥ T.circumcenter :=
          EuclideanGeometry.reflection_orthogonal_vadd hmem horth
      _ = (T.circumcenter -ᵥ T.orthocenter) +ᵥ T.circumcenter := by
          rw [neg_vsub_eq_vsub_rev]
  rw [hrefl]
  have hO : T.circumcenter =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (sideA T ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2))
        (sideB T ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2))
        (sideC T ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2)) :=
    circumcenterCenter_eq_baryPoint T
  have hH : T.orthocenter =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (innerFactorB (T.points 0) (T.points 1) (T.points 2) *
          innerFactorC (T.points 0) (T.points 1) (T.points 2))
        (innerFactorC (T.points 0) (T.points 1) (T.points 2) *
          innerFactorA (T.points 0) (T.points 1) (T.points 2))
        (innerFactorA (T.points 0) (T.points 1) (T.points 2) *
          innerFactorB (T.points 0) (T.points 1) (T.points 2)) :=
    orthocenterCenter_eq_baryPoint T
  have hHeron := heronPoly16_sides_pos T
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  have hDelta := sum_sq_mul_innerFactor_eq T
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set SA := innerFactorA A B C
  set SB := innerFactorB A B C
  set SC := innerFactorC A B C
  have hKpos : 0 < a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC := by
    rw [hDelta]; positivity
  have hK : a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC ≠ 0 := hKpos.ne'
  have hHsum : SB * SC + SC * SA + SA * SB = (1 / 4 : ℝ) * heronPoly16 a b c := by
    rw [heronPoly16_apply]
    linear_combination (1 / 4 : ℝ) * (2 * SB * h2SC + (a ^ 2 + b ^ 2 - c ^ 2) * h2SB +
      2 * SC * h2SA + (b ^ 2 + c ^ 2 - a ^ 2) * h2SC +
      2 * SA * h2SB + (c ^ 2 + a ^ 2 - b ^ 2) * h2SA)
  have hHne : SB * SC + SC * SA + SA * SB ≠ 0 := by
    rw [hHsum]; positivity
  set wA := 3 * a ^ 4 - 2 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 -
    b ^ 4 + 2 * b ^ 2 * c ^ 2 - c ^ 4
  set wB := 3 * b ^ 4 - 2 * b ^ 2 * c ^ 2 - 2 * b ^ 2 * a ^ 2 -
    c ^ 4 + 2 * c ^ 2 * a ^ 2 - a ^ 4
  set wC := 3 * c ^ 4 - 2 * c ^ 2 * a ^ 2 - 2 * c ^ 2 * b ^ 2 -
    a ^ 4 + 2 * a ^ 2 * b ^ 2 - b ^ 4
  have hwSum : wA + wB + wC = -2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) := by
    dsimp [wA, wB, wC]
    linear_combination a ^ 2 * h2SA + b ^ 2 * h2SB + c ^ 2 * h2SC
  have hwSum_ne : wA + wB + wC ≠ 0 := by
    rw [hwSum]; exact mul_ne_zero (by norm_num) hK
  have hOH :
      T.circumcenter -ᵥ T.orthocenter =
        ((a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA) -
          (SB * SC + SC * SA + SA * SB)⁻¹ * (SB * SC)) • (A -ᵥ C) +
        ((a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB) -
          (SB * SC + SC * SA + SA * SB)⁻¹ * (SC * SA)) • (B -ᵥ C) := by
    rw [hO, hH, baryPoint_vsub_baryPoint A B C hK hHne]
  have hWO :
      baryPoint A B C wA wB wC -ᵥ T.circumcenter =
        ((-2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ * wA -
          (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA)) • (A -ᵥ C) +
        ((-2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ * wB -
          (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB)) • (B -ᵥ C) := by
    rw [hO, baryPoint_vsub_baryPoint A B C hwSum_ne hK, hwSum]
  have hidA : wA = 4 * (SB * SC) - 4 * (a ^ 2 * SA) := by
    dsimp [wA]
    linear_combination 2 * a ^ 2 * h2SA - 2 * SB * h2SC - (a ^ 2 + b ^ 2 - c ^ 2) * h2SB
  have hidB : wB = 4 * (SC * SA) - 4 * (b ^ 2 * SB) := by
    dsimp [wB]
    linear_combination 2 * b ^ 2 * h2SB - 2 * SC * h2SA - (b ^ 2 + c ^ 2 - a ^ 2) * h2SC
  have hidH :
      SB * SC + SC * SA + SA * SB = (1 / 2 : ℝ) * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) := by
    rw [hHsum, hDelta]; ring
  have hcA :
      (-2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ * wA -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA) =
      (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (a ^ 2 * SA) -
        (SB * SC + SC * SA + SA * SB)⁻¹ * (SB * SC) := by
    rw [hidA, hidH]; field_simp [hK]; ring
  have hcB :
      (-2 * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC))⁻¹ * wB -
        (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB) =
      (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC)⁻¹ * (b ^ 2 * SB) -
        (SB * SC + SC * SA + SA * SB)⁻¹ * (SC * SA) := by
    rw [hidB, hidH]; field_simp [hK]; ring
  rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev (baryPoint A B C wA wB wC) T.circumcenter, hOH, hWO, hcA, hcB]
  module

/-- ETC center $X_{21}$: the Schiffler point
$(a(c + a)(a + b)(b + c - a) : b(a + b)(b + c)(c + a - b) : c(b + c)(c + a)(a + b - c))$,
where the Euler lines of $\triangle IBC$, $\triangle ICA$, $\triangle IAB$, and $\triangle ABC$
concur. -/
noncomputable def schifflerCenter (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T))
    (sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T))
    (sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T))

/-- Definitional unfolding of `schifflerCenter`. -/
theorem schifflerCenter_def (T : Affine.Triangle ℝ P) :
    schifflerCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T))
      (sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T))
      (sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T)) :=
  rfl

/-- ETC center $X_{28}$ with homogeneous barycentric coordinates
$(a(c+a)(a+b) S_B S_C : b(a+b)(b+c) S_C S_A : c(b+c)(c+a) S_A S_B)$. -/
noncomputable def etc28Center (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (sideA T * (sideC T + sideA T) * (sideA T + sideB T) *
      innerFactorB (T.points 0) (T.points 1) (T.points 2) *
      innerFactorC (T.points 0) (T.points 1) (T.points 2))
    (sideB T * (sideA T + sideB T) * (sideB T + sideC T) *
      innerFactorC (T.points 0) (T.points 1) (T.points 2) *
      innerFactorA (T.points 0) (T.points 1) (T.points 2))
    (sideC T * (sideB T + sideC T) * (sideC T + sideA T) *
      innerFactorA (T.points 0) (T.points 1) (T.points 2) *
      innerFactorB (T.points 0) (T.points 1) (T.points 2))

/-- Definitional unfolding of `etc28Center`. -/
theorem etc28Center_def (T : Affine.Triangle ℝ P) :
    etc28Center T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (sideA T * (sideC T + sideA T) * (sideA T + sideB T) *
        innerFactorB (T.points 0) (T.points 1) (T.points 2) *
        innerFactorC (T.points 0) (T.points 1) (T.points 2))
      (sideB T * (sideA T + sideB T) * (sideB T + sideC T) *
        innerFactorC (T.points 0) (T.points 1) (T.points 2) *
        innerFactorA (T.points 0) (T.points 1) (T.points 2))
      (sideC T * (sideB T + sideC T) * (sideC T + sideA T) *
        innerFactorA (T.points 0) (T.points 1) (T.points 2) *
        innerFactorB (T.points 0) (T.points 1) (T.points 2)) := rfl

/-- ETC infinite center $X_{513} = (a(b - c) : b(c - a) : c(a - b))$, the point at infinity on
the line $Y_1 Y_2$. -/
noncomputable def etc513InfiniteTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (sideA T * (sideB T - sideC T), sideB T * (sideC T - sideA T), sideC T * (sideA T - sideB T))

/-- Definitional unfolding of `etc513InfiniteTriple`. -/
theorem etc513InfiniteTriple_def (T : Affine.Triangle ℝ P) :
    etc513InfiniteTriple T =
      (sideA T * (sideB T - sideC T), sideB T * (sideC T - sideA T),
        sideC T * (sideA T - sideB T)) :=
  rfl

/-- The homogeneous coordinates of $X_{513}$ sum to $0$ (it is an infinite point). -/
theorem etc513InfiniteTriple_sum (T : Affine.Triangle ℝ P) :
    (etc513InfiniteTriple T).1 + (etc513InfiniteTriple T).2.1 +
      (etc513InfiniteTriple T).2.2 = 0 := by
  rw [etc513InfiniteTriple_def]; ring

end ETCCenters

section BarycentricInnerAndReflection

/-- Homogeneous coordinates $(q - r, r - p, p - q)$ of the infinite point on the line
$px + qy + rz = 0$. -/
def baryInfiniteTriple {R : Type*} [Ring R] (p q r : R) : R × R × R :=
  (q - r, r - p, p - q)

/-- Definitional unfolding of `baryInfiniteTriple`. -/
theorem baryInfiniteTriple_def {R : Type*} [Ring R] (p q r : R) :
    baryInfiniteTriple p q r = (q - r, r - p, p - q) := rfl

/-- The coordinates of `baryInfiniteTriple p q r` sum to $0$ (line at infinity $x + y + z = 0$). -/
@[simp, grind =]
theorem baryInfiniteTriple_sum {R : Type*} [Ring R] (p q r : R) :
    (baryInfiniteTriple p q r).1 + (baryInfiniteTriple p q r).2.1 +
      (baryInfiniteTriple p q r).2.2 = 0 := by
  rw [baryInfiniteTriple_def]
  simp only [sub_eq_add_neg, add_assoc]
  rw [neg_add_cancel_left, neg_add_cancel_left, add_neg_cancel]

/-- `baryInfiniteTriple p q r` satisfies the homogeneous line equation $px + qy + rz = 0$. -/
@[simp, grind =]
theorem baryInfiniteTriple_on_line {R : Type*} [CommRing R] (p q r : R) :
    p * (baryInfiniteTriple p q r).1 + q * (baryInfiniteTriple p q r).2.1 +
      r * (baryInfiniteTriple p q r).2.2 = 0 := by
  rw [baryInfiniteTriple_def]; ring

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Geometric link for Lemma 2.3: the direction of the barycentric line
$px + qy + rz = 0$ is spanned by the displacement vector associated with the infinite point
`(baryInfiniteTriple p q r) = (q - r, r - p, p - q)`. -/
theorem baryLine_direction_eq_baryInfiniteTriple (T : Affine.Triangle ℝ P) {p q r : ℝ}
    (hnd : IsBaryNonDegenerate p q r) :
    (baryLine (triangle_affineIndependent T) p q r).direction =
      ℝ ∙ baryDisp (T.points 0) (T.points 1) (T.points 2)
        (baryInfiniteTriple p q r).1 (baryInfiniteTriple p q r).2.1 := by
  rw [direction_baryLine (triangle_affineIndependent T) hnd, baryInfiniteTriple_def]

/-- Two non-degenerate barycentric lines are parallel if and only if their infinite points
`baryInfiniteTriple p₁ q₁ r₁` and `baryInfiniteTriple p₂ q₂ r₂` are proportional. -/
theorem baryLine_parallel_iff_baryInfiniteTriple (T : Affine.Triangle ℝ P)
    {p₁ q₁ r₁ p₂ q₂ r₂ : ℝ}
    (h₁ : IsBaryNonDegenerate p₁ q₁ r₁) (h₂ : IsBaryNonDegenerate p₂ q₂ r₂) :
    AffineSubspace.Parallel (baryLine (triangle_affineIndependent T) p₁ q₁ r₁)
        (baryLine (triangle_affineIndependent T) p₂ q₂ r₂) ↔
      baryCross (baryInfiniteTriple p₁ q₁ r₁) (baryInfiniteTriple p₂ q₂ r₂) = (0, 0, 0) := by
  rw [baryLine_parallel_iff (triangle_affineIndependent T) h₁ h₂, areBaryParallel_iff,
    baryCross_def, baryInfiniteTriple_def, baryInfiniteTriple_def, baryDet3_apply]
  dsimp only
  have hc1 : (r₁ - p₁) * (p₂ - q₂) - (p₁ - q₁) * (r₂ - p₂) =
      q₁ * r₂ - r₁ * q₂ + r₁ * p₂ - p₁ * r₂ + p₁ * q₂ - q₁ * p₂ := by ring
  have hc2 : (p₁ - q₁) * (q₂ - r₂) - (q₁ - r₁) * (p₂ - q₂) =
      q₁ * r₂ - r₁ * q₂ + r₁ * p₂ - p₁ * r₂ + p₁ * q₂ - q₁ * p₂ := by ring
  have hc3 : (q₁ - r₁) * (r₂ - p₂) - (r₁ - p₁) * (q₂ - r₂) =
      q₁ * r₂ - r₁ * q₂ + r₁ * p₂ - p₁ * r₂ + p₁ * q₂ - q₁ * p₂ := by ring
  have hdet : 1 * (q₁ * r₂ - r₁ * q₂) + 1 * (r₁ * p₂ - p₁ * r₂) + 1 * (p₁ * q₂ - q₁ * p₂) =
      q₁ * r₂ - r₁ * q₂ + r₁ * p₂ - p₁ * r₂ + p₁ * q₂ - q₁ * p₂ := by ring
  rw [hc1, hc2, hc3, hdet]
  exact ⟨fun h0 ↦ by simp [h0], fun h0 ↦ congrArg Prod.fst h0⟩

/-- Inner product of two barycentric displacement vectors expressed in terms of side lengths
$a, b, c$ and $S_C = \frac{1}{2}(a^2 + b^2 - c^2)$. -/
theorem inner_baryDisp (T : Affine.Triangle ℝ P) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁,
      baryDisp (T.points 0) (T.points 1) (T.points 2) x₂ y₂⟫_ℝ =
      x₁ * x₂ * sideB T ^ 2 + y₁ * y₂ * sideA T ^ 2 +
        (x₁ * y₂ + y₁ * x₂) * innerFactorC (T.points 0) (T.points 1) (T.points 2) := by
  rw [baryDisp_def, baryDisp_def, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
  have hAC : ⟪T.points 0 -ᵥ T.points 2, T.points 0 -ᵥ T.points 2⟫_ℝ = sideB T ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, dist_comm, sideB_def]
  have hBC : ⟪T.points 1 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ = sideA T ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, sideA_def]
  have hACBC : ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ =
      innerFactorC (T.points 0) (T.points 1) (T.points 2) :=
    (innerFactorC_apply (T.points 0) (T.points 1) (T.points 2)).symm
  have hBCAC : ⟪T.points 1 -ᵥ T.points 2, T.points 0 -ᵥ T.points 2⟫_ℝ =
      innerFactorC (T.points 0) (T.points 1) (T.points 2) := by
    rw [real_inner_comm]; exact hACBC
  simp only [RCLike.conj_to_real, hAC, hBC, hACBC, hBCAC]
  ring

/-- Inner product between two homogeneous barycentric segments
$\langle P_1 -_{\mathrm{v}} P_2, Q_1 -_{\mathrm{v}} Q_2 \rangle$. -/
theorem inner_baryPoint_vsub_baryPoint (T : Affine.Triangle ℝ P)
    {x₁ y₁ z₁ x₂ y₂ z₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0)
    (ht₁ : u₁ + v₁ + w₁ ≠ 0) (ht₂ : u₂ + v₂ + w₂ ≠ 0) :
    ⟪baryPoint (T.points 0) (T.points 1) (T.points 2) x₁ y₁ z₁ -ᵥ
        baryPoint (T.points 0) (T.points 1) (T.points 2) x₂ y₂ z₂,
      baryPoint (T.points 0) (T.points 1) (T.points 2) u₁ v₁ w₁ -ᵥ
        baryPoint (T.points 0) (T.points 1) (T.points 2) u₂ v₂ w₂⟫_ℝ =
      ((x₁ + y₁ + z₁)⁻¹ * x₁ - (x₂ + y₂ + z₂)⁻¹ * x₂) *
          ((u₁ + v₁ + w₁)⁻¹ * u₁ - (u₂ + v₂ + w₂)⁻¹ * u₂) * sideB T ^ 2 +
        ((x₁ + y₁ + z₁)⁻¹ * y₁ - (x₂ + y₂ + z₂)⁻¹ * y₂) *
          ((u₁ + v₁ + w₁)⁻¹ * v₁ - (u₂ + v₂ + w₂)⁻¹ * v₂) * sideA T ^ 2 +
        (((x₁ + y₁ + z₁)⁻¹ * x₁ - (x₂ + y₂ + z₂)⁻¹ * x₂) *
            ((u₁ + v₁ + w₁)⁻¹ * v₁ - (u₂ + v₂ + w₂)⁻¹ * v₂) +
          ((x₁ + y₁ + z₁)⁻¹ * y₁ - (x₂ + y₂ + z₂)⁻¹ * y₂) *
            ((u₁ + v₁ + w₁)⁻¹ * u₁ - (u₂ + v₂ + w₂)⁻¹ * u₂)) *
          innerFactorC (T.points 0) (T.points 1) (T.points 2) := by
  rw [baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) hs₁ hs₂,
    baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) ht₁ ht₂,
    ← baryDisp_def, ← baryDisp_def, inner_baryDisp]

/-- Reflection of a point $P$ across side line $BC$ of triangle `T`. -/
noncomputable def reflectAcrossBC (T : Affine.Triangle ℝ P) (X : P) : P :=
  EuclideanGeometry.reflection line[ℝ, T.points 1, T.points 2] X

/-- Definitional unfolding of `reflectAcrossBC`. -/
theorem reflectAcrossBC_def (T : Affine.Triangle ℝ P) (X : P) :
    reflectAcrossBC T X = EuclideanGeometry.reflection line[ℝ, T.points 1, T.points 2] X := rfl

/-- Homogeneous barycentric formula for reflection about side $BC$:
if $P = (p : q : r)$ with $p + q + r \ne 0$, then its reflection across $BC$ has coordinates
$(a^2 p : (c^2 - b^2) p - a^2 (p + q) : (b^2 - c^2) p - a^2 (p + r))$. -/
theorem reflectAcrossBC_baryPoint (T : Affine.Triangle ℝ P) {p q r : ℝ} (hpqr : p + q + r ≠ 0) :
    reflectAcrossBC T (baryPoint (T.points 0) (T.points 1) (T.points 2) p q r) =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (sideA T ^ 2 * p)
        ((sideC T ^ 2 - sideB T ^ 2) * p - sideA T ^ 2 * (p + q))
        ((sideB T ^ 2 - sideC T ^ 2) * p - sideA T ^ 2 * (p + r)) := by
  have h2SC := two_mul_innerFactorC_sides T
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set P₀ := baryPoint A B C p q r
  set q₁ := sideA T ^ 2 * p
  set q₂ := (sideC T ^ 2 - sideB T ^ 2) * p - sideA T ^ 2 * (p + q)
  set q₃ := (sideB T ^ 2 - sideC T ^ 2) * p - sideA T ^ 2 * (p + r)
  set Q₀ := baryPoint A B C q₁ q₂ q₃
  have ha : sideA T ≠ 0 := (sideA_pos T).ne'
  have hqsum : q₁ + q₂ + q₃ = -sideA T ^ 2 * (p + q + r) := by dsimp [q₁, q₂, q₃]; ring
  have hqsum_ne : q₁ + q₂ + q₃ ≠ 0 := by
    rw [hqsum]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha)) hpqr
  have hmid : midpoint ℝ P₀ Q₀ ∈ line[ℝ, B, C] := by
    set m₂ := q * (-sideA T ^ 2) + q₂
    set m₃ := r * (-sideA T ^ 2) + q₃
    have hmsum : (0 : ℝ) + m₂ + m₃ = -2 * sideA T ^ 2 * (p + q + r) := by
      dsimp [m₂, m₃, q₂, q₃]; ring
    have hmsum_ne : (0 : ℝ) + m₂ + m₃ ≠ 0 := by
      rw [hmsum]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hpqr
    have hmeq : midpoint ℝ P₀ Q₀ = baryPoint A B C 0 m₂ m₃ := by
      have hm : midpoint ℝ P₀ Q₀ -ᵥ P₀ = (1 / 2 : ℝ) • (Q₀ -ᵥ P₀) := by
        rw [midpoint_vsub_left]; norm_num
      rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right (midpoint ℝ P₀ Q₀) _ P₀, hm,
        baryPoint_vsub_baryPoint A B C hqsum_ne hpqr,
        baryPoint_vsub_baryPoint A B C hmsum_ne hpqr, hqsum, hmsum]
      have hcA :
          (1 / 2 : ℝ) * ((-sideA T ^ 2 * (p + q + r))⁻¹ * q₁ - (p + q + r)⁻¹ * p) =
            (-2 * sideA T ^ 2 * (p + q + r))⁻¹ * 0 - (p + q + r)⁻¹ * p := by
        dsimp [q₁]; field_simp [ha, hpqr]; ring
      have hcB :
          (1 / 2 : ℝ) * ((-sideA T ^ 2 * (p + q + r))⁻¹ * q₂ - (p + q + r)⁻¹ * q) =
            (-2 * sideA T ^ 2 * (p + q + r))⁻¹ * m₂ - (p + q + r)⁻¹ * q := by
        dsimp [m₂]; field_simp [ha, hpqr]; ring
      rw [smul_add, smul_smul, smul_smul, hcA, hcB]
      module
    have hB0 : B = baryPoint A B C 0 1 0 := (baryPoint_zero_one_zero A B C).symm
    have hmB : baryPoint A B C 0 m₂ m₃ = ((m₂ + m₃)⁻¹ * m₃) • (C -ᵥ B) +ᵥ B := by
      rw [← vsub_eq_zero_iff_eq, vsub_vadd_eq_vsub_sub]
      conv_lhs =>
        arg 1
        arg 2
        rw [hB0]
      rw [baryPoint_vsub_baryPoint A B C hmsum_ne (by norm_num : (0 : ℝ) + 1 + 0 ≠ 0)]
      have hms0 : (0 : ℝ) + m₂ + m₃ = m₂ + m₃ := by ring
      rw [hms0]
      have hcA' : (m₂ + m₃)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0 = 0 := by ring
      have hcB' : (m₂ + m₃)⁻¹ * m₂ - (0 + 1 + 0)⁻¹ * 1 = -((m₂ + m₃)⁻¹ * m₃) := by
        have hm23 : m₂ + m₃ ≠ 0 := by rwa [hms0] at hmsum_ne
        field_simp [hm23]; ring
      rw [hcA', hcB', zero_smul, zero_add, neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev, sub_self]
    rw [hmeq, hmB]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)))
      (left_mem_affineSpan_pair ℝ B C)
  have horth : Q₀ -ᵥ P₀ ∈ (line[ℝ, B, C].direction)ᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hBC : B -ᵥ C = baryPoint A B C 0 1 0 -ᵥ baryPoint A B C 0 0 1 := by
      simp [A, B, C]
    rw [hBC, inner_baryPoint_vsub_baryPoint T hqsum_ne hpqr
      (by norm_num : (0 : ℝ) + 1 + 0 ≠ 0) (by norm_num : (0 : ℝ) + 0 + 1 ≠ 0), hqsum]
    dsimp [q₁, q₂, q₃]
    have hclear :
        ((-sideA T ^ 2 * (p + q + r))⁻¹ * (sideA T ^ 2 * p) - (p + q + r)⁻¹ * p) *
            ((0 + 1 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) * sideB T ^ 2 +
          ((-sideA T ^ 2 * (p + q + r))⁻¹ *
                ((sideC T ^ 2 - sideB T ^ 2) * p - sideA T ^ 2 * (p + q)) -
              (p + q + r)⁻¹ * q) *
            ((0 + 1 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) * sideA T ^ 2 +
          (((-sideA T ^ 2 * (p + q + r))⁻¹ * (sideA T ^ 2 * p) - (p + q + r)⁻¹ * p) *
              ((0 + 1 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) +
            ((-sideA T ^ 2 * (p + q + r))⁻¹ *
                  ((sideC T ^ 2 - sideB T ^ 2) * p - sideA T ^ 2 * (p + q)) -
                (p + q + r)⁻¹ * q) *
              ((0 + 1 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0)) *
            innerFactorC A B C =
        -(p / (p + q + r)) *
          (2 * innerFactorC A B C - (sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2)) := by
      field_simp [ha, hpqr]; ring
    rw [hclear, h2SC, sub_self, mul_zero]
  have hv : P₀ -ᵥ midpoint ℝ P₀ Q₀ = (-1 / 2 : ℝ) • (Q₀ -ᵥ P₀) := by
    rw [vsub_midpoint, vsub_self, ← neg_vsub_eq_vsub_rev Q₀ P₀, smul_zero, zero_add,
      smul_neg, ← neg_smul]
    congr 1; norm_num
  have hv_orth : P₀ -ᵥ midpoint ℝ P₀ Q₀ ∈ (line[ℝ, B, C].direction)ᗮ := by
    rw [hv]
    exact Submodule.smul_mem _ _ horth
  rw [reflectAcrossBC_def]
  change EuclideanGeometry.reflection line[ℝ, B, C] P₀ = Q₀
  calc
    EuclideanGeometry.reflection line[ℝ, B, C] P₀
      = EuclideanGeometry.reflection line[ℝ, B, C]
          ((P₀ -ᵥ midpoint ℝ P₀ Q₀) +ᵥ midpoint ℝ P₀ Q₀) := by
        rw [vsub_vadd]
    _ = -(P₀ -ᵥ midpoint ℝ P₀ Q₀) +ᵥ midpoint ℝ P₀ Q₀ :=
        EuclideanGeometry.reflection_orthogonal_vadd hmid hv_orth
    _ = Q₀ := by
        rw [neg_vsub_eq_vsub_rev, ← vsub_eq_zero_iff_eq, vadd_vsub_assoc,
          midpoint_vsub_left, midpoint_vsub_right, ← neg_vsub_eq_vsub_rev Q₀ P₀]
        module

end BarycentricInnerAndReflection

end Papers.arxiv_2601_17881
