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

public import Papers.arxiv_2601_17881.CevianTriangles
public import Papers.arxiv_2601_17881.HarmonicTriangles
public import Papers.arxiv_2601_17881.HeptagonalTheorems
public import Papers.arxiv_2601_17881.IsoscelesRight
public import Papers.arxiv_2601_17881.RightAndSixty
public import Papers.arxiv_2601_17881.SpecialPoints
public import Papers.arxiv_2601_17881.SpecialTriangles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses, Case-1 Erratum Counterexample, and Numerical Coordinates

Concrete non-degenerate triangle realizations in `EuclideanSpace ℝ (Fin 2)` witnessing that all
major theorem hypotheses across Sections 1–12 are jointly satisfiable on genuine Euclidean
triangles, together with the Case-1 counterexample for the literal printed typo in Theorem 11.2
and rigorous rational interval verifications for the Section 12 numerical
coordinates of $Y_m$ and $Y_c$ in a 6--9--13 triangle.

## Main declarations
* `Papers.arxiv_2601_17881.mkPlanarTriangle`,
  `Papers.arxiv_2601_17881.exists_triangle_of_sides`: general planar triangle realization from
  positive side lengths satisfying the strict triangle inequalities.
* Concrete witnesses `rightTriangle345`, `rightAtBTriangle345`, `equilateralTriangleUnit`,
  `triangle306090`, `triangle60C`, `isoscelesRightTriangle`, `harmonicTriangle346`,
  `scaleneTriangle6913`.
* Joint non-vacuity theorems `exists_heptagonalOrdered_witness`, `exists_apTriangle_witness`,
  `exists_doubleAngle_witness`, `exists_nagelGergonne_witness`, `exists_commonAngle_witness`,
  `exists_cevianTriangle_witness`, `exists_yffCevianTriangles_witness`,
  `exists_yffConic_and_center_witness`.
* Case-1 erratum counterexample `cevianTriangle_literal_erratum_counterexample`.
* Section 12 numerical verifications `scaleneTriangle6913_yffParam_bounds`,
  `scaleneTriangle6913_yffMidpoint_firstSumNormTrilinear`,
  `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear`,
  `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear_paper`.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 11, Theorem 11.2 (`\label{thm:area}`, lines 1119, 1136):
    `cevianTriangle_literal_erratum_counterexample` (literal printed `ac` denominator vs. sharp
    `ab` in `CevianTriangles.lean`).
  - Section 12 (*Special Points*, lines 1184, 1188):
    `scaleneTriangle6913_yffMidpoint_firstSumNormTrilinear`,
    `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear`,
    `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear_paper`.

## Formalization Notes
* Theorem 11.2 (`\label{thm:area}`, `GeometricYff.tex:1119,1136`) prints `b₁ a₂ / (a c)` in place
  of `b₁ a₂ / (a b)`. `cevianTriangle_literal_erratum_counterexample` exhibits a concrete
  witness refuting the literal printed `a c` formula, while `cevianTriangle_area` proves the sharp
  `a * b` identity. See `README.md#formalization-notes`.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section PlanarTriangleRealization

/-- Three points $A, B, C \in \mathbb{R}^2$ with nonvanishing $2 \times 2$ orientation determinant
are affinely independent. -/
theorem affineIndependent_planar_of_det_ne_zero
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hdet : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_fin_three_iff_linearIndependent_vsub, linearIndependent_fin2]
  refine ⟨fun h ↦ hdet ?_, fun a h ↦ hdet ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change C 0 - A 0 = 0 at h0
    change C 1 - A 1 = 0 at h1
    rw [h0, h1]; ring
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change a * (C 0 - A 0) = B 0 - A 0 at h0
    change a * (C 1 - A 1) = B 1 - A 1 at h1
    linear_combination -(C 1 - A 1) * h0 + (C 0 - A 0) * h1

/-- Non-degenerate planar triangle constructor from three points in `EuclideanSpace ℝ (Fin 2)`
with nonvanishing $2 \times 2$ orientation determinant. -/
noncomputable def mkPlanarTriangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (hdet : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![A, B, C], affineIndependent_planar_of_det_ne_zero hdet⟩

private theorem dist_planar_eq {P Q : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hsq : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = d ^ 2) :
    dist P Q = d := by
  have hnorm : dist P Q ^ 2 = d ^ 2 := by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  nlinarith [dist_nonneg (x := P) (y := Q)]

/-- Nonvanishing orientation determinant for a planar triangle with base on the $x$-axis. -/
theorem planar_det_of_base {x₁ x₂ y₂ : ℝ} (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    ((!₂[x₁, 0] : EuclideanSpace ℝ (Fin 2)) 0 -
        (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0) *
      ((!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) 1 -
        (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 1) -
    ((!₂[x₁, 0] : EuclideanSpace ℝ (Fin 2)) 1 -
        (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 1) *
      ((!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) 0 -
        (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0) ≠ 0 := by
  change (x₁ - 0) * (y₂ - 0) - (0 - 0) * (x₂ - 0) ≠ 0
  have h : (x₁ - 0) * (y₂ - 0) - (0 - 0) * (x₂ - 0) = x₁ * y₂ := by ring
  rw [h]
  exact mul_ne_zero hx₁ hy₂

private theorem planar_sides_of_base {x₁ x₂ y₂ a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdet :
      ((!₂[x₁, 0] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0) *
        ((!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 1) -
      ((!₂[x₁, 0] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 1) *
        ((!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0) ≠ 0)
    (hsqA : (x₁ - x₂) ^ 2 + (0 - y₂) ^ 2 = a ^ 2)
    (hsqB : (x₂ - 0) ^ 2 + (y₂ - 0) ^ 2 = b ^ 2)
    (hsqC : (0 - x₁) ^ 2 + (0 - 0) ^ 2 = c ^ 2) :
    let T := mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[x₁, 0]) (C := !₂[x₂, y₂]) hdet
    sideA T = a ∧ sideB T = b ∧ sideC T = c := by
  intro T
  refine ⟨?_, ?_, ?_⟩
  · rw [sideA_def]
    refine dist_planar_eq ha ?_
    change (x₁ - x₂) ^ 2 + (0 - y₂) ^ 2 = a ^ 2
    exact hsqA
  · rw [sideB_def]
    refine dist_planar_eq hb ?_
    change (x₂ - 0) ^ 2 + (y₂ - 0) ^ 2 = b ^ 2
    exact hsqB
  · rw [sideC_def]
    refine dist_planar_eq hc ?_
    change (0 - x₁) ^ 2 + (0 - 0) ^ 2 = c ^ 2
    exact hsqC

/-- Every triple of positive reals $(a, b, c)$ satisfying the strict triangle inequalities is
realized as the exact side lengths of a planar triangle `T : Affine.Triangle ℝ (ℝ²)`. -/
theorem exists_triangle_of_sides {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      sideA T = a ∧ sideB T = b ∧ sideC T = c := by
  have hH_pos : 0 < heronPoly16 a b c := by
    rw [heronPoly16_eq_factored]
    have h1 : 0 < a + b + c := by linarith
    have h2 : 0 < -a + b + c := by linarith
    have h3 : 0 < a - b + c := by linarith
    have h4 : 0 < a + b - c := by linarith
    positivity
  set H := heronPoly16 a b c
  set x₂ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
  set y₂ := Real.sqrt H / (2 * c)
  have hy₂ : y₂ ≠ 0 := (div_pos (Real.sqrt_pos.mpr hH_pos) (by positivity)).ne'
  have hH_conway : H = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    dsimp [H]
    rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply]
  have hsqH : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH_pos.le
  refine ⟨mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[c, 0]) (C := !₂[x₂, y₂])
      (planar_det_of_base hc.ne' hy₂), ?_⟩
  refine planar_sides_of_base ha.le hb.le hc.le _ ?_ ?_ (by ring)
  · dsimp only [x₂, y₂]
    field_simp [hc.ne']
    linear_combination hsqH + hH_conway
  · dsimp only [x₂, y₂]
    field_simp [hc.ne']
    linear_combination hsqH + hH_conway

end PlanarTriangleRealization

section ConcreteTrianglesAndNonVacuity

private theorem angleC_eq_of_cos {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hcos : sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 =
      2 * sideA T * sideB T * Real.cos θ) :
    ∠ (T.points 0) (T.points 2) (T.points 1) = θ := by
  have ha := (sideA_pos T).ne'
  have hb := (sideB_pos T).ne'
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 0) (T.points 2) (T.points 1)
  rw [dist_comm (T.points 0) (T.points 2)] at hlaw
  rw [sideA_def, sideB_def, sideC_def] at hcos
  simp only [sq] at hlaw hcos
  have hprod : 2 * dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      (Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) - Real.cos θ) = 0 := by
    linarith
  have hce : Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) = Real.cos θ :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb))
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨h0, hpi⟩ hce

private theorem angleA_eq_of_cos {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hcos : sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 =
      2 * sideB T * sideC T * Real.cos θ) :
    ∠ (T.points 1) (T.points 0) (T.points 2) = θ := by
  have hb := (sideB_pos T).ne'
  have hc := (sideC_pos T).ne'
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 1) (T.points 0) (T.points 2)
  rw [dist_comm (T.points 1) (T.points 0)] at hlaw
  rw [sideA_def, sideB_def, sideC_def] at hcos
  simp only [sq] at hlaw hcos
  have hprod : 2 * dist (T.points 0) (T.points 1) * dist (T.points 2) (T.points 0) *
      (Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) - Real.cos θ) = 0 := by
    linarith
  have hce : Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) = Real.cos θ :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hc) hb))
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨h0, hpi⟩ hce

private theorem angleB_eq_of_cos {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hcos : sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2 =
      2 * sideC T * sideA T * Real.cos θ) :
    ∠ (T.points 0) (T.points 1) (T.points 2) = θ := by
  have ha := (sideA_pos T).ne'
  have hc := (sideC_pos T).ne'
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 0) (T.points 1) (T.points 2)
  rw [dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)] at hlaw
  rw [sideA_def, sideB_def, sideC_def] at hcos
  simp only [sq] at hlaw hcos
  have hprod : 2 * dist (T.points 0) (T.points 1) * dist (T.points 1) (T.points 2) *
      (Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) - Real.cos θ) = 0 := by
    linarith
  have hce : Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) = Real.cos θ :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hc) ha))
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨h0, hpi⟩ hce

/-- Concrete 3--4--5 triangle $((0, 0), (3, 0), (0, 4))$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rightTriangle345 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[3, 0]) (C := !₂[0, 4])
    (planar_det_of_base (by norm_num) (by norm_num))

/-- Side lengths $(a, b, c) = (5, 4, 3)$ of `rightTriangle345`. -/
theorem rightTriangle345_sides :
    sideA rightTriangle345 = 5 ∧ sideB rightTriangle345 = 4 ∧ sideC rightTriangle345 = 3 :=
  planar_sides_of_base (by norm_num) (by norm_num) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete right-at-$B$ 3--4--5 triangle $((0, 0), (3, 0), (3, 4))$ on `ℝ²`. -/
noncomputable def rightAtBTriangle345 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[3, 0]) (C := !₂[3, 4])
    (planar_det_of_base (by norm_num) (by norm_num))

/-- Side lengths $(a, b, c) = (4, 5, 3)$ and right angle at $B$ for `rightAtBTriangle345`,
witnessing Theorems 2.1 and 2.4 (`BX8`). -/
theorem rightAtBTriangle345_spec :
    sideA rightAtBTriangle345 = 4 ∧ sideB rightAtBTriangle345 = 5 ∧
      sideC rightAtBTriangle345 = 3 ∧
      ∠ (rightAtBTriangle345.points 0) (rightAtBTriangle345.points 1)
        (rightAtBTriangle345.points 2) = Real.pi / 2 ∧
      (∃ P₀, P₀ ∈ line[ℝ, rightAtBTriangle345.points 0, secondYffPoint rightAtBTriangle345] ∧
        P₀ ∈ line[ℝ, rightAtBTriangle345.points 2, firstYffPoint rightAtBTriangle345] ∧
        P₀ ∈ line[ℝ, nagelCenter rightAtBTriangle345, deLongchampsCenter rightAtBTriangle345]) ∧
      (affineSpan ℝ ({rightAtBTriangle345.points 1, nagelCenter rightAtBTriangle345} :
        Set (EuclideanSpace ℝ (Fin 2)))).direction ⟂
        (affineSpan ℝ ({firstYffPoint rightAtBTriangle345, secondYffPoint rightAtBTriangle345} :
          Set (EuclideanSpace ℝ (Fin 2)))).direction := by
  have hs : sideA rightAtBTriangle345 = 4 ∧ sideB rightAtBTriangle345 = 5 ∧
      sideC rightAtBTriangle345 = 3 :=
    planar_sides_of_base (by norm_num) (by norm_num) (by norm_num) _
      (by norm_num) (by norm_num) (by norm_num)
  have hB : ∠ (rightAtBTriangle345.points 0) (rightAtBTriangle345.points 1)
      (rightAtBTriangle345.points 2) = Real.pi / 2 := by
    rw [rightAngleB_iff_sq_add_sq_eq_sq, hs.1, hs.2.1, hs.2.2]
    norm_num
  exact ⟨hs.1, hs.2.1, hs.2.2, hB,
    rightTriangle_AY2_CY1_X8X20_concurrent rightAtBTriangle345 hB,
    rightTriangle_BX8_perp_yffLine rightAtBTriangle345 hB⟩

/-- Concrete unit equilateral triangle $((0, 0), (1, 0), (1/2, \sqrt{3}/2))$ on `ℝ²`. -/
noncomputable def equilateralTriangleUnit : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[1, 0]) (C := !₂[1 / 2, Real.sqrt 3 / 2])
    (planar_det_of_base (by norm_num) (by positivity))

/-- Side lengths $(a, b, c) = (1, 1, 1)$ of `equilateralTriangleUnit`. -/
theorem equilateralTriangleUnit_sides :
    sideA equilateralTriangleUnit = 1 ∧
      sideB equilateralTriangleUnit = 1 ∧
      sideC equilateralTriangleUnit = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact planar_sides_of_base zero_le_one zero_le_one zero_le_one _
    (by linear_combination (1 / 4 : ℝ) * hsq3)
    (by linear_combination (1 / 4 : ℝ) * hsq3)
    (by norm_num)

/-- For `equilateralTriangleUnit`, $Y_1 = Y_2$, $u = 1/2$, the triangle area is $\sqrt{3}/4$,
and the first Yff cevian triangle area is $\sqrt{3}/16$. -/
theorem equilateralTriangleUnit_yff_values :
    equilateralTriangleUnit.Equilateral ∧
      firstYffPoint equilateralTriangleUnit = secondYffPoint equilateralTriangleUnit ∧
      yffParam equilateralTriangleUnit = 1 / 2 ∧
      triangleArea equilateralTriangleUnit = Real.sqrt 3 / 4 ∧
      triangleArea (yffCevianTriangle1 equilateralTriangleUnit) = Real.sqrt 3 / 16 := by
  obtain ⟨ha, hb, hc⟩ := equilateralTriangleUnit_sides
  have heq : equilateralTriangleUnit.Equilateral :=
    (equilateral_iff_sides_eq equilateralTriangleUnit).mpr ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  have hu : yffParam equilateralTriangleUnit = 1 / 2 :=
    (yffParam_eq_of_cubed_eq equilateralTriangleUnit (x := 1 / 2)
      (by rw [ha, hb, hc]; norm_num)).symm
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hK : triangleArea equilateralTriangleUnit = Real.sqrt 3 / 4 := by
    have hK_pos : 0 < triangleArea equilateralTriangleUnit := triangleArea_pos _
    have h16 := sixteen_mul_triangleArea_sq equilateralTriangleUnit
    rw [ha, hb, hc, heronPoly16_apply] at h16
    have hsq : triangleArea equilateralTriangleUnit ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by
      linear_combination (1 / 16 : ℝ) * h16 - (1 / 16 : ℝ) * hsq3
    nlinarith
  have hR : equilateralTriangleUnit.circumradius = 1 / Real.sqrt 3 := by
    rw [circumradius_eq_prod_sides_div_four_area, ha, hb, hc, hK]
    field_simp [h3.ne']
  refine ⟨heq, (firstYffPoint_eq_secondYffPoint_iff_equilateral _).mpr heq, hu, hK, ?_⟩
  rw [yffCevianTriangle1_area, hu, hR]
  field_simp [h3.ne']
  norm_num

/-- Concrete 30--60--90 right triangle $((0, 0), (1, 0), (1, \sqrt{3}))$ on `ℝ²` with right
angle at $B$ and $\angle ACB = 30^\circ$. -/
noncomputable def triangle306090 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[1, 0]) (C := !₂[1, Real.sqrt 3])
    (planar_det_of_base (by norm_num) (by positivity))

/-- Side lengths $(a, b, c) = (\sqrt{3}, 2, 1)$, right angle at $B$, and $\angle ACB = \pi/6$ for
`triangle306090`, witnessing Theorem 2.2 (`30-60-90-X8X21`). -/
theorem triangle306090_spec :
    sideA triangle306090 = Real.sqrt 3 ∧ sideB triangle306090 = 2 ∧ sideC triangle306090 = 1 ∧
      ∠ (triangle306090.points 0) (triangle306090.points 1) (triangle306090.points 2) =
        Real.pi / 2 ∧
      ∠ (triangle306090.points 0) (triangle306090.points 2) (triangle306090.points 1) =
        Real.pi / 6 ∧
      ∃ P₀, P₀ ∈ line[ℝ, triangle306090.points 0, firstYffPoint triangle306090] ∧
        P₀ ∈ line[ℝ, triangle306090.points 1, secondYffPoint triangle306090] ∧
        P₀ ∈ line[ℝ, nagelCenter triangle306090, schifflerCenter triangle306090] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : sideA triangle306090 = Real.sqrt 3 ∧ sideB triangle306090 = 2 ∧
      sideC triangle306090 = 1 :=
    planar_sides_of_base (by positivity) (by norm_num) zero_le_one _
      (by norm_num) (by linarith) (by norm_num)
  have hB : ∠ (triangle306090.points 0) (triangle306090.points 1) (triangle306090.points 2) =
      Real.pi / 2 := by
    rw [rightAngleB_iff_sq_add_sq_eq_sq, hs.1, hs.2.1, hs.2.2, hsq3]; norm_num
  have hC : ∠ (triangle306090.points 0) (triangle306090.points 2) (triangle306090.points 1) =
      Real.pi / 6 := by
    refine angleC_eq_of_cos triangle306090 (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [hs.1, hs.2.1, hs.2.2, Real.cos_pi_div_six]; linear_combination -hsq3
  exact ⟨hs.1, hs.2.1, hs.2.2, hB, hC,
    thirtySixtyNinety_AY1_BY2_X8X21_concurrent triangle306090 hB hC⟩

/-- Concrete non-equilateral $60^\circ$ triangle $((0, 0), (7, 0), (44/7, 20\sqrt{3}/7))$ on `ℝ²`
with side lengths $(5, 8, 7)$ and $\angle ACB = 60^\circ$. -/
noncomputable def triangle60C : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[7, 0]) (C := !₂[44 / 7, 20 * Real.sqrt 3 / 7])
    (planar_det_of_base (by norm_num) (by positivity))

/-- Side lengths $(a, b, c) = (5, 8, 7)$ and $\angle ACB = \pi/3$ for `triangle60C`, witnessing
Theorem 3.1 (`60X8`). -/
theorem triangle60C_spec :
    sideA triangle60C = 5 ∧ sideB triangle60C = 8 ∧ sideC triangle60C = 7 ∧
      ∠ (triangle60C.points 0) (triangle60C.points 2) (triangle60C.points 1) = Real.pi / 3 ∧
      ∃ P₀, P₀ ∈ line[ℝ, triangle60C.points 0, firstYffPoint triangle60C] ∧
        P₀ ∈ line[ℝ, triangle60C.points 1, secondYffPoint triangle60C] ∧
        P₀ ∈ line[ℝ, circumcenterCenter triangle60C, nagelCenter triangle60C] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : sideA triangle60C = 5 ∧ sideB triangle60C = 8 ∧ sideC triangle60C = 7 :=
    planar_sides_of_base (by norm_num) (by norm_num) (by norm_num) _
      (by linear_combination (400 / 49 : ℝ) * hsq3)
      (by linear_combination (400 / 49 : ℝ) * hsq3)
      (by norm_num)
  have hC : ∠ (triangle60C.points 0) (triangle60C.points 2) (triangle60C.points 1) =
      Real.pi / 3 := by
    refine angleC_eq_of_cos triangle60C (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [hs.1, hs.2.1, hs.2.2, Real.cos_pi_div_three]; norm_num
  exact ⟨hs.1, hs.2.1, hs.2.2, hC, sixtyDegreeC_AY1_BY2_X3X8_concurrent triangle60C hC⟩

/-- Concrete isosceles right triangle $((0, 0), (1, 0), (0, 1))$ on `ℝ²` with right angle at $A$
and $AB = AC = 1$. -/
noncomputable def isoscelesRightTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[1, 0]) (C := !₂[0, 1])
    (planar_det_of_base (by norm_num) (by norm_num))

/-- Side lengths $(a, b, c) = (\sqrt{2}, 1, 1)$, $b = c$, and right angle at $A$ for
`isoscelesRightTriangle`, witnessing Section 9 Theorems 9.1 and 9.2. -/
theorem isoscelesRightTriangle_spec :
    sideA isoscelesRightTriangle = Real.sqrt 2 ∧
      sideB isoscelesRightTriangle = 1 ∧
      sideC isoscelesRightTriangle = 1 ∧
      sideB isoscelesRightTriangle = sideC isoscelesRightTriangle ∧
      ∠ (isoscelesRightTriangle.points 1) (isoscelesRightTriangle.points 0)
        (isoscelesRightTriangle.points 2) = Real.pi / 2 ∧
      ∠ (secondYffPoint isoscelesRightTriangle) (incenterCenter isoscelesRightTriangle)
        (isoscelesRightTriangle.points 2) =
      ∠ (secondYffPoint isoscelesRightTriangle) (isoscelesRightTriangle.points 2)
        (mittenpunktCenter isoscelesRightTriangle) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : sideA isoscelesRightTriangle = Real.sqrt 2 ∧
      sideB isoscelesRightTriangle = 1 ∧ sideC isoscelesRightTriangle = 1 :=
    planar_sides_of_base (by positivity) zero_le_one zero_le_one _
      (by linarith) (by norm_num) (by norm_num)
  have hbc : sideB isoscelesRightTriangle = sideC isoscelesRightTriangle := hs.2.1.trans hs.2.2.symm
  have hA : ∠ (isoscelesRightTriangle.points 1) (isoscelesRightTriangle.points 0)
      (isoscelesRightTriangle.points 2) = Real.pi / 2 := by
    refine angleA_eq_of_cos isoscelesRightTriangle (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [hs.1, hs.2.1, hs.2.2, Real.cos_pi_div_two, hsq2]; norm_num
  exact ⟨hs.1, hs.2.1, hs.2.2, hbc, hA,
    isoscelesRight_angle_mittenpunkt isoscelesRightTriangle hbc hA⟩

/-- Concrete 3--4--6 harmonic triangle $((0, 0), (6, 0), (43/12, \sqrt{455}/12))$ on `ℝ²`. -/
noncomputable def harmonicTriangle346 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[6, 0]) (C := !₂[43 / 12, Real.sqrt 455 / 12])
    (planar_det_of_base (by norm_num) (by positivity))

/-- Side lengths $(a, b, c) = (3, 4, 6)$ of `harmonicTriangle346`, witnessing Section 5
(`IsHarmonicTriangle` with $Y_1 \ne Y_2$ and $Y_1 Y_2$ passing through $B$, $X_2$, and $M_B$). -/
theorem harmonicTriangle346_spec :
    sideA harmonicTriangle346 = 3 ∧ sideB harmonicTriangle346 = 4 ∧
      sideC harmonicTriangle346 = 6 ∧
      IsHarmonicTriangle harmonicTriangle346 ∧
      firstYffPoint harmonicTriangle346 ≠ secondYffPoint harmonicTriangle346 ∧
      centroidCenter harmonicTriangle346 ∈
        line[ℝ, firstYffPoint harmonicTriangle346, secondYffPoint harmonicTriangle346] := by
  have hsq455 : Real.sqrt 455 ^ 2 = 455 := Real.sq_sqrt (by norm_num)
  have hs : sideA harmonicTriangle346 = 3 ∧ sideB harmonicTriangle346 = 4 ∧
      sideC harmonicTriangle346 = 6 :=
    planar_sides_of_base (by norm_num) (by norm_num) (by norm_num) _
      (by linear_combination (1 / 144 : ℝ) * hsq455)
      (by linear_combination (1 / 144 : ℝ) * hsq455)
      (by norm_num)
  have hharm : IsHarmonicTriangle harmonicTriangle346 := by
    rw [isHarmonicTriangle_iff, hs.1, hs.2.1, hs.2.2]
    right; left; norm_num
  have hne : firstYffPoint harmonicTriangle346 ≠ secondYffPoint harmonicTriangle346 := by
    rw [ne_eq, firstYffPoint_eq_secondYffPoint_iff_equilateral, equilateral_iff_sides_eq,
      hs.1, hs.2.1]
    norm_num
  exact ⟨hs.1, hs.2.1, hs.2.2, hharm, hne,
    (harmonic_iff_centroidCenter_mem_yffLine harmonicTriangle346).mp hharm⟩

private theorem sin_sq_add_sin_sq_sub_sin_sq_of_sum_eq_pi {α β γ : ℝ} (hsum : α + β + γ = Real.pi) :
    Real.sin α ^ 2 + Real.sin β ^ 2 - Real.sin γ ^ 2 =
      2 * Real.sin α * Real.sin β * Real.cos γ := by
  have hg : γ = Real.pi - (α + β) := by linarith
  rw [hg, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  have hca := Real.cos_sq_add_sin_sq α
  have hcb := Real.cos_sq_add_sin_sq β
  linear_combination
    -Real.sin β ^ 2 * hca - Real.sin α ^ 2 * hcb +
      Real.sin α ^ 2 * Real.sin β ^ 2 * (by norm_num : (0 : ℝ) = 0)

/-- Joint non-vacuity witness for Section 4 (`IsHeptagonalOrdered`) in `ℝ²`, instantiating
Theorems 4.4 and 4.5 on a concrete planar heptagonal triangle. -/
theorem exists_heptagonalOrdered_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsHeptagonalOrdered T ∧
      ∠ (T.points 2) (incenterCenter T) (secondYffPoint T) +
        ∠ (incenterCenter T) (T.points 2) (firstYffPoint T) = Real.pi / 7 := by
  set θ := Real.pi / 7
  have hθ : 0 < θ := by positivity
  have hpi : Real.pi = 7 * θ := by dsimp [θ]; ring
  have hsin1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsin2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin4 : 0 < Real.sin (4 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt12 : Real.sin θ < Real.sin (2 * θ) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hlt24 : Real.sin (2 * θ) < Real.sin (4 * θ) := by
    rw [show (4 * θ : ℝ) = Real.pi - 3 * θ by dsimp [θ]; ring, Real.sin_pi_sub]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos1_lt : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hθ.le, by linarith⟩ hθ
  have hcos2_lt : Real.cos (2 * θ) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have habc_ineq : Real.sin (4 * θ) < Real.sin (2 * θ) + Real.sin θ := by
    rw [show (4 * θ : ℝ) = Real.pi - 3 * θ by dsimp [θ]; ring, Real.sin_pi_sub,
      show (3 * θ : ℝ) = 2 * θ + θ by ring, Real.sin_add]
    nlinarith [mul_pos (sub_pos.mpr hcos1_lt) hsin2, mul_pos (sub_pos.mpr hcos2_lt) hsin1]
  obtain ⟨T, haT, hbT, hcT⟩ := exists_triangle_of_sides hsin4 hsin2 hsin1
    (by linarith) habc_ineq (by linarith)
  have hA : ∠ (T.points 1) (T.points 0) (T.points 2) = 4 * Real.pi / 7 := by
    refine angleA_eq_of_cos T (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [haT, hbT, hcT, show (4 * Real.pi / 7 : ℝ) = 4 * θ by dsimp [θ]; ring]
    exact sin_sq_add_sin_sq_sub_sin_sq_of_sum_eq_pi (by dsimp [θ]; ring)
  have hB : ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * Real.pi / 7 := by
    refine angleB_eq_of_cos T (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [haT, hbT, hcT, show (2 * Real.pi / 7 : ℝ) = 2 * θ by dsimp [θ]; ring]
    exact sin_sq_add_sin_sq_sub_sin_sq_of_sum_eq_pi (by dsimp [θ]; ring)
  have hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 7 := by
    refine angleC_eq_of_cos T (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [haT, hbT, hcT, show (Real.pi / 7 : ℝ) = θ by rfl]
    exact sin_sq_add_sin_sq_sub_sin_sq_of_sum_eq_pi (by dsimp [θ]; ring)
  have hord : IsHeptagonalOrdered T := ⟨hA, hB, hC⟩
  exact ⟨T, hord, hord.angle_C_incenter_secondYff_add_angle_incenter_C_firstYff⟩

/-- Joint non-vacuity witness for Section 6: non-equilateral AP triangle with
$2a = b + c$ in `ℝ²` satisfying $A X_1 \parallel Y_1 Y_2$. -/
theorem exists_apTriangle_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      2 * sideA T = sideB T + sideC T ∧
        firstYffPoint T ≠ secondYffPoint T ∧
        (affineSpan ℝ ({T.points 0, incenterCenter T} : Set (EuclideanSpace ℝ (Fin 2)))).direction =
          (affineSpan ℝ ({firstYffPoint T, secondYffPoint T} :
            Set (EuclideanSpace ℝ (Fin 2)))).direction := by
  obtain ⟨T, ha, hb, hc⟩ := exists_triangle_of_sides (a := 5) (b := 4) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hap : 2 * sideA T = sideB T + sideC T := by rw [ha, hb, hc]; norm_num
  have hne : firstYffPoint T ≠ secondYffPoint T := by
    rw [ne_eq, firstYffPoint_eq_secondYffPoint_iff_equilateral, equilateral_iff_sides_eq, ha, hb]
    norm_num
  exact ⟨T, hap, hne, apTriangle_incenterLine_parallel_yffLine T hne hap⟩

/-- Joint non-vacuity witness for Section 7 (`\label{lemma:doubleAngle}` and
`\label{thm:doubleAngle}`): double-angle triangle with sides $(6, 4, 5)$, $\angle A = 2\angle B$,
and concurrent lines $B Y_2$, $C X_2$, $A Y_2'$. -/
theorem exists_doubleAngle_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ∠ (T.points 1) (T.points 0) (T.points 2) =
        2 * ∠ (T.points 0) (T.points 1) (T.points 2) ∧
      ∃ P₀ : EuclideanSpace ℝ (Fin 2),
        P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 2, centroidCenter T] ∧
        P₀ ∈ line[ℝ, T.points 0, reflectAcrossBC T (secondYffPoint T)] := by
  obtain ⟨T, ha, hb, hc⟩ := exists_triangle_of_sides (a := 6) (b := 4) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set B := ∠ (T.points 0) (T.points 1) (T.points 2)
  have hlawA := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 1) (T.points 0) (T.points 2)
  have hlawB := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 0) (T.points 1) (T.points 2)
  rw [dist_comm (T.points 1) (T.points 0), ← sideA_def, ← sideB_def, ← sideC_def,
    ha, hb, hc] at hlawA
  rw [dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1),
    ← sideA_def, ← sideB_def, ← sideC_def, ha, hb, hc] at hlawB
  have hcosB : Real.cos B = 3 / 4 := by linarith
  have hcosA : Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) = 1 / 8 := by linarith
  have hcos2B : Real.cos (2 * B) = 1 / 8 := by
    rw [Real.cos_two_mul, hcosB]; norm_num
  have hBpos : 0 ≤ B := angle_nonneg _ _ _
  have hBpi2 : B ≤ Real.pi / 2 := by
    by_contra hlt
    push Not at hlt
    have : Real.cos B < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hlt
        (lt_of_le_of_lt (angle_le_pi _ _ _) (by linarith [Real.pi_pos]))
    linarith
  have hAB : ∠ (T.points 1) (T.points 0) (T.points 2) = 2 * B :=
    Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨by linarith, by linarith⟩
      (hcosA.trans hcos2B.symm)
  exact ⟨T, hAB, doubleAngle_cevians_concurrent T hAB⟩

/-- Joint non-vacuity witness for Section 10 (`\label{thm:Nagel}` and `\label{thm:Gergonne}`):
planar triangle with side lengths $(4, 1 + \sqrt{17}, 2)$ satisfying $a^2(a-b-c) = bc(b+c-3a)$,
so $B Y_1$ passes through $X_8$ and $C Y_1$ passes through $X_7$. -/
theorem exists_nagelGergonne_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      nagelCenter T ∈ line[ℝ, T.points 1, firstYffPoint T] ∧
      gergonneCenter T ∈ line[ℝ, T.points 2, firstYffPoint T] := by
  have h17_lo : (4 : ℝ) < Real.sqrt 17 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17]
  have h17_hi : Real.sqrt 17 < 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17]
  obtain ⟨T, ha, hb, hc⟩ := exists_triangle_of_sides
    (a := 4) (b := 1 + Real.sqrt 17) (c := 2)
    (by norm_num) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
  have hcond : sideA T ^ 2 * (sideA T - sideB T - sideC T) =
      sideB T * sideC T * (sideB T + sideC T - 3 * sideA T) := by
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rw [ha, hb, hc]
    linear_combination -2 * hsq
  exact ⟨T, (nagelCenter_mem_line_B_firstYff_iff T).mpr hcond,
    (gergonneCenter_mem_line_C_firstYff_iff T).mpr hcond⟩

end ConcreteTrianglesAndNonVacuity

section Scalene6913AndSection12

/-- Concrete 6--9--13 scalene triangle $((0, 0), (13, 0), (107/13, 8\sqrt{35}/13))$ on
`EuclideanSpace ℝ (Fin 2)` with $(a, b, c) = (6, 9, 13)$ (featured in Section 12 of
`GeometricYff.tex`). -/
noncomputable def scaleneTriangle6913 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkPlanarTriangle (A := !₂[0, 0]) (B := !₂[13, 0]) (C := !₂[107 / 13, 8 * Real.sqrt 35 / 13])
    (planar_det_of_base (by norm_num) (by positivity))

/-- Side lengths $(a, b, c) = (6, 9, 13)$ of `scaleneTriangle6913`. -/
theorem scaleneTriangle6913_sides :
    sideA scaleneTriangle6913 = 6 ∧
      sideB scaleneTriangle6913 = 9 ∧
      sideC scaleneTriangle6913 = 13 := by
  have hsq35 : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
  exact planar_sides_of_base (by norm_num) (by norm_num) (by norm_num) _
    (by linear_combination (64 / 169 : ℝ) * hsq35)
    (by linear_combination (64 / 169 : ℝ) * hsq35)
    (by norm_num)

/-- Joint non-vacuity witness for Lemma 11.1 (The Common Angle Theorem) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_commonAngle_witness :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (a₁ a₂ b₁ b₂ : ℝ),
      ∃ (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
        (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T),
        0 < triangleArea (commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb) ∧
          triangleArea (commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb) < triangleArea T := by
  obtain ⟨haT, hbT, _⟩ := rightTriangle345_sides
  refine ⟨rightTriangle345, 2, 3, 1, 3, by norm_num, by norm_num, by linarith,
    by norm_num, by norm_num, by linarith, triangleArea_pos _, ?_⟩
  have harea := commonAngle_area_C rightTriangle345 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3) (by linarith) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 3) (by linarith)
  dsimp only at harea
  have hK := triangleArea_pos rightTriangle345
  have hd1 : dist (rightTriangle345.points 2)
      (baryPoint (rightTriangle345.points 0) (rightTriangle345.points 1)
        (rightTriangle345.points 2) 1 0 3) = 1 := by
    have hv1 : baryPoint (rightTriangle345.points 0) (rightTriangle345.points 1)
        (rightTriangle345.points 2) 1 0 3 -ᵥ rightTriangle345.points 2 =
        (1 / 4 : ℝ) • (rightTriangle345.points 0 -ᵥ rightTriangle345.points 2) := by
      rw [baryPoint_vsub_right _ _ _ _ (by norm_num), vsub_self,
        show (1 + 0 + 3 : ℝ)⁻¹ = 1 / 4 by norm_num]
      module
    rw [dist_comm, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), hv1, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      dist_comm, ← sideB_def, hbT]
    norm_num
  have hd2 : dist (rightTriangle345.points 2)
      (baryPoint (rightTriangle345.points 0) (rightTriangle345.points 1)
        (rightTriangle345.points 2) 0 3 2) = 3 := by
    have hv2 : baryPoint (rightTriangle345.points 0) (rightTriangle345.points 1)
        (rightTriangle345.points 2) 0 3 2 -ᵥ rightTriangle345.points 2 =
        (3 / 5 : ℝ) • (rightTriangle345.points 1 -ᵥ rightTriangle345.points 2) := by
      rw [baryPoint_vsub_right _ _ _ _ (by norm_num), vsub_self,
        show (0 + 3 + 2 : ℝ)⁻¹ = 1 / 5 by norm_num]
      module
    rw [dist_comm, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), hv2, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      ← sideA_def, haT]
    norm_num
  rw [harea, hd1, hd2, haT, hbT]
  linarith

/-- Joint non-vacuity witness for Theorem 11.2 (`\label{thm:area}`, Area of Cevian Triangle) on
the scalene 6--9--13 triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_cevianTriangle_witness :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (wA wB wC : ℝ)
      (h : 0 < wA ∧ 0 < wB ∧ 0 < wC),
      sideA T ≠ sideB T ∧ sideB T ≠ sideC T ∧ sideC T ≠ sideA T ∧
        0 < triangleArea (cevianTriangle T h.1 h.2.1 h.2.2) ∧
        triangleArea (cevianTriangle T h.1 h.2.1 h.2.2) < triangleArea T := by
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  refine ⟨scaleneTriangle6913, 1, 2, 3, ⟨by norm_num, by norm_num, by norm_num⟩,
    by linarith, by linarith, by linarith, triangleArea_pos _, ?_⟩
  have harea := cevianTriangle_area scaleneTriangle6913
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩ := cevianFoot_lengths scaleneTriangle6913
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
  dsimp only at harea ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have hK := triangleArea_pos scaleneTriangle6913
  rw [harea, ha₁, ha₂, hb₁, hb₂, hc₁, hc₂, ha, hb, hc]
  linarith

/-- Case-1 erratum counterexample (`GeometricYff.tex:1119,1136`): on `scaleneTriangle6913`
with cevian weights $(1, 2, 3)$, the literally printed formula
$(1 - c_1 b_2 / (bc) - a_1 c_2 / (ca) - b_1 a_2 / (ac)) K = \frac{3}{13} K$ strictly differs
from the true cevian triangle area $\frac{1}{5} K$ proved by `cevianTriangle_area`. -/
theorem cevianTriangle_literal_erratum_counterexample :
    let T := scaleneTriangle6913
    let hw1 : (0 : ℝ) < 1 := by norm_num
    let hw2 : (0 : ℝ) < 2 := by norm_num
    let hw3 : (0 : ℝ) < 3 := by norm_num
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 2 3
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 3
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) 1 2 0
    let a₁ := dist (T.points 1) D
    let a₂ := dist D (T.points 2)
    let b₁ := dist (T.points 2) E
    let b₂ := dist E (T.points 0)
    let c₁ := dist (T.points 0) F
    let c₂ := dist F (T.points 1)
    let a := sideA T
    let b := sideB T
    let c := sideC T
    triangleArea (cevianTriangle T hw1 hw2 hw3) ≠
      (1 - c₁ * b₂ / (b * c) - a₁ * c₂ / (c * a) - b₁ * a₂ / (a * c)) * triangleArea T := by
  intro T hw1 hw2 hw3 D E F a₁ a₂ b₁ b₂ c₁ c₂ a b c
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  have harea := cevianTriangle_area scaleneTriangle6913 hw1 hw2 hw3
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩ := cevianFoot_lengths scaleneTriangle6913 hw1 hw2 hw3
  dsimp only at harea ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have hK := (triangleArea_pos scaleneTriangle6913).ne'
  dsimp only [T, D, E, F, a₁, a₂, b₁, b₂, c₁, c₂, a, b, c]
  rw [harea, ha₁, ha₂, hb₁, hb₂, hc₁, hc₂, ha, hb, hc]
  intro heq
  have hmul : ((2 : ℝ) / 65) * triangleArea scaleneTriangle6913 = 0 := by
    linear_combination -heq
  exact (mul_ne_zero (by norm_num) hK) hmul

/-- Joint non-vacuity witness for Theorem 11.3 (Yff Area Formula) on the scalene 6--9--13
triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_yffCevianTriangles_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      sideA T ≠ sideB T ∧ sideB T ≠ sideC T ∧ sideC T ≠ sideA T ∧
        0 < triangleArea (yffCevianTriangle1 T) ∧
        triangleArea (yffCevianTriangle1 T) = triangleArea (yffCevianTriangle2 T) ∧
        triangleArea (yffCevianTriangle1 T) = yffParam T ^ 3 / (2 * T.circumradius) := by
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  exact ⟨scaleneTriangle6913, by linarith, by linarith, by linarith,
    triangleArea_pos _,
    (yffCevianTriangle1_area scaleneTriangle6913).trans
      (yffCevianTriangle2_area scaleneTriangle6913).symm,
    yffCevianTriangle1_area scaleneTriangle6913⟩

/-- Joint non-vacuity witness for Section 12 on `scaleneTriangle6913`: $Y_1 \ne Y_2$,
`yffMidpoint` ($Y_m$) and `yffConicCenter` ($Y_c$) are $S_3$-invariant, `yffCircumconicMatrixAffine`
passes through $A, B, C, Y_1, Y_2$ uniquely up to scaling, and $Y_c$ is the unique point-reflection
center of the circumconic. -/
theorem exists_yffConic_and_center_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      firstYffPoint T ≠ secondYffPoint T ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (T.points 0)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (firstYffPoint T)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (secondYffPoint T)) ∧
      (∀ X, IsOnConic (yffCircumconicMatrixAffine T)
          (affineToProj (Equiv.pointReflection (yffConicCenter T) X)) ↔
        IsOnConic (yffCircumconicMatrixAffine T) (affineToProj X)) := by
  obtain ⟨ha, hb, _⟩ := scaleneTriangle6913_sides
  have hY : firstYffPoint scaleneTriangle6913 ≠ secondYffPoint scaleneTriangle6913 := by
    rw [ne_eq, firstYffPoint_eq_secondYffPoint_iff_equilateral, equilateral_iff_sides_eq, ha, hb]
    norm_num
  have hv := vertices_yff_isOnConic_affine scaleneTriangle6913
  exact ⟨scaleneTriangle6913, hY, hv.1, hv.2.2.2.1, hv.2.2.2.2,
    fun X ↦ yffConicCenter_pointReflection_mem_conic scaleneTriangle6913 hY X⟩

private theorem mul_mem_Icc {x₁ x x₂ y₁ y y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx : x₁ ≤ x ∧ x ≤ x₂) (hy : y₁ ≤ y ∧ y ≤ y₂) :
    x₁ * y₁ ≤ x * y ∧ x * y ≤ x₂ * y₂ :=
  ⟨mul_le_mul hx.1 hy.1 hy₁ (hx₁.trans hx.1),
   mul_le_mul hx.2 hy.2 (hy₁.trans hy.1) ((hx₁.trans hx.1).trans hx.2)⟩

private theorem div_mem_Icc {a₁ a a₂ b₁ b b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a ∧ a ≤ a₂) (hb : b₁ ≤ b ∧ b ≤ b₂) :
    a₁ / b₂ ≤ a / b ∧ a / b ≤ a₂ / b₁ :=
  ⟨div_le_div₀ (ha₁.trans ha.1) ha.1 (hb₁.trans_le hb.1) hb.2,
   div_le_div₀ ((ha₁.trans ha.1).trans ha.2) ha.2 hb₁ hb.1⟩

/-- Tight rational bracket for the Yff parameter $u$ of the 6--9--13 triangle `scaleneTriangle6913`:
$4.2162548581362907 < u < 4.2162548581362908$. -/
theorem scaleneTriangle6913_yffParam_bounds :
    (42162548581362907 : ℝ) / 10 ^ 16 < yffParam scaleneTriangle6913 ∧
      yffParam scaleneTriangle6913 < (42162548581362908 : ℝ) / 10 ^ 16 := by
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  have hmono : StrictMono (yffPoly (sideA scaleneTriangle6913) (sideB scaleneTriangle6913)
      (sideC scaleneTriangle6913)) :=
    yffPoly_strictMono (sideA_pos _) (sideB_pos _) (sideC_pos _)
      (sideC_lt_sideA_add_sideB _) (sideA_lt_sideB_add_sideC _) (sideB_lt_sideC_add_sideA _)
  have hu0 : yffPoly (sideA scaleneTriangle6913) (sideB scaleneTriangle6913)
      (sideC scaleneTriangle6913) (yffParam scaleneTriangle6913) = 0 := by
    rw [yffPoly_def, yffParam_cubed, sub_self]
  have hlo : yffPoly (sideA scaleneTriangle6913) (sideB scaleneTriangle6913)
      (sideC scaleneTriangle6913) ((42162548581362907 : ℝ) / 10 ^ 16) < 0 := by
    rw [yffPoly_def, ha, hb, hc]; norm_num
  have hhi : 0 < yffPoly (sideA scaleneTriangle6913) (sideB scaleneTriangle6913)
      (sideC scaleneTriangle6913) ((42162548581362908 : ℝ) / 10 ^ 16) := by
    rw [yffPoly_def, ha, hb, hc]; norm_num
  exact ⟨hmono.lt_iff_lt.mp (hu0 ▸ hlo), hmono.lt_iff_lt.mp (hu0.symm ▸ hhi)⟩

/-- Verification of the Section 12 numerical coordinate for $Y_m$ in the 6--9--13 triangle:
$|t_1(Y_m) - 0.4500479513210176| < 10^{-15}$. -/
theorem scaleneTriangle6913_yffMidpoint_firstSumNormTrilinear :
    |firstSumNormTrilinear scaleneTriangle6913 (yffMidpoint scaleneTriangle6913) -
      (4500479513210176 : ℝ) / 10 ^ 16| < (1 : ℝ) / 10 ^ 15 := by
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  obtain ⟨hu_lo, hu_hi⟩ := scaleneTriangle6913_yffParam_bounds
  have hformula := firstSumNormTrilinear_yffMidpoint scaleneTriangle6913
  dsimp only at hformula
  rw [hformula, ha, hb, hc]
  set u := yffParam scaleneTriangle6913
  set u₀ : ℝ := 42162548581362907 / 10 ^ 16
  set u₁ : ℝ := 42162548581362908 / 10 ^ 16
  have hu : u₀ ≤ u ∧ u ≤ u₁ := ⟨hu_lo.le, hu_hi.le⟩
  have hu0 : 0 ≤ u₀ := by dsimp [u₀]; norm_num
  have hau : (6 - u₁) ≤ 6 - u ∧ 6 - u ≤ (6 - u₀) := ⟨by linarith, by linarith⟩
  have hbu : (9 - u₁) ≤ 9 - u ∧ 9 - u ≤ (9 - u₀) := ⟨by linarith, by linarith⟩
  have hau0 : 0 ≤ 6 - u₁ := by dsimp [u₁]; norm_num
  have hbu0 : 0 ≤ 9 - u₁ := by dsimp [u₁]; norm_num
  have hu2 := mul_mem_Icc hu0 hu0 hu hu
  have hu2sq : u₀ * u₀ ≤ u ^ 2 ∧ u ^ 2 ≤ u₁ * u₁ := by rw [sq]; exact hu2
  have habu := mul_mem_Icc hau0 hbu0 hau hbu
  have hubu := mul_mem_Icc hu0 hbu0 hu hbu
  have huau := mul_mem_Icc hu0 hau0 hu hau
  have hS1 : (u₀ * u₀ + (6 - u₁) * (9 - u₁) + u₀ * (9 - u₁)) ≤
      u ^ 2 + (6 - u) * (9 - u) + u * (9 - u) ∧
      u ^ 2 + (6 - u) * (9 - u) + u * (9 - u) ≤
        (u₁ * u₁ + (6 - u₀) * (9 - u₀) + u₁ * (9 - u₀)) := by
    rw [sq]; exact ⟨by linarith [hu2.1, habu.1, hubu.1], by linarith [hu2.2, habu.2, hubu.2]⟩
  have hS2 : ((6 - u₁) * (9 - u₁) + u₀ * u₀ + u₀ * (6 - u₁)) ≤
      (6 - u) * (9 - u) + u ^ 2 + u * (6 - u) ∧
      (6 - u) * (9 - u) + u ^ 2 + u * (6 - u) ≤
        ((6 - u₀) * (9 - u₀) + u₁ * u₁ + u₁ * (6 - u₀)) := by
    rw [sq]; exact ⟨by linarith [habu.1, hu2.1, huau.1], by linarith [habu.2, hu2.2, huau.2]⟩
  have hS10 : 0 ≤ u₀ * u₀ + (6 - u₁) * (9 - u₁) + u₀ * (9 - u₁) := by
    dsimp [u₀, u₁]; norm_num
  have hS20 : 0 ≤ (6 - u₁) * (9 - u₁) + u₀ * u₀ + u₀ * (6 - u₁) := by
    dsimp [u₀, u₁]; norm_num
  have hwxA := mul_mem_Icc hS20 (mul_nonneg hu0 hu0) hS2 hu2sq
  have hwxB := mul_mem_Icc hS10 (mul_nonneg hau0 hbu0) hS1 habu
  have hwyA := mul_mem_Icc hS20 (mul_nonneg hau0 hbu0) hS2 habu
  have hwyB := mul_mem_Icc hS10 (mul_nonneg hu0 hu0) hS1 hu2sq
  have hwzA := mul_mem_Icc hS20 (mul_nonneg hu0 hbu0) hS2 hubu
  have hwzB := mul_mem_Icc hS10 (mul_nonneg hu0 hau0) hS1 huau
  set S1 := u ^ 2 + (6 - u) * (9 - u) + u * (9 - u)
  set S2 := (6 - u) * (9 - u) + u ^ 2 + u * (6 - u)
  set wx := S2 * u ^ 2 + S1 * ((6 - u) * (9 - u))
  set wy := S2 * ((6 - u) * (9 - u)) + S1 * u ^ 2
  set wz := S2 * (u * (9 - u)) + S1 * (u * (6 - u))
  set wx₀ := (6 - u₁) * (9 - u₁) * (u₀ * u₀ + (6 - u₁) * (9 - u₁) + u₀ * (9 - u₁)) +
    u₀ * u₀ * ((6 - u₁) * (9 - u₁) + u₀ * u₀ + u₀ * (6 - u₁))
  set wx₁ := (6 - u₀) * (9 - u₀) * (u₁ * u₁ + (6 - u₀) * (9 - u₀) + u₁ * (9 - u₀)) +
    u₁ * u₁ * ((6 - u₀) * (9 - u₀) + u₁ * u₁ + u₁ * (6 - u₀))
  set wy₀ := ((6 - u₁) * (9 - u₁) + u₀ * u₀ + u₀ * (6 - u₁)) * ((6 - u₁) * (9 - u₁)) +
    (u₀ * u₀ + (6 - u₁) * (9 - u₁) + u₀ * (9 - u₁)) * (u₀ * u₀)
  set wy₁ := ((6 - u₀) * (9 - u₀) + u₁ * u₁ + u₁ * (6 - u₀)) * ((6 - u₀) * (9 - u₀)) +
    (u₁ * u₁ + (6 - u₀) * (9 - u₀) + u₁ * (9 - u₀)) * (u₁ * u₁)
  set wz₀ := ((6 - u₁) * (9 - u₁) + u₀ * u₀ + u₀ * (6 - u₁)) * (u₀ * (9 - u₁)) +
    (u₀ * u₀ + (6 - u₁) * (9 - u₁) + u₀ * (9 - u₁)) * (u₀ * (6 - u₁))
  set wz₁ := ((6 - u₀) * (9 - u₀) + u₁ * u₁ + u₁ * (6 - u₀)) * (u₁ * (9 - u₀)) +
    (u₁ * u₁ + (6 - u₀) * (9 - u₀) + u₁ * (9 - u₀)) * (u₁ * (6 - u₀))
  have hwx : wx₀ ≤ wx ∧ wx ≤ wx₁ :=
    ⟨by dsimp [wx, wx₀]; linarith [hwxA.1, hwxB.1],
     by dsimp [wx, wx₁]; linarith [hwxA.2, hwxB.2]⟩
  have hwy : wy₀ ≤ wy ∧ wy ≤ wy₁ :=
    ⟨by dsimp [wy, wy₀]; linarith [hwyA.1, hwyB.1],
     by dsimp [wy, wy₁]; linarith [hwyA.2, hwyB.2]⟩
  have hwz : wz₀ ≤ wz ∧ wz ≤ wz₁ :=
    ⟨by dsimp [wz, wz₀]; linarith [hwzA.1, hwzB.1],
     by dsimp [wz, wz₁]; linarith [hwzA.2, hwzB.2]⟩
  have hden0 : 0 < wx₀ / 6 + wy₀ / 9 + wz₀ / 13 := by
    dsimp [wx₀, wy₀, wz₀, u₀, u₁]; norm_num
  have hwx0 : 0 ≤ wx₀ / 6 := by dsimp [wx₀, u₀, u₁]; norm_num
  have hnum_m : wx₀ / 6 ≤ wx / 6 ∧ wx / 6 ≤ wx₁ / 6 :=
    ⟨div_le_div_of_nonneg_right hwx.1 (by norm_num),
     div_le_div_of_nonneg_right hwx.2 (by norm_num)⟩
  have hden_m : wx₀ / 6 + wy₀ / 9 + wz₀ / 13 ≤ wx / 6 + wy / 9 + wz / 13 ∧
      wx / 6 + wy / 9 + wz / 13 ≤ wx₁ / 6 + wy₁ / 9 + wz₁ / 13 :=
    ⟨by linarith [div_le_div_of_nonneg_right hwx.1 (by norm_num : (0 : ℝ) ≤ 6),
        div_le_div_of_nonneg_right hwy.1 (by norm_num : (0 : ℝ) ≤ 9),
        div_le_div_of_nonneg_right hwz.1 (by norm_num : (0 : ℝ) ≤ 13)],
     by linarith [div_le_div_of_nonneg_right hwx.2 (by norm_num : (0 : ℝ) ≤ 6),
        div_le_div_of_nonneg_right hwy.2 (by norm_num : (0 : ℝ) ≤ 9),
        div_le_div_of_nonneg_right hwz.2 (by norm_num : (0 : ℝ) ≤ 13)]⟩
  have hratio := div_mem_Icc hwx0 hden0 hnum_m hden_m
  have hb_lo : (4500479513210176 : ℝ) / 10 ^ 16 - 1 / 10 ^ 15 <
      (wx₀ / 6) / (wx₁ / 6 + wy₁ / 9 + wz₁ / 13) := by
    dsimp [wx₀, wx₁, wy₁, wz₁, u₀, u₁]; norm_num
  have hb_hi : (wx₁ / 6) / (wx₀ / 6 + wy₀ / 9 + wz₀ / 13) <
      (4500479513210176 : ℝ) / 10 ^ 16 + 1 / 10 ^ 15 := by
    dsimp [wx₀, wx₁, wy₀, wz₀, u₀, u₁]; norm_num
  exact abs_lt.mpr ⟨by linarith [hratio.1, hb_lo], by linarith [hratio.2, hb_hi]⟩

/-- Verification of the Section 12 numerical coordinate for $Y_c$ in the 6--9--13 triangle:
$|t_1(Y_c) - 0.74405842325530666| < 3 \times 10^{-16}$. -/
theorem scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear :
    |firstSumNormTrilinear scaleneTriangle6913 (yffConicCenter scaleneTriangle6913) -
      (74405842325530666 : ℝ) / 10 ^ 17| < (3 : ℝ) / 10 ^ 16 := by
  obtain ⟨ha, hb, hc⟩ := scaleneTriangle6913_sides
  obtain ⟨hu_lo, hu_hi⟩ := scaleneTriangle6913_yffParam_bounds
  have hY : firstYffPoint scaleneTriangle6913 ≠ secondYffPoint scaleneTriangle6913 := by
    rw [ne_eq, firstYffPoint_eq_secondYffPoint_iff_equilateral, equilateral_iff_sides_eq, ha, hb]
    norm_num
  have hformula := firstSumNormTrilinear_yffConicCenter scaleneTriangle6913 hY
  dsimp only at hformula
  rw [hformula, yffLineTriple_def, ha, hb, hc]
  dsimp only
  set u := yffParam scaleneTriangle6913
  set u₀ : ℝ := 42162548581362907 / 10 ^ 16
  set u₁ : ℝ := 42162548581362908 / 10 ^ 16
  have hu : u₀ ≤ u ∧ u ≤ u₁ := ⟨hu_lo.le, hu_hi.le⟩
  have hau : 6 - u₁ ≤ 6 - u ∧ 6 - u ≤ 6 - u₀ := ⟨by linarith, by linarith⟩
  have hbu : 9 - u₁ ≤ 9 - u ∧ 9 - u ≤ 9 - u₀ := ⟨by linarith, by linarith⟩
  have hcu : 13 - u₁ ≤ 13 - u ∧ 13 - u ≤ 13 - u₀ := ⟨by linarith, by linarith⟩
  have h2u : 2 * u₀ - 6 ≤ 2 * u - 6 ∧ 2 * u - 6 ≤ 2 * u₁ - 6 := ⟨by linarith, by linarith⟩
  have hb2u : 9 - 2 * u₁ ≤ 9 - 2 * u ∧ 9 - 2 * u ≤ 9 - 2 * u₀ := ⟨by linarith, by linarith⟩
  have hc2u : 13 - 2 * u₁ ≤ 13 - 2 * u ∧ 13 - 2 * u ≤ 13 - 2 * u₀ := ⟨by linarith, by linarith⟩
  have hau0 : 0 ≤ 6 - u₁ := by dsimp [u₁]; norm_num
  have hbu0 : 0 ≤ 9 - u₁ := by dsimp [u₁]; norm_num
  have hcu0 : 0 ≤ 13 - u₁ := by dsimp [u₁]; norm_num
  have h2u0 : 0 ≤ 2 * u₀ - 6 := by dsimp [u₀]; norm_num
  have hb2u0 : 0 ≤ 9 - 2 * u₁ := by dsimp [u₁]; norm_num
  have hc2u0 : 0 ≤ 13 - 2 * u₁ := by dsimp [u₁]; norm_num
  have hnpA := mul_mem_Icc h2u0 hbu0 h2u hbu
  have hnpB := mul_mem_Icc (mul_nonneg h2u0 hbu0) hcu0 hnpA hcu
  have hnp : 6 * ((2 * u₀ - 6) * (9 - u₁) * (13 - u₁)) ≤
      -(6 * (6 - 2 * u) * (9 - u) * (13 - u)) ∧
      -(6 * (6 - 2 * u) * (9 - u) * (13 - u)) ≤
        6 * ((2 * u₁ - 6) * (9 - u₀) * (13 - u₀)) := by
    have heq : -(6 * (6 - 2 * u) * (9 - u) * (13 - u)) =
        6 * ((2 * u - 6) * (9 - u) * (13 - u)) := by ring
    rw [heq]
    exact ⟨by linarith [hnpB.1], by linarith [hnpB.2]⟩
  have hqA := mul_mem_Icc hb2u0 hcu0 hb2u hcu
  have hqB := mul_mem_Icc (mul_nonneg hb2u0 hcu0) hau0 hqA hau
  have hq : 9 * ((9 - 2 * u₁) * (13 - u₁) * (6 - u₁)) ≤
      9 * (9 - 2 * u) * (13 - u) * (6 - u) ∧
      9 * (9 - 2 * u) * (13 - u) * (6 - u) ≤
        9 * ((9 - 2 * u₀) * (13 - u₀) * (6 - u₀)) := by
    have heq : 9 * (9 - 2 * u) * (13 - u) * (6 - u) =
        9 * ((9 - 2 * u) * (13 - u) * (6 - u)) := by ring
    rw [heq]
    exact ⟨by linarith [hqB.1], by linarith [hqB.2]⟩
  have hrA := mul_mem_Icc hc2u0 hau0 hc2u hau
  have hrB := mul_mem_Icc (mul_nonneg hc2u0 hau0) hbu0 hrA hbu
  have hr : 13 * ((13 - 2 * u₁) * (6 - u₁) * (9 - u₁)) ≤
      13 * (13 - 2 * u) * (6 - u) * (9 - u) ∧
      13 * (13 - 2 * u) * (6 - u) * (9 - u) ≤
        13 * ((13 - 2 * u₀) * (6 - u₀) * (9 - u₀)) := by
    have heq : 13 * (13 - 2 * u) * (6 - u) * (9 - u) =
        13 * ((13 - 2 * u) * (6 - u) * (9 - u)) := by ring
    rw [heq]
    exact ⟨by linarith [hrB.1], by linarith [hrB.2]⟩
  set p := 6 * (6 - 2 * u) * (9 - u) * (13 - u)
  set q := 9 * (9 - 2 * u) * (13 - u) * (6 - u)
  set r := 13 * (13 - 2 * u) * (6 - u) * (9 - u)
  set np₀ := 6 * ((2 * u₀ - 6) * (9 - u₁) * (13 - u₁))
  set np₁ := 6 * ((2 * u₁ - 6) * (9 - u₀) * (13 - u₀))
  set q₀ := 9 * ((9 - 2 * u₁) * (13 - u₁) * (6 - u₁))
  set q₁ := 9 * ((9 - 2 * u₀) * (13 - u₀) * (6 - u₀))
  set r₀ := 13 * ((13 - 2 * u₁) * (6 - u₁) * (9 - u₁))
  set r₁ := 13 * ((13 - 2 * u₀) * (6 - u₀) * (9 - u₀))
  have hnp0 : 0 ≤ np₀ := by dsimp [np₀, u₀, u₁]; norm_num
  have hq0 : 0 ≤ q₀ := by dsimp [q₀, u₀, u₁]; norm_num
  have hr0 : 0 ≤ r₀ := by dsimp [r₀, u₀, u₁]; norm_num
  have hs0 : np₀ + q₀ + r₀ ≤ -p + q + r ∧ -p + q + r ≤ np₁ + q₁ + r₁ :=
    ⟨by linarith [hnp.1, hq.1, hr.1], by linarith [hnp.2, hq.2, hr.2]⟩
  have hs1 : np₀ + q₀ - r₁ ≤ -p + q - r ∧ -p + q - r ≤ np₁ + q₁ - r₀ :=
    ⟨by linarith [hnp.1, hq.1, hr.2], by linarith [hnp.2, hq.2, hr.1]⟩
  have hs2 : np₀ + r₀ - q₁ ≤ -p - q + r ∧ -p - q + r ≤ np₁ + r₁ - q₀ :=
    ⟨by linarith [hnp.1, hq.2, hr.1], by linarith [hnp.2, hq.1, hr.2]⟩
  have hs00 : 0 ≤ np₀ + q₀ + r₀ := by dsimp [np₀, q₀, r₀, u₀, u₁]; norm_num
  have hs10 : 0 ≤ np₀ + q₀ - r₁ := by dsimp [np₀, q₀, r₁, u₀, u₁]; norm_num
  have hs20 : 0 ≤ np₀ + r₀ - q₁ := by dsimp [np₀, q₁, r₀, u₀, u₁]; norm_num
  have hd0 := mul_mem_Icc hnp0 hs00 hnp hs0
  have hd1 := mul_mem_Icc hq0 hs10 hq hs1
  have hd2 := mul_mem_Icc hr0 hs20 hr hs2
  set nw₀ := np₀ * (np₀ + q₀ + r₀)
  set nw₀' := np₁ * (np₁ + q₁ + r₁)
  set nw₁ := q₀ * (np₀ + q₀ - r₁)
  set nw₁' := q₁ * (np₁ + q₁ - r₀)
  set nw₂ := r₀ * (np₀ + r₀ - q₁)
  set nw₂' := r₁ * (np₁ + r₁ - q₀)
  have hden_pos : 0 < nw₀ / 6 + nw₁ / 9 + nw₂ / 13 := by
    dsimp [nw₀, nw₁, nw₂, np₀, q₀, q₁, r₀, r₁, u₀, u₁]; norm_num
  have hneg_ratio :
      (p * (-p + q + r) / 6) /
          (p * (-p + q + r) / 6 + q * (p - q + r) / 9 + r * (p + q - r) / 13) =
        (-p * (-p + q + r) / 6) /
          (-p * (-p + q + r) / 6 + q * (-p + q - r) / 9 + r * (-p - q + r) / 13) := by
    set num := -p * (-p + q + r) / 6
    set den := -p * (-p + q + r) / 6 + q * (-p + q - r) / 9 + r * (-p - q + r) / 13
    have hnum_eq : p * (-p + q + r) / 6 = -num := by dsimp [num]; ring
    have hden_eq :
        p * (-p + q + r) / 6 + q * (p - q + r) / 9 + r * (p + q - r) / 13 = -den := by
      dsimp [den]; ring
    rw [show (p * (-p + q + r) / 6) /
        (p * (-p + q + r) / 6 + q * (p - q + r) / 9 + r * (p + q - r) / 13) =
        (-num) / (-den) from by congr 1, neg_div_neg_eq]
  rw [hneg_ratio]
  have hnw0 : 0 ≤ nw₀ / 6 := by
    dsimp [nw₀, np₀, q₀, r₀, u₀, u₁]; norm_num
  have hnum_c : nw₀ / 6 ≤ -p * (-p + q + r) / 6 ∧ -p * (-p + q + r) / 6 ≤ nw₀' / 6 :=
    ⟨div_le_div_of_nonneg_right hd0.1 (by norm_num),
     div_le_div_of_nonneg_right hd0.2 (by norm_num)⟩
  have hden_c :
      nw₀ / 6 + nw₁ / 9 + nw₂ / 13 ≤
        -p * (-p + q + r) / 6 + q * (-p + q - r) / 9 + r * (-p - q + r) / 13 ∧
      -p * (-p + q + r) / 6 + q * (-p + q - r) / 9 + r * (-p - q + r) / 13 ≤
        nw₀' / 6 + nw₁' / 9 + nw₂' / 13 :=
    ⟨by linarith [div_le_div_of_nonneg_right hd0.1 (by norm_num : (0 : ℝ) ≤ 6),
        div_le_div_of_nonneg_right hd1.1 (by norm_num : (0 : ℝ) ≤ 9),
        div_le_div_of_nonneg_right hd2.1 (by norm_num : (0 : ℝ) ≤ 13)],
     by linarith [div_le_div_of_nonneg_right hd0.2 (by norm_num : (0 : ℝ) ≤ 6),
        div_le_div_of_nonneg_right hd1.2 (by norm_num : (0 : ℝ) ≤ 9),
        div_le_div_of_nonneg_right hd2.2 (by norm_num : (0 : ℝ) ≤ 13)]⟩
  have hratio := div_mem_Icc hnw0 hden_pos hnum_c hden_c
  have hb_lo : (74405842325530666 : ℝ) / 10 ^ 17 - 3 / 10 ^ 16 <
      (nw₀ / 6) / (nw₀' / 6 + nw₁' / 9 + nw₂' / 13) := by
    dsimp [nw₀, nw₀', nw₁', nw₂', np₀, np₁, q₀, q₁, r₀, r₁, u₀, u₁]; norm_num
  have hb_hi : (nw₀' / 6) / (nw₀ / 6 + nw₁ / 9 + nw₂ / 13) <
      (74405842325530666 : ℝ) / 10 ^ 17 + 3 / 10 ^ 16 := by
    dsimp [nw₀, nw₀', nw₁, nw₂, np₀, np₁, q₀, q₁, r₀, r₁, u₀, u₁]; norm_num
  exact abs_lt.mpr ⟨by linarith [hratio.1, hb_lo], by linarith [hratio.2, hb_hi]⟩

/-- Comparison with the IEEE float64-rounded decimal `0.7440584232553069` printed in Section 12
of `GeometricYff.tex` (differing from the exact value `0.74405842325530666...` by
$\approx 2.4 \times 10^{-16}$): $|t_1(Y_c) - 0.7440584232553069| < 10^{-15}$. -/
theorem scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear_paper :
    |firstSumNormTrilinear scaleneTriangle6913 (yffConicCenter scaleneTriangle6913) -
      (7440584232553069 : ℝ) / 10 ^ 16| < (1 : ℝ) / 10 ^ 15 := by
  have h := abs_lt.mp scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

end Scalene6913AndSection12

end Papers.arxiv_2601_17881
