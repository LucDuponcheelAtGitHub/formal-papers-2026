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

public import Papers.arxiv_2601_17881.YffPoints

/-!
# Yff Point Concurrences and Perpendicularities in Right and $60^\circ$ Triangles

Formalization of Sections 2 and 3 of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), establishing:
- **Theorem 2.1**: In a right triangle $ABC$ with right angle at $B$,
  the lines $A Y_2$, $C Y_1$, and $X_8 X_{20}$ are concurrent
  (`rightTriangle_AY2_CY1_X8X20_baryDet3`, `rightTriangle_AY2_CY1_X8X20_existsUnique`,
  `rightTriangle_AY2_CY1_X8X20_concurrent`).
- **Theorem 2.2 (`30-60-90-X8X21`)**: In a $30^\circ$-$60^\circ$-$90^\circ$ triangle $ABC$ with
  right angle at $B$ and $\angle ACB = \pi / 6$, the lines $A Y_1$, $B Y_2$, and $X_8 X_{21}$
  (where $X_{21}$ is the Schiffler point `schifflerCenter T`) are concurrent
  (`thirtySixtyNinety_AY1_BY2_X8X21_baryDet3`, `thirtySixtyNinety_AY1_BY2_X8X21_existsUnique`,
  `thirtySixtyNinety_AY1_BY2_X8X21_concurrent`).
- **Theorem 2.4 (`BX8`)**: In a right triangle $ABC$ with right angle at $B$, the lines $B X_8$
  and $X_1 X_3$ share the infinite point $(b + c - a : -2b : a + b - c)$, are parallel
  (`rightTriangle_BX8_parallel_X1X3`), satisfy $B -_{\mathrm{v}} X_8 = (-2) \bullet
  (X_3 -_{\mathrm{v}} X_1)$, and $B X_8 \perp Y_1 Y_2$ (`rightTriangle_BX8_perp_yffLine`).
- **Theorem 3.1 (`60X8`)**: In a triangle $ABC$ with $\angle ACB = \pi / 3$, the lines $A Y_1$,
  $B Y_2$, and $X_3 X_8$ are concurrent (`sixtyDegreeC_AY1_BY2_X3X8_baryDet3`,
  `sixtyDegreeC_AY1_BY2_X3X8_concurrent`).

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 2, Theorem 2.1: `rightTriangle_AY2_CY1_X8X20_baryDet3`,
    `rightTriangle_AY2_CY1_X8X20_existsUnique`, `rightTriangle_AY2_CY1_X8X20_concurrent`.
  - Section 2, Theorem 2.2 (`30-60-90-X8X21`): `schifflerCenter_mem_eulerLine`,
    `thirtySixtyNinety_AY1_BY2_X8X21_baryDet3`, `thirtySixtyNinety_AY1_BY2_X8X21_existsUnique`,
    `thirtySixtyNinety_AY1_BY2_X8X21_concurrent`.
  - Section 2, Theorem 2.4 (`BX8`): `rightTriangle_BX8_infiniteTriple`,
    `rightTriangle_circumcenterCenter_eq_baryPoint`, `rightTriangle_X1X3_infiniteTriple`,
    `rightTriangle_B_vsub_nagelCenter`, `rightTriangle_BX8_parallel_X1X3`,
    `rightTriangle_BX8_perp_yffLine`.
  - Section 3, Theorem 3.1 (`60X8`): `sixtyDegreeC_AY1_BY2_X3X8_baryDet3`,
    `sixtyDegreeC_AY1_BY2_X3X8_concurrent`.
-/

@[expose] public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section SpecialAngleRelations

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A triangle has a right angle at vertex $B$ if and only if $a^2 + c^2 = b^2$. -/
theorem rightAngleB_iff_sq_add_sq_eq_sq (T : Affine.Triangle ℝ P) :
    ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2 ↔
      sideA T ^ 2 + sideC T ^ 2 = sideB T ^ 2 := by
  have ha := sideA_pos T
  have hc := sideC_pos T
  have hcos : sideB T ^ 2 = sideC T ^ 2 + sideA T ^ 2 -
      2 * sideC T * sideA T * Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 0) (T.points 1) (T.points 2)
    rw [dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)] at h
    rw [sideA_def, sideB_def, sideC_def]
    simp only [sq] at *
    linarith
  have h0 : 0 ≤ ∠ (T.points 0) (T.points 1) (T.points 2) := angle_nonneg _ _ _
  have hpi : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ Real.pi := angle_le_pi _ _ _
  constructor
  · intro hB
    rw [hB, Real.cos_pi_div_two] at hcos
    linarith
  · intro hpyth
    have hcz : 2 * sideC T * sideA T * Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) = 0 := by
      linarith
    have hcos0 : Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) = 0 :=
      (mul_eq_zero.mp hcz).resolve_left (by positivity)
    have hpi2_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hmem : ∠ (T.points 0) (T.points 1) (T.points 2) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨h0, hpi⟩
    have hcos_eq :
        Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) = Real.cos (Real.pi / 2) := by
      rw [hcos0, Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos.injOn hmem hpi2_mem hcos_eq

/-- In a $30^\circ$-$60^\circ$-$90^\circ$ triangle with right angle at $B$ and
$\angle ACB = \pi / 6$, the side lengths satisfy $a^2 + c^2 = b^2$, $a = c \sqrt{3}$, and
$b = 2c$. -/
theorem thirtySixtyNinety_sides (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 6) :
    sideA T ^ 2 + sideC T ^ 2 = sideB T ^ 2 ∧
      sideA T = sideC T * Real.sqrt 3 ∧ sideB T = 2 * sideC T := by
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hpyth : sideA T ^ 2 + sideC T ^ 2 = sideB T ^ 2 :=
    (rightAngleB_iff_sq_add_sq_eq_sq T).mp hB
  have hcosC : sideC T ^ 2 = sideA T ^ 2 + sideB T ^ 2 -
      2 * sideA T * sideB T * Real.cos (Real.pi / 6) := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 0) (T.points 2) (T.points 1)
    rw [hC, dist_comm (T.points 0) (T.points 2)] at h
    rw [sideA_def, sideB_def, sideC_def]
    simp only [sq] at *
    linarith
  rw [Real.cos_pi_div_six] at hcosC
  have hrel : sideA T * (sideB T * Real.sqrt 3 - 2 * sideA T) = 0 := by
    linear_combination hcosC - hpyth
  have hlin : sideB T * Real.sqrt 3 = 2 * sideA T :=
    sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left ha.ne')
  have hsq3 : 3 * sideB T ^ 2 = 4 * sideA T ^ 2 := by
    have h3 : (sideB T * Real.sqrt 3) ^ 2 = (2 * sideA T) ^ 2 := congrArg (· ^ 2) hlin
    have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination h3 - sideB T ^ 2 * hsqrt3
  have hasq : sideA T ^ 2 = (sideC T * Real.sqrt 3) ^ 2 := by
    have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -3 * hpyth - hsq3 - sideC T ^ 2 * hsqrt3
  have ha_eq : sideA T = sideC T * Real.sqrt 3 := by
    have hpos : 0 < sideC T * Real.sqrt 3 := by positivity
    nlinarith
  have hbsq : sideB T ^ 2 = (2 * sideC T) ^ 2 := by
    have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -hpyth + hasq + sideC T ^ 2 * hsqrt3
  have hb_eq : sideB T = 2 * sideC T := by nlinarith
  exact ⟨hpyth, ha_eq, hb_eq⟩

/-- In a triangle with $\angle ACB = \pi / 3$, the Law of Cosines gives $c^2 = a^2 + b^2 - ab$. -/
theorem sixtyDegreeC_side_eq (T : Affine.Triangle ℝ P)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 3) :
    sideC T ^ 2 = sideA T ^ 2 + sideB T ^ 2 - sideA T * sideB T := by
  have hcosC := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 0) (T.points 2) (T.points 1)
  rw [hC, Real.cos_pi_div_three, dist_comm (T.points 0) (T.points 2)] at hcosC
  rw [sideA_def, sideB_def, sideC_def]
  simp only [sq] at *
  linarith

end SpecialAngleRelations

section SchifflerAndCoordinateTriples

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Homogeneous barycentric coordinate triple of the circumcenter $X_3$. -/
noncomputable def circumcenterTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (sideA T ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2),
   sideB T ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2),
   sideC T ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2))

/-- Homogeneous barycentric coordinate triple of the Nagel point $X_8$. -/
noncomputable def nagelTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (sideB T + sideC T - sideA T, sideC T + sideA T - sideB T, sideA T + sideB T - sideC T)

/-- Homogeneous barycentric coordinate triple of the de Longchamps point $X_{20}$. -/
noncomputable def deLongchampsTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (3 * sideA T ^ 4 - 2 * sideA T ^ 2 * sideB T ^ 2 - 2 * sideA T ^ 2 * sideC T ^ 2 -
     sideB T ^ 4 + 2 * sideB T ^ 2 * sideC T ^ 2 - sideC T ^ 4,
   3 * sideB T ^ 4 - 2 * sideB T ^ 2 * sideC T ^ 2 - 2 * sideB T ^ 2 * sideA T ^ 2 -
     sideC T ^ 4 + 2 * sideC T ^ 2 * sideA T ^ 2 - sideA T ^ 4,
   3 * sideC T ^ 4 - 2 * sideC T ^ 2 * sideA T ^ 2 - 2 * sideC T ^ 2 * sideB T ^ 2 -
     sideA T ^ 4 + 2 * sideA T ^ 2 * sideB T ^ 2 - sideB T ^ 4)

/-- Homogeneous barycentric coordinate triple of the Schiffler point $X_{21}$. -/
noncomputable def schifflerTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T),
   sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T),
   sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T))

/-- Homogeneous barycentric coordinate triple of the first Yff point $Y_1$. -/
noncomputable def firstYffTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (yffParam T ^ 2,
   (sideA T - yffParam T) * (sideB T - yffParam T),
   yffParam T * (sideB T - yffParam T))

/-- Homogeneous barycentric coordinate triple of the second Yff point $Y_2$. -/
noncomputable def secondYffTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  ((sideA T - yffParam T) * (sideB T - yffParam T),
   yffParam T ^ 2,
   yffParam T * (sideA T - yffParam T))

/-- Homogeneous barycentric line triple `baryCross A Y₁` for line $A Y_1$. -/
noncomputable def lineAY1Triple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  baryCross (1, 0, 0) (firstYffTriple T)

/-- Homogeneous barycentric line triple `baryCross B Y₂` for line $B Y_2$. -/
noncomputable def lineBY2Triple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  baryCross (0, 1, 0) (secondYffTriple T)

/-- Homogeneous barycentric line triple `baryCross A Y₂` for line $A Y_2$. -/
noncomputable def lineAY2Triple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  baryCross (1, 0, 0) (secondYffTriple T)

/-- Homogeneous barycentric line triple `baryCross C Y₁` for line $C Y_1$. -/
noncomputable def lineCY1Triple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  baryCross (0, 0, 1) (firstYffTriple T)

private theorem circumcenterTriple_sum_ne_zero (T : Affine.Triangle ℝ P) :
    (circumcenterTriple T).1 + (circumcenterTriple T).2.1 + (circumcenterTriple T).2.2 ≠ 0 := by
  have hHeron := heronPoly16_sides_pos T
  rw [circumcenterTriple, sum_sq_mul_innerFactor_eq]
  positivity

private theorem nagelTriple_sum_ne_zero (T : Affine.Triangle ℝ P) :
    (nagelTriple T).1 + (nagelTriple T).2.1 + (nagelTriple T).2.2 ≠ 0 := by
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  rw [nagelTriple]
  linarith

private theorem deLongchampsTriple_sum_ne_zero (T : Affine.Triangle ℝ P) :
    (deLongchampsTriple T).1 + (deLongchampsTriple T).2.1 + (deLongchampsTriple T).2.2 ≠ 0 := by
  have hHeron := heronPoly16_sides_pos T
  dsimp [deLongchampsTriple]
  rw [heronPoly16_apply] at hHeron
  intro h0
  linarith

private theorem schifflerTriple_sum_ne_zero (T : Affine.Triangle ℝ P) :
    (schifflerTriple T).1 + (schifflerTriple T).2.1 + (schifflerTriple T).2.2 ≠ 0 := by
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hsa := sideB_add_sideC_sub_sideA_pos T
  have hsb := sideC_add_sideA_sub_sideB_pos T
  have hsc := sideA_add_sideB_sub_sideC_pos T
  rw [schifflerTriple]
  positivity

/-- The Schiffler point $X_{21}$ lies on the Euler line of any non-equilateral triangle. -/
theorem schifflerCenter_mem_eulerLine (T : Affine.Triangle ℝ P)
    (hne : centroidCenter T ≠ circumcenterCenter T) :
    schifflerCenter T ∈ line[ℝ, centroidCenter T, circumcenterCenter T] := by
  have hind := triangle_affineIndependent T
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  rw [schifflerCenter_def, centroidCenter_eq_baryPoint, circumcenterCenter_eq_baryPoint]
  have hc :
      baryCross (1, 1, 1) (circumcenterTriple T) =
        ((circumcenterTriple T).2.2 - (circumcenterTriple T).2.1,
         (circumcenterTriple T).1 - (circumcenterTriple T).2.2,
         (circumcenterTriple T).2.1 - (circumcenterTriple T).1) := by
    rw [baryCross_def]; ext <;> dsimp <;> ring
  have hne' :
      baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1 ≠
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (circumcenterTriple T).1 (circumcenterTriple T).2.1 (circumcenterTriple T).2.2 := by
    rw [circumcenterTriple, ← centroidCenter_eq_baryPoint, ← circumcenterCenter_eq_baryPoint]
    exact hne
  change baryPoint (T.points 0) (T.points 1) (T.points 2)
      (schifflerTriple T).1 (schifflerTriple T).2.1 (schifflerTriple T).2.2 ∈
    line[ℝ, baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1,
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (circumcenterTriple T).1 (circumcenterTriple T).2.1 (circumcenterTriple T).2.2]
  rw [← baryLine_baryCross_eq_line hind (by norm_num) (circumcenterTriple_sum_ne_zero T) hne',
    hc, baryPoint_mem_baryLine_iff hind (schifflerTriple_sum_ne_zero T)]
  rw [schifflerTriple, circumcenterTriple]
  dsimp
  linear_combination
    -(1 / 2 : ℝ) * sideA T ^ 2 *
      (sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T) -
        sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T)) *
      h2SA -
    (1 / 2 : ℝ) * sideB T ^ 2 *
      (sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T) -
        sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T)) *
      h2SB -
    (1 / 2 : ℝ) * sideC T ^ 2 *
      (sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T) -
        sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T)) *
      h2SC

private theorem pointA_ne_firstYffPoint (T : Affine.Triangle ℝ P) :
    T.points 0 ≠ firstYffPoint T := by
  have hind := triangle_affineIndependent T
  have hu := (yffParam_pos T).ne'
  have hbu := (sideB_sub_yffParam_pos T).ne'
  rw [firstYffPoint_def]
  nth_rw 1 [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
  rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (firstYffWeightSum_pos T).ne']
  rintro ⟨k, hkne, _, _, hk3⟩
  exact mul_ne_zero hkne (mul_ne_zero hu hbu) hk3.symm

private theorem pointB_ne_secondYffPoint (T : Affine.Triangle ℝ P) :
    T.points 1 ≠ secondYffPoint T := by
  have hind := triangle_affineIndependent T
  have hu := (yffParam_pos T).ne'
  have hau := (sideA_sub_yffParam_pos T).ne'
  rw [secondYffPoint_def]
  nth_rw 1 [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
  rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (secondYffWeightSum_pos T).ne']
  rintro ⟨k, hkne, _, _, hk3⟩
  exact mul_ne_zero hkne (mul_ne_zero hu hau) hk3.symm

private theorem pointA_ne_secondYffPoint (T : Affine.Triangle ℝ P) :
    T.points 0 ≠ secondYffPoint T := by
  have hind := triangle_affineIndependent T
  have hu := pow_ne_zero 2 (yffParam_pos T).ne'
  rw [secondYffPoint_def]
  nth_rw 1 [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
  rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (secondYffWeightSum_pos T).ne']
  rintro ⟨k, hkne, _, hk2, _⟩
  exact mul_ne_zero hkne hu hk2.symm

private theorem pointC_ne_firstYffPoint (T : Affine.Triangle ℝ P) :
    T.points 2 ≠ firstYffPoint T := by
  have hind := triangle_affineIndependent T
  have hu := pow_ne_zero 2 (yffParam_pos T).ne'
  rw [firstYffPoint_def]
  nth_rw 1 [← baryPoint_zero_zero_one (T.points 0) (T.points 1) (T.points 2)]
  rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (firstYffWeightSum_pos T).ne']
  rintro ⟨k, hkne, hk1, _, _⟩
  exact mul_ne_zero hkne hu hk1.symm

private theorem not_areBaryParallel_lineAY1_lineBY2 (T : Affine.Triangle ℝ P) :
    ¬ AreBaryParallel (lineAY1Triple T).1 (lineAY1Triple T).2.1 (lineAY1Triple T).2.2
      (lineBY2Triple T).1 (lineBY2Triple T).2.1 (lineBY2Triple T).2.2 := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have habu : 0 < sideA T + sideB T - yffParam T := by linarith
  rw [areBaryParallel_iff, lineAY1Triple, lineBY2Triple, firstYffTriple, secondYffTriple,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  suffices h :
      yffParam T * (sideA T - yffParam T) * (sideB T - yffParam T) *
        (sideA T + sideB T - yffParam T) ≠ 0 by
    convert h using 2
    ring
  positivity

private theorem not_areBaryParallel_lineAY2_lineCY1 (T : Affine.Triangle ℝ P) :
    ¬ AreBaryParallel (lineAY2Triple T).1 (lineAY2Triple T).2.1 (lineAY2Triple T).2.2
      (lineCY1Triple T).1 (lineCY1Triple T).2.1 (lineCY1Triple T).2.2 := by
  have ha := sideA_pos T
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  rw [areBaryParallel_iff, lineAY2Triple, lineCY1Triple, secondYffTriple, firstYffTriple,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  suffices h :
      -(yffParam T * (sideA T * (sideA T - yffParam T) * (sideB T - yffParam T) +
        yffParam T ^ 3)) ≠ 0 by
    convert h using 2
    ring
  have hpos : 0 < yffParam T * (sideA T * (sideA T - yffParam T) * (sideB T - yffParam T) +
      yffParam T ^ 3) := by positivity
  linarith

private theorem concurrent_of_baryCross_baryDet3_eq_zero (T : Affine.Triangle ℝ P)
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℝ × ℝ × ℝ}
    (hsp₁ : p₁.1 + p₁.2.1 + p₁.2.2 ≠ 0) (hsq₁ : q₁.1 + q₁.2.1 + q₁.2.2 ≠ 0)
    (hsp₂ : p₂.1 + p₂.2.1 + p₂.2.2 ≠ 0) (hsq₂ : q₂.1 + q₂.2.1 + q₂.2.2 ≠ 0)
    (hsp₃ : p₃.1 + p₃.2.1 + p₃.2.2 ≠ 0) (hsq₃ : q₃.1 + q₃.2.1 + q₃.2.2 ≠ 0)
    (hne₁ : baryPoint (T.points 0) (T.points 1) (T.points 2) p₁.1 p₁.2.1 p₁.2.2 ≠
      baryPoint (T.points 0) (T.points 1) (T.points 2) q₁.1 q₁.2.1 q₁.2.2)
    (hne₂ : baryPoint (T.points 0) (T.points 1) (T.points 2) p₂.1 p₂.2.1 p₂.2.2 ≠
      baryPoint (T.points 0) (T.points 1) (T.points 2) q₂.1 q₂.2.1 q₂.2.2)
    (hne₃ : baryPoint (T.points 0) (T.points 1) (T.points 2) p₃.1 p₃.2.1 p₃.2.2 ≠
      baryPoint (T.points 0) (T.points 1) (T.points 2) q₃.1 q₃.2.1 q₃.2.2)
    (hnpar₁₂ : ¬ AreBaryParallel (baryCross p₁ q₁).1 (baryCross p₁ q₁).2.1 (baryCross p₁ q₁).2.2
      (baryCross p₂ q₂).1 (baryCross p₂ q₂).2.1 (baryCross p₂ q₂).2.2)
    (hdet : baryDet3 (baryCross p₁ q₁).1 (baryCross p₁ q₁).2.1 (baryCross p₁ q₁).2.2
      (baryCross p₂ q₂).1 (baryCross p₂ q₂).2.1 (baryCross p₂ q₂).2.2
      (baryCross p₃ q₃).1 (baryCross p₃ q₃).2.1 (baryCross p₃ q₃).2.2 = 0) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, baryPoint (T.points 0) (T.points 1) (T.points 2) p₁.1 p₁.2.1 p₁.2.2,
        baryPoint (T.points 0) (T.points 1) (T.points 2) q₁.1 q₁.2.1 q₁.2.2] ∧
      P₀ ∈ line[ℝ, baryPoint (T.points 0) (T.points 1) (T.points 2) p₂.1 p₂.2.1 p₂.2.2,
        baryPoint (T.points 0) (T.points 1) (T.points 2) q₂.1 q₂.2.1 q₂.2.2] ∧
      P₀ ∈ line[ℝ, baryPoint (T.points 0) (T.points 1) (T.points 2) p₃.1 p₃.2.1 p₃.2.2,
        baryPoint (T.points 0) (T.points 1) (T.points 2) q₃.1 q₃.2.1 q₃.2.2] := by
  have hind := triangle_affineIndependent T
  have hnd₁ := isBaryNonDegenerate_baryCross_of_baryPoint_ne hind hsp₁ hsq₁ hne₁
  have hnd₂ := isBaryNonDegenerate_baryCross_of_baryPoint_ne hind hsp₂ hsq₂ hne₂
  have hnd₃ := isBaryNonDegenerate_baryCross_of_baryPoint_ne hind hsp₃ hsq₃ hne₃
  rw [← baryLine_baryCross_eq_line hind hsp₁ hsq₁ hne₁,
    ← baryLine_baryCross_eq_line hind hsp₂ hsq₂ hne₂,
    ← baryLine_baryCross_eq_line hind hsp₃ hsq₃ hne₃]
  exact (existsUnique_mem_baryLine_triple_iff hind hnd₁ hnd₂ hnd₃).mpr
    ⟨hdet, fun ⟨hpar₁₂, _⟩ ↦ hnpar₁₂ ((baryLine_parallel_iff hind hnd₁ hnd₂).mp hpar₁₂)⟩

end SchifflerAndCoordinateTriples

section Theorem21AndTheorem22

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem lineX8X20Triple_rightAngleB (T : Affine.Triangle ℝ P)
    (hpyth : sideA T ^ 2 + sideC T ^ 2 = sideB T ^ 2) :
    baryCross (nagelTriple T) (deLongchampsTriple T) =
      (-8 * sideA T ^ 3 * sideC T ^ 2,
       -8 * sideA T ^ 2 * sideC T ^ 2 * (sideA T - sideC T),
       8 * sideA T ^ 2 * sideC T ^ 3) := by
  have h0 : sideA T ^ 2 + sideC T ^ 2 - sideB T ^ 2 = 0 := by linarith
  rw [nagelTriple, deLongchampsTriple, baryCross_def]
  ext <;> dsimp
  · linear_combination
      (-2 * sideA T ^ 2 * sideC T + 4 * sideA T * sideC T ^ 2 + 2 * sideB T ^ 3 +
        sideB T ^ 2 * (4 * sideA T - 2 * sideC T) +
        sideB T * (2 * sideA T ^ 2 - 2 * sideC T ^ 2) + 2 * sideC T ^ 3) * h0
  · linear_combination
      (2 * sideA T ^ 3 - 2 * sideA T ^ 2 * sideC T + 2 * sideA T * sideC T ^ 2 +
        sideB T ^ 2 * (2 * sideA T - 2 * sideC T) +
        sideB T * (4 * sideA T ^ 2 - 4 * sideC T ^ 2) - 2 * sideC T ^ 3) * h0
  · linear_combination
      (-2 * sideA T ^ 3 - 4 * sideA T ^ 2 * sideC T + 2 * sideA T * sideC T ^ 2 -
        2 * sideB T ^ 3 + sideB T ^ 2 * (2 * sideA T - 4 * sideC T) +
        sideB T * (2 * sideA T ^ 2 - 2 * sideC T ^ 2)) * h0

/-- Theorem 2.1, determinant form: in a right triangle $ABC$ with right angle
at $B$, the $3 \times 3$ concurrence determinant of the lines $A Y_2$, $C Y_1$, and $X_8 X_{20}$
vanishes. -/
theorem rightTriangle_AY2_CY1_X8X20_baryDet3 (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    let L₁ := lineAY2Triple T
    let L₂ := lineCY1Triple T
    let L₃ := baryCross (nagelTriple T) (deLongchampsTriple T)
    baryDet3 L₁.1 L₁.2.1 L₁.2.2 L₂.1 L₂.2.1 L₂.2.2 L₃.1 L₃.2.1 L₃.2.2 = 0 := by
  have hpyth := (rightAngleB_iff_sq_add_sq_eq_sq T).mp hB
  have hcub := yffParam_cubed T
  dsimp only
  rw [lineX8X20Triple_rightAngleB T hpyth, lineAY2Triple, lineCY1Triple,
    secondYffTriple, firstYffTriple, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  linear_combination 8 * sideA T ^ 3 * sideC T ^ 2 * yffParam T * hcub

/-- Theorem 2.1, unique concurrence form: in a right triangle $ABC$ with
right angle at $B$, the lines $A Y_2$, $C Y_1$, and $X_8 X_{20}$ concur at a unique point. -/
theorem rightTriangle_AY2_CY1_X8X20_existsUnique (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 2, firstYffPoint T] ∧
        P₀ ∈ line[ℝ, nagelCenter T, deLongchampsCenter T] := by
  have hind := triangle_affineIndependent T
  have hpyth := (rightAngleB_iff_sq_add_sq_eq_sq T).mp hB
  have ha := sideA_pos T
  have hc := sideC_pos T
  have hX8X20_ne : nagelCenter T ≠ deLongchampsCenter T := by
    rw [nagelCenter_def, deLongchampsCenter_eq_baryPoint]
    intro heq
    rcases (baryPoint_eq_baryPoint_iff hind
      (nagelTriple_sum_ne_zero T) (deLongchampsTriple_sum_ne_zero T)).mp heq with
      ⟨k, _, _, hk2, hk3⟩
    have hc1 : (baryCross (nagelTriple T) (deLongchampsTriple T)).1 = 0 := by
      rw [baryCross_fst]
      linear_combination (deLongchampsTriple T).2.2 * hk2 - (deLongchampsTriple T).2.1 * hk3
    rw [lineX8X20Triple_rightAngleB T hpyth] at hc1
    have hneg : -8 * sideA T ^ 3 * sideC T ^ 2 < 0 := by
      have hpos : 0 < 8 * sideA T ^ 3 * sideC T ^ 2 := by positivity
      linarith
    linarith
  have hres := concurrent_of_baryCross_baryDet3_eq_zero T
    (p₁ := (1, 0, 0)) (q₁ := secondYffTriple T)
    (p₂ := (0, 0, 1)) (q₂ := firstYffTriple T)
    (p₃ := nagelTriple T) (q₃ := deLongchampsTriple T)
    (by norm_num) (secondYffWeightSum_pos T).ne'
    (by norm_num) (firstYffWeightSum_pos T).ne'
    (nagelTriple_sum_ne_zero T) (deLongchampsTriple_sum_ne_zero T)
    (by
      rw [baryPoint_one_zero_zero, secondYffTriple, ← secondYffPoint_def]
      exact pointA_ne_secondYffPoint T)
    (by
      rw [baryPoint_zero_zero_one, firstYffTriple, ← firstYffPoint_def]
      exact pointC_ne_firstYffPoint T)
    (by
      rw [nagelTriple, deLongchampsTriple, ← nagelCenter_def, ← deLongchampsCenter_eq_baryPoint]
      exact hX8X20_ne)
    (not_areBaryParallel_lineAY2_lineCY1 T)
    (rightTriangle_AY2_CY1_X8X20_baryDet3 T hB)
  rw [baryPoint_one_zero_zero, baryPoint_zero_zero_one, firstYffTriple, secondYffTriple,
    nagelTriple, deLongchampsTriple, ← firstYffPoint_def, ← secondYffPoint_def,
    ← nagelCenter_def, ← deLongchampsCenter_eq_baryPoint] at hres
  exact hres

/-- Theorem 2.1: in a right triangle $ABC$ with right angle at $B$, the
lines $A Y_2$, $C Y_1$, and $X_8 X_{20}$ concur. -/
theorem rightTriangle_AY2_CY1_X8X20_concurrent (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    ∃ P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 2, firstYffPoint T] ∧
        P₀ ∈ line[ℝ, nagelCenter T, deLongchampsCenter T] :=
  (rightTriangle_AY2_CY1_X8X20_existsUnique T hB).exists

/-- Theorem 2.2 (`30-60-90-X8X21`), determinant form: in a right triangle $ABC$ with right angle
at $B$ and $\angle ACB = \pi / 6$, the $3 \times 3$ concurrence determinant of the lines $A Y_1$,
$B Y_2$, and $X_8 X_{21}$ vanishes. -/
theorem thirtySixtyNinety_AY1_BY2_X8X21_baryDet3 (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 6) :
    let L₁ := lineAY1Triple T
    let L₂ := lineBY2Triple T
    let L₃ := baryCross (nagelTriple T) (schifflerTriple T)
    baryDet3 L₁.1 L₁.2.1 L₁.2.2 L₂.1 L₂.2.1 L₂.2.2 L₃.1 L₃.2.1 L₃.2.2 = 0 := by
  obtain ⟨_, ha_eq, hb_eq⟩ := thirtySixtyNinety_sides T hB hC
  have ha2 : sideA T ^ 2 - 3 * sideC T ^ 2 = 0 := by
    have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : sideA T ^ 2 = (sideC T * Real.sqrt 3) ^ 2 := congrArg (· ^ 2) ha_eq
    linear_combination h1 + sideC T ^ 2 * hsqrt3
  have hb2 : sideB T - 2 * sideC T = 0 := sub_eq_zero.mpr hb_eq
  dsimp only
  rw [lineAY1Triple, lineBY2Triple, firstYffTriple, secondYffTriple, nagelTriple, schifflerTriple,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  linear_combination
    yffParam T * (yffParam T - sideA T) * (sideA T - sideB T) * (yffParam T - sideB T) *
      (sideA T + sideB T + sideC T) * (2 * yffParam T - sideA T - sideB T + sideC T) *
      ((-sideA T * sideC T + sideB T ^ 2 + sideB T * sideC T + sideC T ^ 2) * hb2 +
        (sideA T - sideC T) * ha2)

/-- Theorem 2.2 (`30-60-90-X8X21`), unique concurrence form: in a right triangle $ABC$ with right
angle at $B$ and $\angle ACB = \pi / 6$, the lines $A Y_1$, $B Y_2$, and $X_8 X_{21}$ concur at
a unique point. -/
theorem thirtySixtyNinety_AY1_BY2_X8X21_existsUnique (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 6) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, firstYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, nagelCenter T, schifflerCenter T] := by
  have hind := triangle_affineIndependent T
  obtain ⟨_, ha_eq, hb_eq⟩ := thirtySixtyNinety_sides T hB hC
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hsc := sideA_add_sideB_sub_sideC_pos T
  have ha2 : sideA T ^ 2 - 3 * sideC T ^ 2 = 0 := by
    have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : sideA T ^ 2 = (sideC T * Real.sqrt 3) ^ 2 := congrArg (· ^ 2) ha_eq
    linear_combination h1 + sideC T ^ 2 * hsqrt3
  have hb2 : sideB T - 2 * sideC T = 0 := sub_eq_zero.mpr hb_eq
  have hX8X21_ne : nagelCenter T ≠ schifflerCenter T := by
    rw [nagelCenter_def, schifflerCenter_def]
    intro heq
    rcases (baryPoint_eq_baryPoint_iff hind
      (nagelTriple_sum_ne_zero T) (schifflerTriple_sum_ne_zero T)).mp heq with
      ⟨k, _, hk1, hk2, hk3⟩
    dsimp [nagelTriple, schifflerTriple] at hk1 hk2 hk3
    have hc1 : (baryCross (nagelTriple T) (schifflerTriple T)).1 = 0 := by
      rw [nagelTriple, schifflerTriple, baryCross_fst]; dsimp
      linear_combination
        (sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T)) *
          hk2 -
        (sideB T * (sideA T + sideB T) * (sideB T + sideC T) * (sideC T + sideA T - sideB T)) *
          hk3
    have hc2 : (baryCross (nagelTriple T) (schifflerTriple T)).2.1 = 0 := by
      rw [nagelTriple, schifflerTriple, baryCross_snd_fst]; dsimp
      linear_combination
        (sideA T * (sideC T + sideA T) * (sideA T + sideB T) * (sideB T + sideC T - sideA T)) *
          hk3 -
        (sideC T * (sideB T + sideC T) * (sideC T + sideA T) * (sideA T + sideB T - sideC T)) *
          hk1
    have h12 :
        (baryCross (nagelTriple T) (schifflerTriple T)).1 -
          (baryCross (nagelTriple T) (schifflerTriple T)).2.1 =
        (sideA T + sideB T - sideC T) * (sideA T + sideB T + sideC T) *
          (sideA T ^ 3 - sideA T ^ 2 * sideB T - sideA T ^ 2 * sideC T -
            sideA T * sideB T ^ 2 + sideB T ^ 3 - sideB T ^ 2 * sideC T + 2 * sideC T ^ 3) := by
      rw [nagelTriple, schifflerTriple, baryCross_fst, baryCross_snd_fst]; dsimp; ring
    have hfac2 : 0 < sideA T + sideB T + sideC T := by positivity
    have hfac3 :
        sideA T ^ 3 - sideA T ^ 2 * sideB T - sideA T ^ 2 * sideC T -
          sideA T * sideB T ^ 2 + sideB T ^ 3 - sideB T ^ 2 * sideC T + 2 * sideC T ^ 3 < 0 := by
      have hrel :
          sideA T ^ 3 - sideA T ^ 2 * sideB T - sideA T ^ 2 * sideC T -
            sideA T * sideB T ^ 2 + sideB T ^ 3 - sideB T ^ 2 * sideC T + 2 * sideC T ^ 3 =
          -sideA T * sideC T ^ 2 - 3 * sideC T ^ 3 := by
        linear_combination
          (-sideA T ^ 2 - sideA T * sideB T - 2 * sideA T * sideC T +
            sideB T ^ 2 + sideB T * sideC T + 2 * sideC T ^ 2) * hb2 +
          (sideA T - 3 * sideC T) * ha2
      have hpos : 0 < sideA T * sideC T ^ 2 + 3 * sideC T ^ 3 := by positivity
      linarith
    have hmul_ne :
        (sideA T + sideB T - sideC T) * (sideA T + sideB T + sideC T) *
          (sideA T ^ 3 - sideA T ^ 2 * sideB T - sideA T ^ 2 * sideC T -
            sideA T * sideB T ^ 2 + sideB T ^ 3 - sideB T ^ 2 * sideC T + 2 * sideC T ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsc.ne' hfac2.ne') hfac3.ne
    exact hmul_ne (by linarith [h12, hc1, hc2])
  have hres := concurrent_of_baryCross_baryDet3_eq_zero T
    (p₁ := (1, 0, 0)) (q₁ := firstYffTriple T)
    (p₂ := (0, 1, 0)) (q₂ := secondYffTriple T)
    (p₃ := nagelTriple T) (q₃ := schifflerTriple T)
    (by norm_num) (firstYffWeightSum_pos T).ne'
    (by norm_num) (secondYffWeightSum_pos T).ne'
    (nagelTriple_sum_ne_zero T) (schifflerTriple_sum_ne_zero T)
    (by
      rw [baryPoint_one_zero_zero, firstYffTriple, ← firstYffPoint_def]
      exact pointA_ne_firstYffPoint T)
    (by
      rw [baryPoint_zero_one_zero, secondYffTriple, ← secondYffPoint_def]
      exact pointB_ne_secondYffPoint T)
    (by
      rw [nagelTriple, schifflerTriple, ← nagelCenter_def, ← schifflerCenter_def]
      exact hX8X21_ne)
    (not_areBaryParallel_lineAY1_lineBY2 T)
    (thirtySixtyNinety_AY1_BY2_X8X21_baryDet3 T hB hC)
  rw [baryPoint_one_zero_zero, baryPoint_zero_one_zero, firstYffTriple, secondYffTriple,
    nagelTriple, schifflerTriple, ← firstYffPoint_def, ← secondYffPoint_def,
    ← nagelCenter_def, ← schifflerCenter_def] at hres
  exact hres

/-- Theorem 2.2 (`30-60-90-X8X21`): in a right triangle $ABC$ with right angle at $B$ and
$\angle ACB = \pi / 6$, the lines $A Y_1$, $B Y_2$, and $X_8 X_{21}$ concur. -/
theorem thirtySixtyNinety_AY1_BY2_X8X21_concurrent (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 6) :
    ∃ P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, firstYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, nagelCenter T, schifflerCenter T] :=
  (thirtySixtyNinety_AY1_BY2_X8X21_existsUnique T hB hC).exists

end Theorem21AndTheorem22

section Theorem24AndTheorem31

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Theorem 2.4 (`BX8`), step 1: the infinite point on line $B X_8$ has homogeneous barycentric
coordinates $(b + c - a, -2b, a + b - c)$. -/
theorem rightTriangle_BX8_infiniteTriple (T : Affine.Triangle ℝ P) :
    let L := baryCross (0, 1, 0) (nagelTriple T)
    baryInfiniteTriple L.1 L.2.1 L.2.2 =
      (sideB T + sideC T - sideA T, -2 * sideB T, sideA T + sideB T - sideC T) := by
  dsimp only
  rw [nagelTriple, baryInfiniteTriple_def, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]
  ext <;> dsimp <;> ring

/-- Theorem 2.4 (`BX8`), step 2a: in a right triangle $ABC$ with right angle at $B$, the
circumcenter $X_3$ is the midpoint of hypotenuse $AC$ with homogeneous barycentric coordinates
$(1 : 0 : 1)$. -/
theorem rightTriangle_circumcenterCenter_eq_baryPoint (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    circumcenterCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 1 := by
  have hpyth := (rightAngleB_iff_sq_add_sq_eq_sq T).mp hB
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  have ha := sideA_pos T
  have hc := sideC_pos T
  have hk : sideA T ^ 2 * sideC T ^ 2 ≠ 0 := by positivity
  rw [circumcenterCenter_eq_baryPoint,
    ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) (inv_ne_zero hk)]
  congr 1
  · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_one]
    linear_combination (1 / 2 : ℝ) * sideA T ^ 2 * (h2SA - hpyth)
  · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_zero]
    linear_combination (1 / 2 : ℝ) * sideB T ^ 2 * (h2SB + hpyth)
  · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_one]
    linear_combination (1 / 2 : ℝ) * sideC T ^ 2 * (h2SC - hpyth)

/-- Theorem 2.4 (`BX8`), step 2b: in a right triangle $ABC$ with right angle at $B$, the line
$X_1 X_3$ has the same infinite point $(b + c - a, -2b, a + b - c)$ as $B X_8$. -/
theorem rightTriangle_X1X3_infiniteTriple (T : Affine.Triangle ℝ P) :
    let L := baryCross (sideA T, sideB T, sideC T) (1, 0, 1)
    baryInfiniteTriple L.1 L.2.1 L.2.2 =
      (sideB T + sideC T - sideA T, -2 * sideB T, sideA T + sideB T - sideC T) := by
  dsimp only
  rw [baryInfiniteTriple_def, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]
  ext <;> dsimp <;> ring

/-- Theorem 2.4 (`BX8`), step 3: in a right triangle $ABC$ with right angle at $B$,
$B -_{\mathrm{v}} X_8 = (-2) \bullet (X_3 -_{\mathrm{v}} X_1)$. -/
theorem rightTriangle_B_vsub_nagelCenter (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    T.points 1 -ᵥ nagelCenter T = (-2 : ℝ) • (circumcenterCenter T -ᵥ incenterCenter T) := by
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have habc : sideA T + sideB T + sideC T ≠ 0 := by positivity
  have hsum8 : (sideB T + sideC T - sideA T) + (sideC T + sideA T - sideB T) +
      (sideA T + sideB T - sideC T) = sideA T + sideB T + sideC T := by ring
  rw [nagelCenter_def, rightTriangle_circumcenterCenter_eq_baryPoint T hB,
    incenterCenter_eq_baryPoint]
  nth_rw 1 [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
  rw [baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) (by norm_num)
      (by rw [hsum8]; exact habc),
    baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) (by norm_num) habc,
    hsum8]
  have hc1 :
      (0 + 1 + 0)⁻¹ * 0 - (sideA T + sideB T + sideC T)⁻¹ * (sideB T + sideC T - sideA T) =
        (-2 : ℝ) * ((1 + 0 + 1)⁻¹ * 1 - (sideA T + sideB T + sideC T)⁻¹ * sideA T) := by
    field_simp [habc]; ring
  have hc2 :
      (0 + 1 + 0)⁻¹ * 1 - (sideA T + sideB T + sideC T)⁻¹ * (sideC T + sideA T - sideB T) =
        (-2 : ℝ) * ((1 + 0 + 1)⁻¹ * 0 - (sideA T + sideB T + sideC T)⁻¹ * sideB T) := by
    field_simp [habc]; ring
  rw [smul_add, smul_smul, smul_smul, hc1, hc2]

/-- Theorem 2.4 (`BX8`), step 4: in a right triangle $ABC$ with right angle at $B$, lines $B X_8$
and $X_1 X_3$ have the same direction subspace (are parallel). -/
theorem rightTriangle_BX8_parallel_X1X3 (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    (affineSpan ℝ ({T.points 1, nagelCenter T} : Set P)).direction =
      (affineSpan ℝ ({incenterCenter T, circumcenterCenter T} : Set P)).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    rightTriangle_B_vsub_nagelCenter T hB,
    ← neg_vsub_eq_vsub_rev (circumcenterCenter T) (incenterCenter T),
    ← neg_one_smul ℝ (circumcenterCenter T -ᵥ incenterCenter T),
    Submodule.span_singleton_smul_eq (IsUnit.mk0 (-2 : ℝ) (by norm_num)),
    Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 : ℝ) (by norm_num))]

/-- Theorem 2.4 (`BX8`): in a right triangle $ABC$ with right angle at $B$,
$B X_8 \perp Y_1 Y_2$. -/
theorem rightTriangle_BX8_perp_yffLine (T : Affine.Triangle ℝ P)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    (affineSpan ℝ ({T.points 1, nagelCenter T} : Set P)).direction ⟂
      (affineSpan ℝ ({firstYffPoint T, secondYffPoint T} : Set P)).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
  intro w hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨s, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real,
    ← neg_vsub_eq_vsub_rev (secondYffPoint T) (firstYffPoint T),
    inner_neg_left, rightTriangle_B_vsub_nagelCenter T hB,
    inner_smul_right,
    inner_yffLine_incenter_circumcenter, mul_zero, neg_zero, mul_zero]

/-- Theorem 3.1 (`60X8`), determinant form: in a triangle $ABC$ with $\angle ACB = \pi / 3$,
the $3 \times 3$ concurrence determinant of the lines $A Y_1$, $B Y_2$, and $X_3 X_8$ vanishes. -/
theorem sixtyDegreeC_AY1_BY2_X3X8_baryDet3 (T : Affine.Triangle ℝ P)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 3) :
    let L₁ := lineAY1Triple T
    let L₂ := lineBY2Triple T
    let L₃ := baryCross (circumcenterTriple T) (nagelTriple T)
    baryDet3 L₁.1 L₁.2.1 L₁.2.2 L₂.1 L₂.2.1 L₂.2.2 L₃.1 L₃.2.1 L₃.2.2 = 0 := by
  have hc_eq := sixtyDegreeC_side_eq T hC
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  have h0 : sideA T ^ 2 - sideA T * sideB T + sideB T ^ 2 - sideC T ^ 2 = 0 := by linarith
  have hSA_sub : innerFactorA (T.points 0) (T.points 1) (T.points 2) =
      (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2) / 2 := by linarith
  have hSB_sub : innerFactorB (T.points 0) (T.points 1) (T.points 2) =
      (sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2) / 2 := by linarith
  have hSC_sub : innerFactorC (T.points 0) (T.points 1) (T.points 2) =
      (sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2) / 2 := by linarith
  dsimp only
  rw [lineAY1Triple, lineBY2Triple, firstYffTriple, secondYffTriple,
    circumcenterTriple, nagelTriple,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  dsimp
  rw [hSA_sub, hSB_sub, hSC_sub]
  linear_combination
    -(1 / 2 : ℝ) * yffParam T * (yffParam T - sideA T) * (sideA T - sideB T) *
      (yffParam T - sideB T) * (sideA T + sideB T - sideC T) * (sideA T + sideB T + sideC T) *
      (2 * yffParam T - sideA T - sideB T + sideC T) * h0

/-- Theorem 3.1 (`60X8`): in a triangle $ABC$ with $\angle ACB = \pi / 3$, the lines $A Y_1$,
$B Y_2$, and $X_3 X_8$ concur. -/
theorem sixtyDegreeC_AY1_BY2_X3X8_concurrent (T : Affine.Triangle ℝ P)
    (hC : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 3) :
    ∃ P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, firstYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, circumcenterCenter T, nagelCenter T] := by
  have hind := triangle_affineIndependent T
  have hc_eq := sixtyDegreeC_side_eq T hC
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  by_cases hab : sideA T = sideB T
  · have hca : sideC T = sideA T := by
      have hsq : sideC T ^ 2 = sideA T ^ 2 := by rw [hc_eq, hab]; ring
      nlinarith
    have hu_eq : 2 * yffParam T = sideA T := by
      have hcub := yffParam_cubed T
      rw [← hab, hca] at hcub
      have hfac :
          (2 * yffParam T - sideA T) *
            ((yffParam T - sideA T / 2) ^ 2 + (3 / 4 : ℝ) * sideA T ^ 2) = 0 := by
        linear_combination hcub
      have hquad : 0 < (yffParam T - sideA T / 2) ^ 2 + (3 / 4 : ℝ) * sideA T ^ 2 := by
        have : 0 ≤ (yffParam T - sideA T / 2) ^ 2 := sq_nonneg _
        positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hquad.ne')
    have hX3 : circumcenterCenter T = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1 := by
      have h2SA := two_mul_innerFactorA_sides T
      have h2SB := two_mul_innerFactorB_sides T
      have h2SC := two_mul_innerFactorC_sides T
      rw [← hab, hca] at h2SA h2SB h2SC
      have hk : (1 / 2 : ℝ) * sideA T ^ 4 ≠ 0 := by positivity
      rw [circumcenterCenter_eq_baryPoint, ← hab, hca,
        ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) (inv_ne_zero hk)]
      congr 1
      · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_one]
        linear_combination (1 / 2 : ℝ) * sideA T ^ 2 * h2SA
      · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_one]
        linear_combination (1 / 2 : ℝ) * sideA T ^ 2 * h2SB
      · rw [inv_mul_eq_iff_eq_mul₀ hk, mul_one]
        linear_combination (1 / 2 : ℝ) * sideA T ^ 2 * h2SC
    have hY1 : firstYffPoint T = baryPoint (T.points 0) (T.points 1) (T.points 2)
        (yffParam T ^ 2) ((sideA T - yffParam T) ^ 2) (yffParam T * (sideA T - yffParam T)) := by
      rw [firstYffPoint_def, ← hab]; ring_nf
    have hY2 : secondYffPoint T = baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((sideA T - yffParam T) ^ 2) (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) := by
      rw [secondYffPoint_def, ← hab]; ring_nf
    have hu := yffParam_pos T
    have hau := sideA_sub_yffParam_pos T
    refine ⟨circumcenterCenter T, ?_, ?_, left_mem_affineSpan_pair ℝ _ _⟩
    · rw [hX3, hY1]
      nth_rw 1 [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
      have hc1 : baryCross (1, 0, 0) (yffParam T ^ 2, (sideA T - yffParam T) ^ 2,
          yffParam T * (sideA T - yffParam T)) =
          (0, -(yffParam T * (sideA T - yffParam T)), (sideA T - yffParam T) ^ 2) := by
        rw [baryCross_def]; ext <;> dsimp <;> ring
      have hne1 : baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T ^ 2)
            ((sideA T - yffParam T) ^ 2) (yffParam T * (sideA T - yffParam T)) := by
        rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by positivity)]
        rintro ⟨k, hkne, _, hk2, _⟩
        exact mul_ne_zero hkne (pow_ne_zero 2 hau.ne') hk2.symm
      rw [← baryLine_baryCross_eq_line hind (by norm_num) (by positivity) hne1, hc1,
        baryPoint_mem_baryLine_iff hind (by norm_num)]
      linear_combination -(sideA T - yffParam T) * hu_eq
    · rw [hX3, hY2]
      nth_rw 1 [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
      have hc2 : baryCross (0, 1, 0) ((sideA T - yffParam T) ^ 2, yffParam T ^ 2,
          yffParam T * (sideA T - yffParam T)) =
          (yffParam T * (sideA T - yffParam T), 0, -((sideA T - yffParam T) ^ 2)) := by
        rw [baryCross_def]; ext <;> dsimp <;> ring
      have hne2 : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) ((sideA T - yffParam T) ^ 2)
            (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) := by
        rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by positivity)]
        rintro ⟨k, hkne, hk1, _, _⟩
        exact mul_ne_zero hkne (pow_ne_zero 2 hau.ne') hk1.symm
      rw [← baryLine_baryCross_eq_line hind (by norm_num) (by positivity) hne2, hc2,
        baryPoint_mem_baryLine_iff hind (by norm_num)]
      linear_combination (sideA T - yffParam T) * hu_eq
  · have h2SA := two_mul_innerFactorA_sides T
    have h2SB := two_mul_innerFactorB_sides T
    have h2SC := two_mul_innerFactorC_sides T
    have hX3X8_ne : circumcenterCenter T ≠ nagelCenter T := by
      rw [circumcenterCenter_eq_baryPoint, nagelCenter_def]
      intro heq
      rcases (baryPoint_eq_baryPoint_iff hind
        (circumcenterTriple_sum_ne_zero T) (nagelTriple_sum_ne_zero T)).mp heq with
        ⟨k, _, hk1, hk2, hk3⟩
      dsimp [circumcenterTriple, nagelTriple] at hk1 hk2 hk3
      have hc1 : (baryCross (circumcenterTriple T) (nagelTriple T)).1 = 0 := by
        rw [circumcenterTriple, nagelTriple, baryCross_fst]; dsimp
        linear_combination (sideA T + sideB T - sideC T) * hk2 -
          (sideC T + sideA T - sideB T) * hk3
      have hc2 : (baryCross (circumcenterTriple T) (nagelTriple T)).2.1 = 0 := by
        rw [circumcenterTriple, nagelTriple, baryCross_snd_fst]; dsimp
        linear_combination (sideB T + sideC T - sideA T) * hk3 -
          (sideA T + sideB T - sideC T) * hk1
      have hsum12 :
          (baryCross (circumcenterTriple T) (nagelTriple T)).1 +
            (baryCross (circumcenterTriple T) (nagelTriple T)).2.1 =
          (1 / 2 : ℝ) * (sideA T - sideB T) * (sideA T + sideB T - 2 * sideC T) *
            (sideA T + sideB T + sideC T) * (sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2) := by
        rw [circumcenterTriple, nagelTriple, baryCross_fst, baryCross_snd_fst]; dsimp
        linear_combination
          -(1 / 2 : ℝ) * sideA T ^ 2 * (sideA T + sideB T - sideC T) * h2SA +
          (1 / 2 : ℝ) * sideB T ^ 2 * (sideA T + sideB T - sideC T) * h2SB +
          sideC T ^ 2 * (sideB T - sideA T) * h2SC
      have hpos1 : sideA T + sideB T + sideC T ≠ 0 := by positivity
      have hpos2 : sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 ≠ 0 := by
        have hab_pos : 0 < sideA T * sideB T := by positivity
        linarith
      have hne3 : sideA T + sideB T - 2 * sideC T ≠ 0 := by
        intro h2c
        have hsq : (sideA T + sideB T) ^ 2 = 4 * sideC T ^ 2 := by
          linear_combination (sideA T + sideB T + 2 * sideC T) * h2c
        have h3 : 3 * (sideA T - sideB T) ^ 2 = 0 := by
          linear_combination -hsq - 4 * hc_eq
        have hab0 : (sideA T - sideB T) ^ 2 = 0 := by linarith
        exact hab (sub_eq_zero.mp (sq_eq_zero_iff.mp hab0))
      have hmul_ne :
          (1 / 2 : ℝ) * (sideA T - sideB T) * (sideA T + sideB T - 2 * sideC T) *
            (sideA T + sideB T + sideC T) * (sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab)) hne3) hpos1) hpos2
      exact hmul_ne (by linarith [hsum12, hc1, hc2])
    have hres := concurrent_of_baryCross_baryDet3_eq_zero T
      (p₁ := (1, 0, 0)) (q₁ := firstYffTriple T)
      (p₂ := (0, 1, 0)) (q₂ := secondYffTriple T)
      (p₃ := circumcenterTriple T) (q₃ := nagelTriple T)
      (by norm_num) (firstYffWeightSum_pos T).ne'
      (by norm_num) (secondYffWeightSum_pos T).ne'
      (circumcenterTriple_sum_ne_zero T) (nagelTriple_sum_ne_zero T)
      (by
        rw [baryPoint_one_zero_zero, firstYffTriple, ← firstYffPoint_def]
        exact pointA_ne_firstYffPoint T)
      (by
        rw [baryPoint_zero_one_zero, secondYffTriple, ← secondYffPoint_def]
        exact pointB_ne_secondYffPoint T)
      (by
        rw [circumcenterTriple, nagelTriple, ← circumcenterCenter_eq_baryPoint, ← nagelCenter_def]
        exact hX3X8_ne)
      (not_areBaryParallel_lineAY1_lineBY2 T)
      (sixtyDegreeC_AY1_BY2_X3X8_baryDet3 T hC)
    rw [baryPoint_one_zero_zero, baryPoint_zero_one_zero, firstYffTriple, secondYffTriple,
      circumcenterTriple, nagelTriple, ← firstYffPoint_def, ← secondYffPoint_def,
      ← circumcenterCenter_eq_baryPoint, ← nagelCenter_def] at hres
    exact hres.exists

end Theorem24AndTheorem31

end Papers.arxiv_2601_17881
