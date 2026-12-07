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
# AP, Double-Angle, Isosceles, and Special Triangle Properties (Sections 6–8, 10)

Formalization of Sections 6, 7, 8, and 10 of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), proving under
standard Lean axioms:

* **Section 6 (AP Triangles)**:
  - Theorem 6.1: `apTriangle_incenterLine_parallel_yffLine` and
    `apTriangle_incenterLine_parallel`
    ($A X_1 \parallel Y_1 Y_2$ when $2a = b + c$ and $Y_1 \ne Y_2$).
* **Section 7 (Double-Angle Triangles)**:
  - Lemma 7.1: `doubleAngle_side_sq` ($a^2 = b(b + c)$ when
    $\angle A = 2 \angle B$).
  - Theorem 7.2: `doubleAngle_cevians_existsUnique` and
    `doubleAngle_cevians_concurrent` (unique concurrence of $B Y_2$, $C X_2$, and $A Y_2'$).
* **Section 8 (Isosceles Triangles)**:
  - Barycentric subtriangle constructors `barySubTriangleA`, `barySubTriangleB`,
    `barySubTriangleC` with area ratios `triangleArea_barySubTriangleA/B/C`.
  - Yff subtriangles `yff1SubTriangleA/B/C` ($\triangle BCY_1, \triangle CAY_1, \triangle ABY_1$)
    and `yff2SubTriangleA/B/C` ($\triangle BCY_2, \triangle CAY_2, \triangle ABY_2$) with area
    formulas `triangleArea_yff1SubTriangleA/B/C` and `triangleArea_yff2SubTriangleA/B/C`.
  - Theorem 8.1: `firstYffPoint_area_geomMean_iff_isosceles` and
    `secondYffPoint_area_geomMean_iff_isosceles` ($K_b K_c = K_a^2 \iff AB = AC$).
* **Section 10 (Special Triangles)**:
  - Theorem 10.1: `nagelCenter_mem_line_B_firstYff_iff`.
  - Theorem 10.2: `gergonneCenter_mem_line_C_firstYff_iff`.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 6, Theorem 6.1: `apTriangle_incenterLine_parallel_yffLine`,
    `apTriangle_incenterLine_parallel`.
  - Section 7, Lemma 7.1: `doubleAngle_side_sq`.
  - Section 7, Theorem 7.2: `doubleAngle_cevians_existsUnique`,
    `doubleAngle_cevians_concurrent`.
  - Section 8, Theorem 8.1: `barySubTriangleA`, `barySubTriangleB`, `barySubTriangleC`,
    `yff1SubTriangleA`, `yff1SubTriangleB`, `yff1SubTriangleC`, `yff2SubTriangleA`,
    `yff2SubTriangleB`, `yff2SubTriangleC`, `firstYffPoint_area_geomMean_iff_isosceles`,
    `secondYffPoint_area_geomMean_iff_isosceles`.
  - Section 10, Theorems 10.1–10.2:
    `nagelCenter_mem_line_B_firstYff_iff`, `gergonneCenter_mem_line_C_firstYff_iff`.

## Formalization Notes
None.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section SpecialTriangleHelpers

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem mem_line_baryPoint_iff_baryDet3_eq_zero {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  set c := baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)
  rw [← baryLine_baryCross_eq_line h hs₁ hs₂ hne,
    baryPoint_mem_baryLine_iff h hs₃ c.1 c.2.1 c.2.2]
  simp only [c, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  exact ⟨fun h0 ↦ by linear_combination h0, fun h0 ↦ by linear_combination h0⟩

private theorem baryLine_eq_line_of_mem_of_mem {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (hnd : IsBaryNonDegenerate u v w)
    {X Y : P} (hXY : X ≠ Y) (hX : X ∈ baryLine h u v w) (hY : Y ∈ baryLine h u v w) :
    baryLine h u v w = line[ℝ, X, Y] := by
  have : FiniteDimensional ℝ (baryLine h u v w).direction := by
    rw [direction_baryLine h hnd]; infer_instance
  have hdir : line[ℝ, X, Y].direction = (baryLine h u v w).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hX hY))
    rw [finrank_direction_baryLine h hnd, direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hXY.symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ X Y) hX).mpr hdir).symm

private theorem baryPoint_cycle_left (A B C : P) {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    baryPoint B C A y z x = baryPoint A B C x y z := by
  have hyzx : y + z + x ≠ 0 := fun h0 ↦ hxyz (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ C,
    baryPoint_vsub_right B C A C hyzx, baryPoint_vsub_right A B C C hxyz]
  have hinv : (y + z + x)⁻¹ = (x + y + z)⁻¹ := congrArg Inv.inv (by ring)
  simp only [vsub_self, smul_zero, add_zero, hinv]; module

private theorem vertexB_ne_baryPoint (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (hx : x ≠ 0) (hxyz : x + y + z ≠ 0) :
    T.points 1 ≠ baryPoint (T.points 0) (T.points 1) (T.points 2) x y z := fun heq ↦ by
  rcases (baryPoint_eq_baryPoint_iff (triangle_affineIndependent T) (by norm_num) hxyz).mp
    ((baryPoint_zero_one_zero _ _ _).trans heq) with ⟨k, hk, hk1, _, _⟩
  exact mul_ne_zero hk hx hk1.symm

private theorem vertexC_ne_baryPoint (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (hx : x ≠ 0) (hxyz : x + y + z ≠ 0) :
    T.points 2 ≠ baryPoint (T.points 0) (T.points 1) (T.points 2) x y z := fun heq ↦ by
  rcases (baryPoint_eq_baryPoint_iff (triangle_affineIndependent T) (by norm_num) hxyz).mp
    ((baryPoint_zero_zero_one _ _ _).trans heq) with ⟨k, hk, hk1, _, _⟩
  exact mul_ne_zero hk hx hk1.symm

private theorem vertexB_mem_line_baryPoint_iff {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0) (hne : B ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, B, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 1 0 x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  have hB := baryPoint_zero_one_zero A B C
  suffices baryPoint A B C x₃ y₃ z₃ ∈
      line[ℝ, baryPoint A B C 0 1 0, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 1 0 x₂ y₂ z₂ x₃ y₃ z₃ = 0 by rwa [hB] at this
  exact mem_line_baryPoint_iff_baryDet3_eq_zero h (by norm_num) hs₂ hs₃ (by rwa [hB])

private theorem vertexC_mem_line_baryPoint_iff {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0) (hne : C ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, C, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 0 1 x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  have hC := baryPoint_zero_zero_one A B C
  suffices baryPoint A B C x₃ y₃ z₃ ∈
      line[ℝ, baryPoint A B C 0 0 1, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 0 1 x₂ y₂ z₂ x₃ y₃ z₃ = 0 by rwa [hC] at this
  exact mem_line_baryPoint_iff_baryDet3_eq_zero h (by norm_num) hs₂ hs₃ (by rwa [hC])

private noncomputable def cycleTriangle (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 1, T.points 2, T.points 0]
  independent := by
    convert T.independent.comp_embedding ⟨![1, 2, 0], by decide⟩; ext i; fin_cases i <;> rfl

private theorem cycleTriangle_sideA (T : Affine.Triangle ℝ P) :
    sideA (cycleTriangle T) = sideB T := rfl
private theorem cycleTriangle_sideB (T : Affine.Triangle ℝ P) :
    sideB (cycleTriangle T) = sideC T := rfl
private theorem cycleTriangle_sideC (T : Affine.Triangle ℝ P) :
    sideC (cycleTriangle T) = sideA T := rfl

private theorem cycleTriangle_yffParam (T : Affine.Triangle ℝ P) :
    yffParam (cycleTriangle T) = yffParam T := by
  refine yffParam_eq_of_cubed_eq T ?_
  have h := yffParam_cubed (cycleTriangle T)
  rw [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC] at h; linear_combination h

private theorem cycleTriangle_firstYffPoint (T : Affine.Triangle ℝ P) :
    firstYffPoint (cycleTriangle T) = firstYffPoint T := by
  rw [firstYffPoint_eq_baryPoint_rpow, firstYffPoint_eq_baryPoint_rpow,
    cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam]
  have := sideA_sub_yffParam_pos T; have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

private theorem cycleTriangle_secondYffPoint (T : Affine.Triangle ℝ P) :
    secondYffPoint (cycleTriangle T) = secondYffPoint T := by
  rw [secondYffPoint_eq_baryPoint_rpow, secondYffPoint_eq_baryPoint_rpow,
    cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam]
  have := sideA_sub_yffParam_pos T; have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

private lemma triangleArea_cycleTriangle (T : Affine.Triangle ℝ P) :
    triangleArea (cycleTriangle T) = triangleArea T := by
  rw [triangleArea_eq_half_sideC_sideA_sin_B, triangleArea_def,
    cycleTriangle_sideC, cycleTriangle_sideA]; rfl

end SpecialTriangleHelpers

section APTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Theorem 6.1: in an arithmetic-progression triangle with $2a = b + c$ and
$Y_1 \ne Y_2$, the incenter cevian $A X_1$ and the line $Y_1 Y_2$ have equal directions. -/
theorem apTriangle_incenterLine_parallel_yffLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T)
    (hap : 2 * sideA T = sideB T + sideC T) :
    (affineSpan ℝ ({T.points 0, incenterCenter T} : Set P)).direction =
      (affineSpan ℝ ({firstYffPoint T, secondYffPoint T} : Set P)).direction := by
  have ha := sideA_pos T; have hb := sideB_pos T; have hc := sideC_pos T
  have habc : sideA T + sideB T + sideC T ≠ 0 := by positivity
  have hbc_ne : sideB T ≠ sideC T := by
    intro hbc; apply hY
    have hab : sideA T = sideB T := by linarith
    have hcub := yffParam_cubed T; rw [← hbc, ← hab] at hcub
    have ha2u : sideA T = 2 * yffParam T := by
      have hdiff : (sideA T - 2 * yffParam T) *
          (sideA T ^ 2 - sideA T * yffParam T + yffParam T ^ 2) = 0 := by linear_combination -hcub
      have hq : 0 < sideA T ^ 2 - sideA T * yffParam T + yffParam T ^ 2 := by
        nlinarith [sq_nonneg (sideA T - yffParam T)]
      linarith [(mul_eq_zero.mp hdiff).resolve_right hq.ne']
    rw [firstYffPoint_def, secondYffPoint_def, ← hab, ha2u,
      show 2 * yffParam T - yffParam T = yffParam T by ring]; simp only [sq]
  have hIX : incenterCenter T -ᵥ T.points 0 =
      (sideA T + sideB T + sideC T)⁻¹ •
        baryDisp (T.points 0) (T.points 1) (T.points 2)
          (-2 * sideA T) (2 * sideA T - sideC T) := by
    rw [incenterCenter_eq_baryPoint, ← vsub_sub_vsub_cancel_right _ (T.points 0) (T.points 2),
      baryPoint_vsub_right _ _ _ _ habc]; simp only [vsub_self, smul_zero, add_zero, baryDisp_def]
    have hc1 : (sideA T + sideB T + sideC T)⁻¹ * sideA T =
        1 + (sideA T + sideB T + sideC T)⁻¹ * (-2 * sideA T) := by field_simp [habc]; linarith
    have hc2 : (sideA T + sideB T + sideC T)⁻¹ * sideB T =
        (sideA T + sideB T + sideC T)⁻¹ * (2 * sideA T - sideC T) := by
      field_simp [habc]; linarith
    rw [hc1, hc2]; module
  obtain ⟨t, ht⟩ := secondYffPoint_vsub_firstYffPoint_proportional_etc513 T
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    rw [ht0, zero_smul, vsub_eq_zero_iff_eq] at ht; exact hY ht.symm
  have hdisp : baryDisp (T.points 0) (T.points 1) (T.points 2)
        (sideA T * (sideB T - sideC T)) (sideB T * (sideC T - sideA T)) =
      (-(sideA T - sideC T)) •
        baryDisp (T.points 0) (T.points 1) (T.points 2)
          (-2 * sideA T) (2 * sideA T - sideC T) := by
    rw [baryDisp_smul]; congr 1
    · linear_combination -sideA T * hap
    · linear_combination (sideA T - sideC T) * hap
  have hk_ne : t * -(sideA T - sideC T) * (sideA T + sideB T + sideC T) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht_ne (fun h0 ↦ hbc_ne (by linarith))) habc
  have hY_eq : secondYffPoint T -ᵥ firstYffPoint T =
      (t * -(sideA T - sideC T) * (sideA T + sideB T + sideC T)) •
        (incenterCenter T -ᵥ T.points 0) := by
    rw [ht, hdisp, hIX, smul_smul, smul_smul]; congr 1; field_simp [habc]
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
    hY_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hk_ne)]

/-- Theorem 6.1: affine subspace parallelism $A X_1 \parallel Y_1 Y_2$ in an
arithmetic-progression triangle with $2a = b + c$ and $Y_1 \ne Y_2$. -/
theorem apTriangle_incenterLine_parallel (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T)
    (hap : 2 * sideA T = sideB T + sideC T) :
    AffineSubspace.Parallel
      line[ℝ, T.points 0, incenterCenter T] line[ℝ, firstYffPoint T, secondYffPoint T] := by
  have hne₁ : line[ℝ, T.points 0, incenterCenter T] ≠ ⊥ :=
    (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨_, left_mem_affineSpan_pair ℝ _ _⟩
  have hne₂ : line[ℝ, firstYffPoint T, secondYffPoint T] ≠ ⊥ :=
    (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨_, left_mem_affineSpan_pair ℝ _ _⟩
  exact AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr
    ⟨apTriangle_incenterLine_parallel_yffLine T hY hap, iff_of_false hne₁ hne₂⟩

end APTriangles

section DoubleAngleTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Lemma 7.1: in a double-angle triangle with
$\angle A = 2\angle B$, the side lengths satisfy $a^2 = b(b + c)$. -/
theorem doubleAngle_side_sq (T : Affine.Triangle ℝ P)
    (hang : ∠ (T.points 1) (T.points 0) (T.points 2) =
      2 * ∠ (T.points 0) (T.points 1) (T.points 2)) :
    sideA T ^ 2 = sideB T * (sideB T + sideC T) := by
  have hb := sideB_pos T; have hc := sideC_pos T
  have hca := sideB_lt_sideC_add_sideA T; have hab := sideC_lt_sideA_add_sideB T
  set a := sideA T; set b := sideB T; set c := sideC T
  set B := ∠ (T.points 0) (T.points 1) (T.points 2)
  have hcosA : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos (2 * B) := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 1) (T.points 0) (T.points 2)
    rw [dist_comm (T.points 1) (T.points 0), hang] at h
    dsimp [a, b, c, B]; rw [sideA_def, sideB_def, sideC_def]; simp only [sq] at *; linarith
  have hcosB : b ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a * Real.cos B := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 0) (T.points 1) (T.points 2)
    rw [dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)] at h
    dsimp [a, b, c, B]; rw [sideA_def, sideB_def, sideC_def]; simp only [sq] at *; linarith
  have hcos2 : Real.cos (2 * B) = 2 * Real.cos B ^ 2 - 1 := Real.cos_two_mul B
  have hpoly : 4 * c * (b + c) * (a ^ 2 - b * (b + c)) * (a + b - c) * (a - b + c) = 0 := by
    linear_combination 4 * a ^ 2 * c ^ 2 * hcosA - 8 * a ^ 2 * b * c ^ 3 * hcos2 -
      4 * b * c * (2 * c * a * Real.cos B + c ^ 2 + a ^ 2 - b ^ 2) * hcosB
  have h1 : 4 * c * (b + c) ≠ 0 := by positivity
  have h2 : a + b - c ≠ 0 := by dsimp [a, b, c]; linarith
  have h3 : a - b + c ≠ 0 := by dsimp [a, b, c]; linarith
  have h4 := ((mul_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right h3)).resolve_right h2)
  linarith [(mul_eq_zero.mp h4).resolve_left h1]

/-- Theorem 7.2, unique concurrence: in a double-angle triangle with
$\angle A = 2\angle B$, letting $Y_2'$ be the reflection of $Y_2$ across side $BC$, the lines
$B Y_2$, $C X_2$, and $A Y_2'$ concur at a unique point. -/
theorem doubleAngle_cevians_existsUnique (T : Affine.Triangle ℝ P)
    (hang : ∠ (T.points 1) (T.points 0) (T.points 2) =
      2 * ∠ (T.points 0) (T.points 1) (T.points 2)) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 2, centroidCenter T] ∧
        P₀ ∈ line[ℝ, T.points 0, reflectAcrossBC T (secondYffPoint T)] := by
  have hind := triangle_affineIndependent T
  have ha := sideA_pos T; have hb := sideB_pos T; have hc := sideC_pos T
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hs2 := (secondYffWeightSum_pos T).ne'
  have hcub := yffParam_cubed T; have hda := doubleAngle_side_sq T hang
  set a := sideA T; set b := sideB T; set c := sideC T; set u := yffParam T
  set y₁ := a ^ 2 * ((a - u) * (b - u))
  set y₂ := (c ^ 2 - b ^ 2) * ((a - u) * (b - u)) - a ^ 2 * ((a - u) * (b - u) + u ^ 2)
  set y₃ := (b ^ 2 - c ^ 2) * ((a - u) * (b - u)) - a ^ 2 * ((a - u) * (b - u) + u * (a - u))
  have hrefl : reflectAcrossBC T (secondYffPoint T) =
      baryPoint (T.points 0) (T.points 1) (T.points 2) y₁ y₂ y₃ := by
    dsimp [a, b, c, u, y₁, y₂, y₃]; rw [secondYffPoint_def, reflectAcrossBC_baryPoint T hs2]
  have hy3_ne : y₃ ≠ 0 := by
    intro hy3
    have hfac : y₃ = (a - u) * ((b ^ 2 - c ^ 2) * (b - u) - a ^ 2 * b) := by dsimp [y₃]; ring
    rw [hfac] at hy3; have h0 := (mul_eq_zero.mp hy3).resolve_left hau.ne'
    have hbc : (b - c) * (b - u) = b ^ 2 := by
      have hmul : (b + c) * ((b - c) * (b - u) - b ^ 2) = 0 := by linear_combination h0 + b * hda
      linarith [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
    nlinarith [show b - c < b by linarith, show b - u < b by linarith]
  have hnd₁ : IsBaryNonDegenerate u 0 (-(b - u)) := by
    rw [isBaryNonDegenerate_iff]; rintro ⟨hu0, _⟩; exact hu.ne' hu0
  have hnd₂ : IsBaryNonDegenerate (-1 : ℝ) 1 0 := by
    rw [isBaryNonDegenerate_iff]; rintro ⟨h12, _⟩; norm_num at h12
  have hnd₃ : IsBaryNonDegenerate 0 (-y₃) y₂ := by
    rw [isBaryNonDegenerate_iff]; rintro ⟨h0y, _⟩; exact hy3_ne (by linarith)
  have hL₁ : baryLine hind u 0 (-(b - u)) = line[ℝ, T.points 1, secondYffPoint T] := by
    refine baryLine_eq_line_of_mem_of_mem hind hnd₁
      (vertexB_ne_baryPoint T (mul_ne_zero hau.ne' hbu.ne') hs2) ?_ ?_
    · suffices baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ∈
          baryLine hind u 0 (-(b - u)) by rwa [baryPoint_zero_one_zero] at this
      rw [baryPoint_mem_baryLine_iff hind (by norm_num)]; ring
    · dsimp [a, b, u]; rw [secondYffPoint_def, baryPoint_mem_baryLine_iff hind hs2]; ring
  have hL₂ : baryLine hind (-1) 1 0 = line[ℝ, T.points 2, centroidCenter T] := by
    have hCne : T.points 2 ≠ centroidCenter T := by
      rw [centroidCenter_eq_baryPoint]; exact vertexC_ne_baryPoint T one_ne_zero (by norm_num)
    refine baryLine_eq_line_of_mem_of_mem hind hnd₂ hCne ?_ ?_
    · suffices baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 ∈
          baryLine hind (-1) 1 0 by rwa [baryPoint_zero_zero_one] at this
      rw [baryPoint_mem_baryLine_iff hind (by norm_num)]; ring
    · rw [centroidCenter_eq_baryPoint, baryPoint_mem_baryLine_iff hind (by norm_num)]; ring
  have hL₃ : baryLine hind 0 (-y₃) y₂ =
      line[ℝ, T.points 0, reflectAcrossBC T (secondYffPoint T)] := by
    have hysum : y₁ + y₂ + y₃ ≠ 0 := by
      have h : y₁ + y₂ + y₃ = -a ^ 2 * ((a - u) * (b - u) + u ^ 2 + u * (a - u)) := by
        dsimp [y₁, y₂, y₃]; ring
      rw [h]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')) hs2
    refine baryLine_eq_line_of_mem_of_mem hind hnd₃ ?_ ?_ ?_
    · intro heq
      rcases (baryPoint_eq_baryPoint_iff hind (by norm_num) hysum).mp
        ((baryPoint_one_zero_zero _ _ _).trans (heq.trans hrefl)) with ⟨k, hk, _, _, hk3⟩
      exact mul_ne_zero hk hy3_ne hk3.symm
    · suffices baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 ∈
          baryLine hind 0 (-y₃) y₂ by rwa [baryPoint_one_zero_zero] at this
      rw [baryPoint_mem_baryLine_iff hind (by norm_num)]; ring
    · rw [hrefl, baryPoint_mem_baryLine_iff hind hysum]; ring
  have hdet : baryDet3 u 0 (-(b - u)) (-1) 1 0 0 (-y₃) y₂ = 0 := by
    rw [baryDet3_apply]; dsimp [y₂, y₃]
    linear_combination (a - u) * (b - u) * (b - c) * hda - a ^ 2 * hcub
  have hnpar : ¬ AreBaryParallel u 0 (-(b - u)) (-1) 1 0 := by
    rw [areBaryParallel_iff, baryDet3_apply]; intro h0; exact hb.ne' (by linarith)
  have hinter := baryLine_inter_baryLine_eq_singleton hind hnpar
  set c₁₂ := baryCross (u, 0, -(b - u)) (-1, 1, 0)
  set P₀ := baryPoint (T.points 0) (T.points 1) (T.points 2) c₁₂.1 c₁₂.2.1 c₁₂.2.2
  have hc_sum : c₁₂.1 + c₁₂.2.1 + c₁₂.2.2 ≠ 0 := by
    rw [sum_baryCross_eq_baryDet3_one, baryDet3_apply]; intro h0; exact hb.ne' (by linarith)
  have hP₁ : P₀ ∈ baryLine hind u 0 (-(b - u)) := by
    rw [baryPoint_mem_baryLine_iff hind hc_sum]; simp only [c₁₂, baryCross_fst,
      baryCross_snd_fst, baryCross_snd_snd]; ring
  have hP₂ : P₀ ∈ baryLine hind (-1) 1 0 := by
    rw [baryPoint_mem_baryLine_iff hind hc_sum]; simp only [c₁₂, baryCross_fst,
      baryCross_snd_fst, baryCross_snd_snd]; ring
  have hP₃ : P₀ ∈ baryLine hind 0 (-y₃) y₂ := by
    rw [baryPoint_mem_baryLine_iff hind hc_sum]
    simp only [c₁₂, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]
    rw [baryDet3_apply] at hdet; linear_combination hdet
  refine ⟨P₀, ⟨hL₁ ▸ hP₁, hL₂ ▸ hP₂, hL₃ ▸ hP₃⟩, fun Q ⟨hQ₁, hQ₂, _⟩ ↦ ?_⟩
  rw [← hL₁] at hQ₁; rw [← hL₂] at hQ₂
  have hmem : Q ∈ ({P₀} : Set P) := by rw [← hinter]; exact ⟨hQ₁, hQ₂⟩
  simpa using hmem

/-- Theorem 7.2: in a double-angle triangle with
$\angle A = 2\angle B$, letting $Y_2'$ be the reflection of $Y_2$ across side $BC$, the lines
$B Y_2$, $C X_2$, and $A Y_2'$ are concurrent. -/
theorem doubleAngle_cevians_concurrent (T : Affine.Triangle ℝ P)
    (hang : ∠ (T.points 1) (T.points 0) (T.points 2) =
      2 * ∠ (T.points 0) (T.points 1) (T.points 2)) :
    ∃ P₀ : P,
      P₀ ∈ line[ℝ, T.points 1, secondYffPoint T] ∧
        P₀ ∈ line[ℝ, T.points 2, centroidCenter T] ∧
        P₀ ∈ line[ℝ, T.points 0, reflectAcrossBC T (secondYffPoint T)] :=
  (doubleAngle_cevians_existsUnique T hang).exists

end DoubleAngleTriangles

section IsoscelesTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Subtriangle $\triangle YBC$ formed by side $BC$ and an interior point
$Y = (w_A : w_B : w_C)$ with strictly positive barycentric weights. -/
noncomputable def barySubTriangleA (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) : Affine.Triangle ℝ P where
  points := ![baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC, T.points 1, T.points 2]
  independent := by
    have hind := triangle_affineIndependent T; have hsum : wA + wB + wC ≠ 0 := by positivity
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (2 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have hlin := Fintype.linearIndependent_iff.mp
      (linearIndependent_vsub_right_of_affineIndependent hind)
      ![g ⟨0, by decide⟩ * ((wA + wB + wC)⁻¹ * wA),
        g ⟨0, by decide⟩ * ((wA + wB + wC)⁻¹ * wB) + g ⟨1, by decide⟩]
    have hvY : baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC -ᵥ T.points 2 =
        ((wA + wB + wC)⁻¹ * wA) • (T.points 0 -ᵥ T.points 2) +
          ((wA + wB + wC)⁻¹ * wB) • (T.points 1 -ᵥ T.points 2) := by
      rw [baryPoint_vsub_right _ _ _ _ hsum]; simp only [vsub_self, smul_zero, add_zero]
    have hg' : g ⟨0, by decide⟩ •
        (baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC -ᵥ T.points 2) +
        g ⟨1, by decide⟩ • (T.points 1 -ᵥ T.points 2) = 0 := by
      rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 2}) = {⟨0, by decide⟩, ⟨1, by decide⟩} by
        decide, Finset.sum_pair (by decide)] at hg; simpa using hg
    have hz : (∑ i : Fin 2,
        ![g ⟨0, by decide⟩ * ((wA + wB + wC)⁻¹ * wA),
          g ⟨0, by decide⟩ * ((wA + wB + wC)⁻¹ * wB) + g ⟨1, by decide⟩] i •
          ![T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2] i) = 0 := by
      rw [hvY] at hg'; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc _ = g ⟨0, by decide⟩ • (((wA + wB + wC)⁻¹ * wA) • (T.points 0 -ᵥ T.points 2) +
            ((wA + wB + wC)⁻¹ * wB) • (T.points 1 -ᵥ T.points 2)) +
          g ⟨1, by decide⟩ • (T.points 1 -ᵥ T.points 2) := by module
        _ = 0 := hg'
    have h0 := hlin hz 0; simp only [Matrix.cons_val_zero, mul_eq_zero, inv_eq_zero] at h0
    have hg0 : g ⟨0, by decide⟩ = 0 := h0.resolve_right (fun h ↦ h.elim hsum hwA.ne')
    have hg1 : g ⟨1, by decide⟩ = 0 := by simpa [hg0] using hlin hz 1
    intro i; fin_cases i <;> assumption

/-- Vertex vector unfolding of `barySubTriangleA`. -/
theorem barySubTriangleA_points (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    (barySubTriangleA T wA wB wC hwA hwB hwC).points =
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC, T.points 1, T.points 2] := by
  rfl

/-- Subtriangle $\triangle YCA$ formed by side $CA$ and an interior point
$Y = (w_A : w_B : w_C)$ with strictly positive barycentric weights. -/
noncomputable def barySubTriangleB (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) : Affine.Triangle ℝ P :=
  barySubTriangleA (cycleTriangle T) wB wC wA hwB hwC hwA

/-- Vertex vector unfolding of `barySubTriangleB`. -/
theorem barySubTriangleB_points (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    (barySubTriangleB T wA wB wC hwA hwB hwC).points =
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC, T.points 2, T.points 0] := by
  have hsum : wA + wB + wC ≠ 0 := by positivity
  ext i; fin_cases i
  · exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) hsum
  · rfl
  · rfl

/-- Subtriangle $\triangle YAB$ formed by side $AB$ and an interior point
$Y = (w_A : w_B : w_C)$ with strictly positive barycentric weights. -/
noncomputable def barySubTriangleC (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) : Affine.Triangle ℝ P :=
  barySubTriangleA (cycleTriangle (cycleTriangle T)) wC wA wB hwC hwA hwB

/-- Vertex vector unfolding of `barySubTriangleC`. -/
theorem barySubTriangleC_points (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    (barySubTriangleC T wA wB wC hwA hwB hwC).points =
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC, T.points 0, T.points 1] := by
  have hsum : wA + wB + wC ≠ 0 := by positivity
  have hsum' : wC + wA + wB ≠ 0 := fun h ↦ hsum (by linarith)
  ext i; fin_cases i
  · exact (baryPoint_cycle_left (T.points 1) (T.points 2) (T.points 0)
      (by linarith : wB + wC + wA ≠ 0)).trans
      (baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) hsum)
  · rfl
  · rfl

/-- Exact area formula $[\triangle BCY] = \frac{w_A}{w_A + w_B + w_C} [\triangle ABC]$. -/
theorem triangleArea_barySubTriangleA (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    triangleArea (barySubTriangleA T wA wB wC hwA hwB hwC) =
      (wA / (wA + wB + wC)) * triangleArea T := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set Y := baryPoint A B C wA wB wC; set D := baryPoint A B C 0 wB wC
  have hsum : wA + wB + wC ≠ 0 := by positivity
  have hBC_sum : wB + wC ≠ 0 := by positivity
  have hD_BC : B -ᵥ C = ((wB + wC) / wB) • (D -ᵥ C) := by
    dsimp [D]; rw [baryPoint_vsub_right A B C C (by linarith : 0 + wB + wC ≠ 0)]
    simp only [vsub_self, zero_add, mul_zero, zero_smul, smul_zero, add_zero]
    rw [smul_smul]; field_simp [hBC_sum, hwB.ne']; rw [one_smul]
  have hYD : Y -ᵥ D = (wA / (wA + wB + wC)) • (A -ᵥ D) := by
    dsimp [Y, D]
    rw [← vsub_sub_vsub_cancel_right (baryPoint A B C wA wB wC) (baryPoint A B C 0 wB wC) C,
      ← vsub_sub_vsub_cancel_right A (baryPoint A B C 0 wB wC) C,
      baryPoint_vsub_right A B C C hsum,
      baryPoint_vsub_right A B C C (by linarith : 0 + wB + wC ≠ 0)]
    simp only [vsub_self, zero_add, mul_zero, zero_smul, smul_zero, add_zero]
    have hc1 : (wA + wB + wC)⁻¹ * wA = wA / (wA + wB + wC) * 1 := by field_simp [hsum]
    have hc2 : (wA + wB + wC)⁻¹ * wB =
        (wB + wC)⁻¹ * wB + wA / (wA + wB + wC) * -((wB + wC)⁻¹ * wB) := by
      field_simp [hsum, hBC_sum]; ring
    rw [hc1, hc2]; module
  have hdist_DY : dist D Y = (wA / (wA + wB + wC)) * dist D A := by
    rw [dist_comm D Y, dist_eq_norm_vsub V, hYD, norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm_vsub V, dist_comm]
  have hangY : ∠ Y D C = ∠ A D C := by
    change InnerProductGeometry.angle (Y -ᵥ D) (C -ᵥ D) =
      InnerProductGeometry.angle (A -ᵥ D) (C -ᵥ D)
    rw [hYD, InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity)]
  rw [triangleArea_def, triangleArea_def, sideA_def, sideB_def, sideA_def, sideB_def]
  dsimp [barySubTriangleA]
  change (1 / 2 : ℝ) * dist B C * dist C Y *
      Real.sin (InnerProductGeometry.angle (Y -ᵥ C) (B -ᵥ C)) =
    (wA / (wA + wB + wC)) * ((1 / 2 : ℝ) * dist B C * dist C A *
      Real.sin (InnerProductGeometry.angle (A -ᵥ C) (B -ᵥ C)))
  rw [hD_BC, InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity)]
  change (1 / 2 : ℝ) * dist B C * dist C Y * Real.sin (∠ Y C D) =
    (wA / (wA + wB + wC)) * ((1 / 2 : ℝ) * dist B C * dist C A * Real.sin (∠ A C D))
  rw [← angle_comm D C Y, ← angle_comm D C A, dist_comm C Y, dist_comm C A,
    mul_right_comm (1 / 2 * dist B C) (dist Y C) _,
    mul_right_comm (1 / 2 * dist B C) (dist A C) _,
    mul_assoc (1 / 2 * dist B C) (Real.sin (∠ D C Y)) _,
    mul_assoc (1 / 2 * dist B C) (Real.sin (∠ D C A)) _,
    dist_comm Y C, dist_comm A C,
    sin_angle_mul_dist_eq_sin_angle_mul_dist D C Y,
    sin_angle_mul_dist_eq_sin_angle_mul_dist D C A,
    dist_comm Y D, dist_comm A D, hangY, hdist_DY]; ring

/-- Exact area formula $[\triangle CAY] = \frac{w_B}{w_A + w_B + w_C} [\triangle ABC]$. -/
theorem triangleArea_barySubTriangleB (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    triangleArea (barySubTriangleB T wA wB wC hwA hwB hwC) =
      (wB / (wA + wB + wC)) * triangleArea T := by
  rw [barySubTriangleB, triangleArea_barySubTriangleA, triangleArea_cycleTriangle,
    show wB + wC + wA = wA + wB + wC by ring]

/-- Exact area formula $[\triangle ABY] = \frac{w_C}{w_A + w_B + w_C} [\triangle ABC]$. -/
theorem triangleArea_barySubTriangleC (T : Affine.Triangle ℝ P) (wA wB wC : ℝ)
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    triangleArea (barySubTriangleC T wA wB wC hwA hwB hwC) =
      (wC / (wA + wB + wC)) * triangleArea T := by
  rw [barySubTriangleC, triangleArea_barySubTriangleA, triangleArea_cycleTriangle,
    triangleArea_cycleTriangle, show wC + wA + wB = wA + wB + wC by ring]

/-- Subtriangle $\triangle B C Y_1$ associated with the first Yff point $Y_1$. -/
noncomputable def yff1SubTriangleA (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 1, T.points 2, firstYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleA T (yffParam T ^ 2)
      ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T * (sideB T - yffParam T))
      (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu))).independent
    convert h using 1; ext i; fin_cases i <;>
      simp [cycleTriangle, barySubTriangleA, firstYffPoint_def]

/-- Subtriangle $\triangle C A Y_1$ associated with the first Yff point $Y_1$. -/
noncomputable def yff1SubTriangleB (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 2, T.points 0, firstYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleB T (yffParam T ^ 2)
      ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T * (sideB T - yffParam T))
      (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu))).independent
    convert h using 1; ext i; fin_cases i
    · rfl
    · rfl
    · simp [cycleTriangle, barySubTriangleB_points, firstYffPoint_def]

/-- Subtriangle $\triangle A B Y_1$ associated with the first Yff point $Y_1$. -/
noncomputable def yff1SubTriangleC (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 0, T.points 1, firstYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleC T (yffParam T ^ 2)
      ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T * (sideB T - yffParam T))
      (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu))).independent
    convert h using 1; ext i; fin_cases i
    · rfl
    · rfl
    · simp [cycleTriangle, barySubTriangleC_points, firstYffPoint_def]

/-- Vertex vector unfolding of `yff1SubTriangleA`. -/
theorem yff1SubTriangleA_points (T : Affine.Triangle ℝ P) :
    (yff1SubTriangleA T).points = ![T.points 1, T.points 2, firstYffPoint T] := by rfl

/-- Vertex vector unfolding of `yff1SubTriangleB`. -/
theorem yff1SubTriangleB_points (T : Affine.Triangle ℝ P) :
    (yff1SubTriangleB T).points = ![T.points 2, T.points 0, firstYffPoint T] := by rfl

/-- Vertex vector unfolding of `yff1SubTriangleC`. -/
theorem yff1SubTriangleC_points (T : Affine.Triangle ℝ P) :
    (yff1SubTriangleC T).points = ![T.points 0, T.points 1, firstYffPoint T] := by rfl

/-- Subtriangle $\triangle B C Y_2$ associated with the second Yff point $Y_2$. -/
noncomputable def yff2SubTriangleA (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 1, T.points 2, secondYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleA T ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T))
      (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau))).independent
    convert h using 1; ext i; fin_cases i <;>
      simp [cycleTriangle, barySubTriangleA, secondYffPoint_def]

/-- Subtriangle $\triangle C A Y_2$ associated with the second Yff point $Y_2$. -/
noncomputable def yff2SubTriangleB (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 2, T.points 0, secondYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleB T ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T))
      (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau))).independent
    convert h using 1; ext i; fin_cases i
    · rfl
    · rfl
    · simp [cycleTriangle, barySubTriangleB_points, secondYffPoint_def]

/-- Subtriangle $\triangle A B Y_2$ associated with the second Yff point $Y_2$. -/
noncomputable def yff2SubTriangleC (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 0, T.points 1, secondYffPoint T]
  independent := by
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have h := (cycleTriangle (barySubTriangleC T ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T))
      (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau))).independent
    convert h using 1; ext i; fin_cases i
    · rfl
    · rfl
    · simp [cycleTriangle, barySubTriangleC_points, secondYffPoint_def]

/-- Vertex vector unfolding of `yff2SubTriangleA`. -/
theorem yff2SubTriangleA_points (T : Affine.Triangle ℝ P) :
    (yff2SubTriangleA T).points = ![T.points 1, T.points 2, secondYffPoint T] := by rfl

/-- Vertex vector unfolding of `yff2SubTriangleB`. -/
theorem yff2SubTriangleB_points (T : Affine.Triangle ℝ P) :
    (yff2SubTriangleB T).points = ![T.points 2, T.points 0, secondYffPoint T] := by rfl

/-- Vertex vector unfolding of `yff2SubTriangleC`. -/
theorem yff2SubTriangleC_points (T : Affine.Triangle ℝ P) :
    (yff2SubTriangleC T).points = ![T.points 0, T.points 1, secondYffPoint T] := by rfl

private lemma yff1SubTriangle_eq (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    let w₁ := u ^ 2; let w₂ := (a - u) * (b - u); let w₃ := u * (b - u)
    let hwA := pow_pos hu 2; let hwB := mul_pos hau hbu; let hwC := mul_pos hu hbu
    yff1SubTriangleA T = cycleTriangle (barySubTriangleA T w₁ w₂ w₃ hwA hwB hwC) ∧
      yff1SubTriangleB T = cycleTriangle (barySubTriangleB T w₁ w₂ w₃ hwA hwB hwC) ∧
      yff1SubTriangleC T = cycleTriangle (barySubTriangleC T w₁ w₂ w₃ hwA hwB hwC) := by
  intro u a b hu hau hbu w₁ w₂ w₃ hwA hwB hwC
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;>
    simp [yff1SubTriangleA, yff1SubTriangleB, yff1SubTriangleC, cycleTriangle,
      barySubTriangleA, barySubTriangleB_points, barySubTriangleC_points, firstYffPoint_def,
      u, a, b, w₁, w₂, w₃])

private lemma yff2SubTriangle_eq (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    let w₁ := (a - u) * (b - u); let w₂ := u ^ 2; let w₃ := u * (a - u)
    let hwA := mul_pos hau hbu; let hwB := pow_pos hu 2; let hwC := mul_pos hu hau
    yff2SubTriangleA T = cycleTriangle (barySubTriangleA T w₁ w₂ w₃ hwA hwB hwC) ∧
      yff2SubTriangleB T = cycleTriangle (barySubTriangleB T w₁ w₂ w₃ hwA hwB hwC) ∧
      yff2SubTriangleC T = cycleTriangle (barySubTriangleC T w₁ w₂ w₃ hwA hwB hwC) := by
  intro u a b hu hau hbu w₁ w₂ w₃ hwA hwB hwC
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;>
    simp [yff2SubTriangleA, yff2SubTriangleB, yff2SubTriangleC, cycleTriangle,
      barySubTriangleA, barySubTriangleB_points, barySubTriangleC_points, secondYffPoint_def,
      u, a, b, w₁, w₂, w₃])

/-- Exact area formula for $\triangle B C Y_1$. -/
theorem triangleArea_yff1SubTriangleA (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff1SubTriangleA T) =
      (u ^ 2 / (u ^ 2 + (a - u) * (b - u) + u * (b - u))) * triangleArea T := by
  rw [(yff1SubTriangle_eq T).1, triangleArea_cycleTriangle, triangleArea_barySubTriangleA]

/-- Exact area formula for $\triangle C A Y_1$. -/
theorem triangleArea_yff1SubTriangleB (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff1SubTriangleB T) =
      (((a - u) * (b - u)) / (u ^ 2 + (a - u) * (b - u) + u * (b - u))) * triangleArea T := by
  rw [(yff1SubTriangle_eq T).2.1, triangleArea_cycleTriangle, triangleArea_barySubTriangleB]

/-- Exact area formula for $\triangle A B Y_1$. -/
theorem triangleArea_yff1SubTriangleC (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff1SubTriangleC T) =
      ((u * (b - u)) / (u ^ 2 + (a - u) * (b - u) + u * (b - u))) * triangleArea T := by
  rw [(yff1SubTriangle_eq T).2.2, triangleArea_cycleTriangle, triangleArea_barySubTriangleC]

/-- Exact area formula for $\triangle B C Y_2$. -/
theorem triangleArea_yff2SubTriangleA (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff2SubTriangleA T) =
      (((a - u) * (b - u)) / ((a - u) * (b - u) + u ^ 2 + u * (a - u))) * triangleArea T := by
  rw [(yff2SubTriangle_eq T).1, triangleArea_cycleTriangle, triangleArea_barySubTriangleA]

/-- Exact area formula for $\triangle C A Y_2$. -/
theorem triangleArea_yff2SubTriangleB (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff2SubTriangleB T) =
      (u ^ 2 / ((a - u) * (b - u) + u ^ 2 + u * (a - u))) * triangleArea T := by
  rw [(yff2SubTriangle_eq T).2.1, triangleArea_cycleTriangle, triangleArea_barySubTriangleB]

/-- Exact area formula for $\triangle A B Y_2$. -/
theorem triangleArea_yff2SubTriangleC (T : Affine.Triangle ℝ P) :
    let u := yffParam T; let a := sideA T; let b := sideB T
    triangleArea (yff2SubTriangleC T) =
      ((u * (a - u)) / ((a - u) * (b - u) + u ^ 2 + u * (a - u))) * triangleArea T := by
  rw [(yff2SubTriangle_eq T).2.2, triangleArea_cycleTriangle, triangleArea_barySubTriangleC]

private theorem barySubTriangle_geomMean_iff (T : Affine.Triangle ℝ P) {wA wB wC : ℝ}
    (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    triangleArea (barySubTriangleB T wA wB wC hwA hwB hwC) *
        triangleArea (barySubTriangleC T wA wB wC hwA hwB hwC) =
      triangleArea (barySubTriangleA T wA wB wC hwA hwB hwC) ^ 2 ↔
    wB * wC = wA ^ 2 := by
  have hK := (triangleArea_pos T).ne'; have hS : wA + wB + wC ≠ 0 := by positivity
  rw [triangleArea_barySubTriangleA, triangleArea_barySubTriangleB, triangleArea_barySubTriangleC]
  field_simp [hS, hK]

/-- Theorem 8.1 (for $Y_1$): for subtriangles $\triangle BCY_1, \triangle CAY_1, \triangle ABY_1$
of areas $K_a, K_b, K_c$, we have $K_b K_c = K_a^2$ if and only if $AB = AC$ ($b = c$). -/
theorem firstYffPoint_area_geomMean_iff_isosceles (T : Affine.Triangle ℝ P) :
    triangleArea (yff1SubTriangleB T) * triangleArea (yff1SubTriangleC T) =
      triangleArea (yff1SubTriangleA T) ^ 2 ↔ sideB T = sideC T := by
  obtain ⟨hA, hB, hC⟩ := yff1SubTriangle_eq T
  rw [hA, hB, hC, triangleArea_cycleTriangle, triangleArea_cycleTriangle,
    triangleArea_cycleTriangle, barySubTriangle_geomMean_iff]
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T; have hcub := yffParam_cubed T
  set a := sideA T; set b := sideB T; set u := yffParam T
  have hid : (a - u) * (b - u) * (u * (b - u)) - (u ^ 2) ^ 2 =
      u * (a - u) * (b - u) * (sideB T - sideC T) -
        u * (u ^ 3 - (a - u) * (b - u) * (sideC T - u)) := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : u * (a - u) * (b - u) * (sideB T - sideC T) = 0 := by
      linear_combination (by linarith : (a - u) * (b - u) * (u * (b - u)) - (u ^ 2) ^ 2 = 0) -
        hid + u * hcub
    have hpos : u * (a - u) * (b - u) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hu.ne' hau.ne') hbu.ne'
    linarith [(mul_eq_zero.mp hmul).resolve_left hpos]
  · linear_combination hid - u * hcub +
      u * (a - u) * (b - u) * (by linarith : sideB T - sideC T = 0)

/-- Theorem 8.1 (for $Y_2$): for subtriangles $\triangle BCY_2, \triangle CAY_2, \triangle ABY_2$
of areas $K_a, K_b, K_c$, we have $K_b K_c = K_a^2$ if and only if $AB = AC$ ($b = c$). -/
theorem secondYffPoint_area_geomMean_iff_isosceles (T : Affine.Triangle ℝ P) :
    triangleArea (yff2SubTriangleB T) * triangleArea (yff2SubTriangleC T) =
      triangleArea (yff2SubTriangleA T) ^ 2 ↔ sideB T = sideC T := by
  obtain ⟨hA, hB, hC⟩ := yff2SubTriangle_eq T
  rw [hA, hB, hC, triangleArea_cycleTriangle, triangleArea_cycleTriangle,
    triangleArea_cycleTriangle, barySubTriangle_geomMean_iff]
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T; have hcub := yffParam_cubed T
  set a := sideA T; set b := sideB T; set u := yffParam T
  have hid : u ^ 2 * (u * (a - u)) - ((a - u) * (b - u)) ^ 2 =
      (a - u) ^ 2 * (b - u) * (sideC T - sideB T) +
        (a - u) * (u ^ 3 - (a - u) * (b - u) * (sideC T - u)) := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (a - u) ^ 2 * (b - u) * (sideC T - sideB T) = 0 := by
      linear_combination (by linarith : u ^ 2 * (u * (a - u)) - ((a - u) * (b - u)) ^ 2 = 0) -
        hid - (a - u) * hcub
    linarith [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hau.ne') hbu.ne')]
  · linear_combination hid + (a - u) * hcub +
      (a - u) ^ 2 * (b - u) * (by linarith : sideC T - sideB T = 0)

end IsoscelesTriangles

section SpecialTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem two_mul_yffParam_eq_semiperimeter_iff (T : Affine.Triangle ℝ P) :
    2 * yffParam T = sideB T + sideC T - sideA T ↔
      sideA T ^ 2 * (sideA T - sideB T - sideC T) =
        sideB T * sideC T * (sideB T + sideC T - 3 * sideA T) := by
  have hcub := yffParam_cubed T
  set a := sideA T; set b := sideB T; set c := sideC T; set u := yffParam T
  have hid : 8 * (u ^ 3 - (a - u) * (b - u) * (c - u)) =
      (2 * u - (b + c - a)) * (8 * u ^ 2 - 8 * a * u + 4 * (a ^ 2 + b * c)) -
        4 * (a ^ 2 * (a - b - c) - b * c * (b + c - 3 * a)) := by ring
  refine ⟨fun hu ↦ ?_, fun heq ↦ ?_⟩
  · have h0 : 4 * (a ^ 2 * (a - b - c) - b * c * (b + c - 3 * a)) = 0 := by
      linear_combination -8 * hcub + hid +
        (8 * u ^ 2 - 8 * a * u + 4 * (a ^ 2 + b * c)) * (by linarith : 2 * u - (b + c - a) = 0)
    linarith
  · have hroot : u = (b + c - a) / 2 := by
      refine (yffParam_eq_of_cubed_eq T ?_).symm; linear_combination -(1 / 2 : ℝ) * heq
    linarith

/-- Theorem 10.1: in $\triangle ABC$, the line $B Y_1$ passes through the
Nagel point $X_8$ if and only if $a^2(a - b - c) = bc(b + c - 3a)$. -/
theorem nagelCenter_mem_line_B_firstYff_iff (T : Affine.Triangle ℝ P) :
    nagelCenter T ∈ line[ℝ, T.points 1, firstYffPoint T] ↔
      sideA T ^ 2 * (sideA T - sideB T - sideC T) =
        sideB T * sideC T * (sideB T + sideC T - 3 * sideA T) := by
  rw [← two_mul_yffParam_eq_semiperimeter_iff]
  have hind := triangle_affineIndependent T
  have hb := sideB_pos T; have hu := yffParam_pos T; have hs1 := (firstYffWeightSum_pos T).ne'
  have hsum8 : (sideB T + sideC T - sideA T) + (sideC T + sideA T - sideB T) +
      (sideA T + sideB T - sideC T) ≠ 0 := by have := sideA_pos T; have := sideC_pos T; linarith
  have hBneY := vertexB_ne_baryPoint T (pow_ne_zero 2 hu.ne') hs1
  rw [nagelCenter_def, firstYffPoint_def, vertexB_mem_line_baryPoint_iff hind hs1 hsum8 hBneY]
  rw [show baryDet3 0 1 0 (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T * (sideB T - yffParam T)) (sideB T + sideC T - sideA T)
      (sideC T + sideA T - sideB T) (sideA T + sideB T - sideC T) =
      sideB T * yffParam T * (sideB T + sideC T - sideA T - 2 * yffParam T) by
    rw [baryDet3_apply]; ring]
  exact ⟨fun h0 ↦ by linarith [(mul_eq_zero.mp h0).resolve_left (mul_ne_zero hb.ne' hu.ne')],
    fun hu2 ↦ by rw [hu2]; ring⟩

/-- Theorem 10.2: in $\triangle ABC$, the line $C Y_1$ passes through the
Gergonne point $X_7$ if and only if $a^2(a - b - c) = bc(b + c - 3a)$. -/
theorem gergonneCenter_mem_line_C_firstYff_iff (T : Affine.Triangle ℝ P) :
    gergonneCenter T ∈ line[ℝ, T.points 2, firstYffPoint T] ↔
      sideA T ^ 2 * (sideA T - sideB T - sideC T) =
        sideB T * sideC T * (sideB T + sideC T - 3 * sideA T) := by
  rw [← two_mul_yffParam_eq_semiperimeter_iff]
  have hind := triangle_affineIndependent T
  have hc := sideC_pos T; have hu := yffParam_pos T; have hcu := sideC_sub_yffParam_pos T
  have hs1 := (firstYffWeightSum_pos T).ne'; have hcub := yffParam_cubed T
  have h3 := sideA_add_sideB_sub_sideC_pos T
  have hsum7 : (sideC T + sideA T - sideB T) * (sideA T + sideB T - sideC T) +
      (sideB T + sideC T - sideA T) * (sideA T + sideB T - sideC T) +
      (sideB T + sideC T - sideA T) * (sideC T + sideA T - sideB T) ≠ 0 := by
    have := sideB_add_sideC_sub_sideA_pos T; have := sideC_add_sideA_sub_sideB_pos T; positivity
  have hCneY := vertexC_ne_baryPoint T (pow_ne_zero 2 hu.ne') hs1
  rw [gergonneCenter_def, firstYffPoint_def, vertexC_mem_line_baryPoint_iff hind hs1 hsum7 hCneY]
  set a := sideA T; set b := sideB T; set c := sideC T; set u := yffParam T
  set D₀ := u ^ 2 * (b + c - a) - (a - u) * (b - u) * (c + a - b)
  rw [show baryDet3 0 0 1 (u ^ 2) ((a - u) * (b - u)) (u * (b - u))
      ((c + a - b) * (a + b - c)) ((b + c - a) * (a + b - c)) ((b + c - a) * (c + a - b)) =
      (a + b - c) * D₀ by rw [baryDet3_apply]; dsimp [D₀]; ring]
  have hid : (c - u) * D₀ = c * u ^ 2 * (b + c - a - 2 * u) +
      (c + a - b) * (u ^ 3 - (a - u) * (b - u) * (c - u)) := by dsimp [D₀]; ring
  refine ⟨fun h0 ↦ ?_, fun hu2 ↦ ?_⟩
  · have hD := (mul_eq_zero.mp h0).resolve_left h3.ne'
    have hmul : c * u ^ 2 * (b + c - a - 2 * u) = 0 := by
      linear_combination -hid + (c - u) * hD - (c + a - b) * hcub
    linarith [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc.ne' (pow_ne_zero 2 hu.ne'))]
  · have hmul : (c - u) * D₀ = 0 := by
      linear_combination hid + (c + a - b) * hcub +
        c * u ^ 2 * (by linarith : b + c - a - 2 * u = 0)
    rw [(mul_eq_zero.mp hmul).resolve_left hcu.ne', mul_zero]

end SpecialTriangles

end Papers.arxiv_2601_17881
