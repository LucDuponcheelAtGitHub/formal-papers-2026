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
# Isosceles Right Triangles (Section 9)

Formalization of Section 9 (*Isosceles Right Triangles*) of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), proving under
standard Lean axioms:

* Theorem 9.1 (`isoscelesRight`):
  - `isoscelesRight_existsUnique_inter_incenterSecondYff_BC`: in an isosceles right triangle
    $ABC$ with right angle at $A$ ($b = c$, $\angle BAC = \pi / 2$), the line $X_1 Y_2$ meets the
    open segment $BC$ in a unique point $D$ (also unique on the full line $BC$,
    `isoscelesRight_exists_inter_incenterSecondYff_BC`).
  - `isoscelesRight_angle_D_secondYff_C`: for that intersection point $D$,
    $\angle D Y_2 C = \angle C B X_8$.
* Theorem 9.2 (`Mittenpunkt`):
  - `isoscelesRight_angle_mittenpunkt`: in an isosceles right triangle $ABC$ with right angle at
    $A$, $\angle Y_2 X_1 C = \angle Y_2 C X_9$.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 9, Theorem 9.1 (`isoscelesRight`):
    `isoscelesRight_existsUnique_inter_incenterSecondYff_BC`,
    `isoscelesRight_exists_inter_incenterSecondYff_BC`,
    `isoscelesRight_angle_D_secondYff_C`.
  - Section 9, Theorem 9.2 (`Mittenpunkt`): `isoscelesRight_angle_mittenpunkt`.

## Formalization Notes
None.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section IsoscelesRightHelpers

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

private theorem baryPoint_edge12_mem_openSegment {X Y Z : P} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    baryPoint X Y Z 0 s t ∈ AffineMap.lineMap Y Z '' Set.Ioo (0 : ℝ) 1 := by
  have hst : s + t ≠ 0 := by linarith
  have hs0 : 0 + s + t ≠ 0 := by linarith
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hv : baryPoint X Y Z 0 s t -ᵥ Y = (t / (s + t)) • (Z -ᵥ Y) := by
    conv_lhs => arg 2; rw [hY]
    conv_rhs => arg 2; arg 1; rw [hZ]
    conv_rhs => arg 2; arg 2; rw [hY]
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 : (0 + s + t)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0 =
        t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0) := by ring
    have hc2 : (0 + s + t)⁻¹ * s - (0 + 1 + 0)⁻¹ * 1 =
        t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  refine ⟨t / (s + t), ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  rw [AffineMap.lineMap_apply, ← hv, vsub_vadd]

private theorem angle_eq_of_cos_eq {X Y Z X' Y' Z' : P}
    (hcos : Real.cos (∠ X Y Z) = Real.cos (∠ X' Y' Z')) : ∠ X Y Z = ∠ X' Y' Z' :=
  Real.strictAntiOn_cos.injOn (Set.mem_Icc.mpr ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩)
    (Set.mem_Icc.mpr ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩) hcos

end IsoscelesRightHelpers

section IsoscelesRightTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma isoscelesRight_sideA_sq (T : Affine.Triangle ℝ P) (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    sideA T ^ 2 = 2 * sideB T ^ 2 := by
  have hcos := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (T.points 1) (T.points 0) (T.points 2)
  rw [dist_comm (T.points 1) (T.points 0), ← sideA_def, ← sideB_def, ← sideC_def,
    hA, Real.cos_pi_div_two] at hcos
  simp only [sq] at *; linarith [show sideC T * sideC T = sideB T * sideB T by rw [hb]]

private lemma isoscelesRight_inner_baryDisp (T : Affine.Triangle ℝ P) (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁,
      baryDisp (T.points 0) (T.points 1) (T.points 2) x₂ y₂⟫_ℝ =
      sideB T ^ 2 * ((x₁ + y₁) * (x₂ + y₂) + y₁ * y₂) := by
  rw [inner_baryDisp]; have ha2 := isoscelesRight_sideA_sq T hb hA
  have h2SC := two_mul_innerFactorC_sides T; rw [← hb] at h2SC
  have hSC : innerFactorC (T.points 0) (T.points 1) (T.points 2) = sideB T ^ 2 := by linarith
  rw [ha2, hSC]; ring

private lemma isoscelesRight_norm_baryDisp_sq (T : Affine.Triangle ℝ P) (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) (x y : ℝ) :
    ‖baryDisp (T.points 0) (T.points 1) (T.points 2) x y‖ ^ 2 =
      sideB T ^ 2 * ((x + y) ^ 2 + y ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, isoscelesRight_inner_baryDisp T hb hA]; ring

private lemma isoscelesRight_u_bounds (T : Affine.Triangle ℝ P) (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    sideB T / 2 < yffParam T ∧ yffParam T < 4 * sideB T / 7 := by
  have ha := sideA_pos T; have hb0 := sideB_pos T; have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T; have hbu := sideB_sub_yffParam_pos T
  have ha2 := isoscelesRight_sideA_sq T hb hA
  have hcub := yffParam_cubed T; rw [← hb] at hcub
  have ha_gt_b : sideB T < sideA T := by nlinarith
  have ha_lt_32b : sideA T < 3 * sideB T / 2 := by nlinarith
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
  · push Not at hle; have h1 := pow_le_pow_left₀ hu.le hle 3
    have h4 := mul_le_mul (by linarith : sideA T - sideB T / 2 ≤ sideA T - yffParam T)
      (by nlinarith : (sideB T - sideB T / 2) ^ 2 ≤ (sideB T - yffParam T) ^ 2)
      (sq_nonneg _) (by linarith)
    nlinarith [pow_pos hb0 3]
  · push Not at hle
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * sideB T / 7) hle 3
    have h4 := mul_le_mul (by linarith : sideA T - yffParam T ≤ sideA T - 4 * sideB T / 7)
      (by nlinarith : (sideB T - yffParam T) ^ 2 ≤ (sideB T - 4 * sideB T / 7) ^ 2)
      (sq_nonneg _) (by linarith)
    nlinarith [pow_pos hb0 3]

private lemma isoscelesRight_bu_gt_prod (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    (sideA T - yffParam T) * (sideB T - yffParam T) < sideB T * yffParam T := by
  have ha := sideA_pos T; have hb0 := sideB_pos T; have hu := yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T; have ha2 := isoscelesRight_sideA_sq T hb hA
  have hcub := yffParam_cubed T; rw [← hb] at hcub
  by_contra hle; push Not at hle
  have hu2 : sideB T * (sideB T - yffParam T) ≤ yffParam T ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hu
    have h1 : yffParam T * (sideB T * (sideB T - yffParam T)) ≤ yffParam T ^ 3 := by
      rw [hcub]; nlinarith [sq_nonneg (sideB T - yffParam T)]
    linarith [show yffParam T * yffParam T ^ 2 = yffParam T ^ 3 by ring]
  have hsq : sideB T ^ 2 * yffParam T ^ 2 ≤
      (sideA T - yffParam T) ^ 2 * (sideB T - yffParam T) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hle; linear_combination this
  have ha_gt_b : sideB T < sideA T := by nlinarith
  nlinarith [ha2, sq_nonneg (sideB T - yffParam T), mul_pos hb0 hu, mul_pos hbu hu]

private lemma isoscelesRight_incenter_ne_secondYff (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    incenterCenter T ≠ secondYffPoint T := by
  have hind := triangle_affineIndependent T
  have hb0 := sideB_pos T; have hu := yffParam_pos T; have hs2 := (secondYffWeightSum_pos T).ne'
  have ha2b : sideA T + sideB T + sideB T ≠ 0 := by have ha := sideA_pos T; positivity
  intro heq
  rw [incenterCenter_eq_baryPoint, secondYffPoint_def, ← hb,
    baryPoint_eq_baryPoint_iff hind ha2b hs2] at heq
  rcases heq with ⟨k, hk, _, hk2, hk3⟩
  have ha2u : sideA T = 2 * yffParam T := by
    have : k * yffParam T * (sideA T - 2 * yffParam T) = 0 := by linear_combination hk2 - hk3
    linarith [(mul_eq_zero.mp this).resolve_left (mul_ne_zero hk hu.ne')]
  have ha2 := isoscelesRight_sideA_sq T hb hA
  have hcub := yffParam_cubed T; rw [← hb] at hcub; rw [ha2u] at hcub ha2
  have h3 : (sideB T - yffParam T) ^ 2 = yffParam T ^ 2 := mul_left_cancel₀ hu.ne' (by linarith)
  nlinarith

private lemma isoscelesRight_incenter_vsub_C (T : Affine.Triangle ℝ P) (hb : sideB T = sideC T) :
    incenterCenter T -ᵥ T.points 2 =
      (sideA T + 2 * sideB T)⁻¹ •
        baryDisp (T.points 0) (T.points 1) (T.points 2) (sideA T) (sideB T) := by
  have hpos : sideA T + sideB T + sideB T ≠ 0 := by
    have ha := sideA_pos T; have hb0 := sideB_pos T; positivity
  rw [incenterCenter_eq_baryPoint, ← hb, baryPoint_vsub_right _ _ _ _ hpos, baryDisp_def]
  simp only [vsub_self, smul_zero, add_zero]
  rw [show sideA T + sideB T + sideB T = sideA T + 2 * sideB T by ring]; module

private lemma isoscelesRight_secondYff_vsub_C (T : Affine.Triangle ℝ P) :
    let a := sideA T; let b := sideB T; let u := yffParam T
    let S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
    secondYffPoint T -ᵥ T.points 2 =
      S₂⁻¹ • baryDisp (T.points 0) (T.points 1) (T.points 2) ((a - u) * (b - u)) (u ^ 2) := by
  intro a b u S₂
  rw [secondYffPoint_def, baryPoint_vsub_right _ _ _ _ (secondYffWeightSum_pos T).ne',
    baryDisp_def]
  simp only [vsub_self, smul_zero, add_zero]; dsimp [a, b, u, S₂]; module

private lemma isoscelesRight_secondYff_vsub_incenter (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T)
    (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    let a := sideA T; let b := sideB T; let u := yffParam T
    let S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
    secondYffPoint T -ᵥ incenterCenter T =
      ((a + 2 * b) * S₂)⁻¹ •
        baryDisp (T.points 0) (T.points 1) (T.points 2)
          (2 * b * ((a - u) * (b - u) - b * u))
          ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) := by
  intro a b u S₂
  have ha2' : a ^ 2 = 2 * b ^ 2 := isoscelesRight_sideA_sq T hb hA
  have hs2 : S₂ ≠ 0 := (secondYffWeightSum_pos T).ne'
  have ha2b : sideA T + sideB T + sideB T ≠ 0 := by
    have := sideA_pos T; have := sideB_pos T; positivity
  have ha2b' : a + 2 * b ≠ 0 := by dsimp [a, b]; linarith [sideA_pos T, sideB_pos T]
  have ha2b'' : a + b * 2 ≠ 0 := fun h ↦ ha2b' (by linear_combination h)
  have hc1 : S₂⁻¹ * ((a - u) * (b - u)) - (a + 2 * b)⁻¹ * a =
      ((a + 2 * b) * S₂)⁻¹ * (2 * b * ((a - u) * (b - u) - b * u)) := by
    field_simp [ha2b', ha2b'', hs2]; dsimp [S₂]; linear_combination -u * ha2'
  have hc2 : S₂⁻¹ * u ^ 2 - (a + 2 * b)⁻¹ * b =
      ((a + 2 * b) * S₂)⁻¹ * ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) := by
    field_simp [ha2b', ha2b'', hs2]; dsimp [S₂]; ring
  rw [secondYffPoint_def, incenterCenter_eq_baryPoint, ← hb,
    baryPoint_vsub_baryPoint _ _ _ hs2 ha2b,
    show sideA T + sideB T + sideB T = sideA T + 2 * sideB T by ring, baryDisp_def]
  change (S₂⁻¹ * ((a - u) * (b - u)) - (a + 2 * b)⁻¹ * a) • (T.points 0 -ᵥ T.points 2) +
      (S₂⁻¹ * u ^ 2 - (a + 2 * b)⁻¹ * b) • (T.points 1 -ᵥ T.points 2) =
    ((a + 2 * b) * S₂)⁻¹ • ((2 * b * ((a - u) * (b - u) - b * u)) • (T.points 0 -ᵥ T.points 2) +
      ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) • (T.points 1 -ᵥ T.points 2))
  rw [hc1, hc2]; module

private lemma isoscelesRight_angle_eq_of_baryDisp (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T) (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2)
    {X Y Z X' Y' Z' : P} {s t s' t' x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t')
    (hXY : X -ᵥ Y = s • baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁)
    (hZY : Z -ᵥ Y = t • baryDisp (T.points 0) (T.points 1) (T.points 2) x₂ y₂)
    (hXY' : X' -ᵥ Y' = s' • baryDisp (T.points 0) (T.points 1) (T.points 2) x₁' y₁')
    (hZY' : Z' -ᵥ Y' = t' • baryDisp (T.points 0) (T.points 1) (T.points 2) x₂' y₂')
    (hI : 0 < (x₁ + y₁) * (x₂ + y₂) + y₁ * y₂) (hI' : 0 < (x₁' + y₁') * (x₂' + y₂') + y₁' * y₂')
    (hN1 : 0 < (x₁ + y₁) ^ 2 + y₁ ^ 2) (hN2 : 0 < (x₂ + y₂) ^ 2 + y₂ ^ 2)
    (hN1' : 0 < (x₁' + y₁') ^ 2 + y₁' ^ 2) (hN2' : 0 < (x₂' + y₂') ^ 2 + y₂' ^ 2)
    (hrel : ((x₁ + y₁) * (x₂ + y₂) + y₁ * y₂) ^ 2 *
          (((x₁' + y₁') ^ 2 + y₁' ^ 2) * ((x₂' + y₂') ^ 2 + y₂' ^ 2)) =
        ((x₁' + y₁') * (x₂' + y₂') + y₁' * y₂') ^ 2 *
          (((x₁ + y₁) ^ 2 + y₁ ^ 2) * ((x₂ + y₂) ^ 2 + y₂ ^ 2))) :
    ∠ X Y Z = ∠ X' Y' Z' := by
  have hb0 := sideB_pos T
  set w₁ := baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁
  set w₂ := baryDisp (T.points 0) (T.points 1) (T.points 2) x₂ y₂
  set w₁' := baryDisp (T.points 0) (T.points 1) (T.points 2) x₁' y₁'
  set w₂' := baryDisp (T.points 0) (T.points 1) (T.points 2) x₂' y₂'
  refine angle_eq_of_cos_eq ?_
  change Real.cos (InnerProductGeometry.angle (X -ᵥ Y) (Z -ᵥ Y)) =
    Real.cos (InnerProductGeometry.angle (X' -ᵥ Y') (Z' -ᵥ Y'))
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    hXY, hZY, hXY', hZY', real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg hs'.le, Real.norm_of_nonneg ht'.le]
  rw [show (s * (t * ⟪w₁, w₂⟫_ℝ)) / ((s * ‖w₁‖) * (t * ‖w₂‖)) = ⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) by
        field_simp [hs.ne', ht.ne'],
    show (s' * (t' * ⟪w₁', w₂'⟫_ℝ)) / ((s' * ‖w₁'‖) * (t' * ‖w₂'‖)) =
        ⟪w₁', w₂'⟫_ℝ / (‖w₁'‖ * ‖w₂'‖) by field_simp [hs'.ne', ht'.ne']]
  have hw12 := isoscelesRight_inner_baryDisp T hb hA x₁ y₁ x₂ y₂
  have hw12' := isoscelesRight_inner_baryDisp T hb hA x₁' y₁' x₂' y₂'
  have hw1n := isoscelesRight_norm_baryDisp_sq T hb hA x₁ y₁
  have hw2n := isoscelesRight_norm_baryDisp_sq T hb hA x₂ y₂
  have hw1n' := isoscelesRight_norm_baryDisp_sq T hb hA x₁' y₁'
  have hw2n' := isoscelesRight_norm_baryDisp_sq T hb hA x₂' y₂'
  have hnpos : ∀ {u : V} {c : ℝ}, ‖u‖ ^ 2 = sideB T ^ 2 * c → 0 < c → 0 < ‖u‖ := fun hsq hc ↦
    norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero] at hsq; linarith [mul_pos (sq_pos_of_pos hb0) hc]
  have hp1 : 0 < ⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) := by
    rw [hw12]; have := hnpos hw1n hN1; have := hnpos hw2n hN2; positivity
  have hp2 : 0 < ⟪w₁', w₂'⟫_ℝ / (‖w₁'‖ * ‖w₂'‖) := by
    rw [hw12']; have := hnpos hw1n' hN1'; have := hnpos hw2n' hN2'; positivity
  have hsq : (⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖)) ^ 2 = (⟪w₁', w₂'⟫_ℝ / (‖w₁'‖ * ‖w₂'‖)) ^ 2 := by
    rw [div_pow, mul_pow, div_pow, mul_pow, hw12, hw1n, hw2n, hw12', hw1n', hw2n']
    field_simp [hb0.ne', hN1.ne', hN2.ne', hN1'.ne', hN2'.ne']; linear_combination hrel
  exact (sq_eq_sq₀ hp1.le hp2.le).mp hsq

/-- Theorem 9.1 (`isoscelesRight`), unique open-segment intersection: in an isosceles right
triangle with right angle at $A$, the line $X_1 Y_2$ meets the open side segment $BC$ in a unique
point $D$. -/
theorem isoscelesRight_existsUnique_inter_incenterSecondYff_BC (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T) (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    ∃! D : P, D ∈ line[ℝ, incenterCenter T, secondYffPoint T] ∧
      D ∈ AffineMap.lineMap (T.points 1) (T.points 2) '' Set.Ioo (0 : ℝ) 1 := by
  have hind := triangle_affineIndependent T
  have ha := sideA_pos T; have hb0 := sideB_pos T; have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T; have hbu := sideB_sub_yffParam_pos T
  have hs2 := (secondYffWeightSum_pos T).ne'
  have ha2b : sideA T + sideB T + sideB T ≠ 0 := by positivity
  have ha2 := isoscelesRight_sideA_sq T hb hA
  have hcub := yffParam_cubed T; rw [← hb] at hcub
  have hu_bds := isoscelesRight_u_bounds T hb hA
  have hXneY := isoscelesRight_incenter_ne_secondYff T hb hA
  set d₂ := sideB T * (sideA T - yffParam T) * (sideB T - yffParam T) - sideA T * yffParam T ^ 2
  set d₃ := (sideA T - yffParam T) * (sideB T * (sideB T - yffParam T) - sideA T * yffParam T)
  have ha_gt_43b : 4 * sideB T < 3 * sideA T := by nlinarith
  have ha_gt_b : sideB T < sideA T := by nlinarith
  have hd2_neg : d₂ < 0 := by
    have hid : d₂ * (sideB T - yffParam T) =
        yffParam T ^ 2 * ((sideA T + sideB T) * yffParam T - sideA T * sideB T) := by
      dsimp [d₂]; linear_combination -sideB T * hcub
    have hlin : (sideA T + sideB T) * yffParam T - sideA T * sideB T < 0 := by
      have h7 : (sideA T + sideB T) * yffParam T < (sideA T + sideB T) * (4 * sideB T / 7) :=
        mul_lt_mul_of_pos_left hu_bds.2 (by positivity)
      have hdiff : (sideA T + sideB T) * (4 * sideB T / 7) - sideA T * sideB T =
          sideB T * (4 * sideB T - 3 * sideA T) / 7 := by ring
      nlinarith
    have hmul_neg : d₂ * (sideB T - yffParam T) < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg (pow_pos hu 2) hlin
    nlinarith
  have hd3_neg : d₃ < 0 := by
    have hfac : sideB T * (sideB T - yffParam T) - sideA T * yffParam T =
        sideB T ^ 2 - (sideA T + sideB T) * yffParam T := by ring
    have hlt : sideB T ^ 2 < (sideA T + sideB T) * yffParam T := by
      nlinarith [hu_bds.1]
    dsimp [d₃]; rw [hfac]; exact mul_neg_of_pos_of_neg hau (sub_neg.mpr hlt)
  have hneg2 : 0 < -d₂ := neg_pos.mpr hd2_neg
  have hneg3 : 0 < -d₃ := neg_pos.mpr hd3_neg
  have hDeq : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 d₂ d₃ =
      baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (-d₂) (-d₃) := by
    symm; simpa using baryPoint_smul (T.points 0) (T.points 1) (T.points 2)
      (by norm_num : (-1 : ℝ) ≠ 0) 0 d₂ d₃
  have hdsum_ne : (0 : ℝ) + d₂ + d₃ ≠ 0 := by linarith
  set D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 d₂ d₃
  have hD_line : D ∈ line[ℝ, incenterCenter T, secondYffPoint T] := by
    dsimp [D]
    rw [incenterCenter_eq_baryPoint, secondYffPoint_def, ← hb] at hXneY ⊢
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind ha2b hs2 hdsum_ne hXneY, baryDet3_apply]
    dsimp [d₂, d₃]; ring
  have hD_seg : D ∈ AffineMap.lineMap (T.points 1) (T.points 2) '' Set.Ioo (0 : ℝ) 1 := by
    rw [hDeq]; exact baryPoint_edge12_mem_openSegment hneg2 hneg3
  refine ⟨D, ⟨hD_line, hD_seg⟩, ?_⟩
  rintro D' ⟨hD'1, r, _, rfl⟩
  have hXneY' : baryPoint (T.points 0) (T.points 1) (T.points 2) (sideA T) (sideB T) (sideB T) ≠
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) := by
    simpa only [incenterCenter_eq_baryPoint, secondYffPoint_def, ← hb] using hXneY
  set c := baryCross (sideA T, sideB T, sideB T)
    ((sideA T - yffParam T) * (sideB T - yffParam T), yffParam T ^ 2,
      yffParam T * (sideA T - yffParam T))
  have hc2 : c.2.1 = d₃ := by
    dsimp [c, d₃]; rw [baryCross_snd_fst]; ring
  have hc3 : c.2.2 = -d₂ := by
    dsimp [c, d₂]; rw [baryCross_snd_snd]; ring
  have hL1 : baryLine hind c.1 c.2.1 c.2.2 = line[ℝ, incenterCenter T, secondYffPoint T] := by
    rw [incenterCenter_eq_baryPoint, secondYffPoint_def, ← hb]
    exact baryLine_baryCross_eq_line hind ha2b hs2 hXneY'
  have hL2 : baryLine hind (1 : ℝ) 0 0 = line[ℝ, T.points 1, T.points 2] := by
    have hBneC : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ≠
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 := by
      rw [baryPoint_zero_one_zero, baryPoint_zero_zero_one]
      exact T.independent.injective.ne (by decide)
    have hcBC : baryCross (0, (1 : ℝ), 0) (0, 0, 1) = (1, 0, 0) := by
      rw [baryCross_def]; ext <;> dsimp <;> ring
    have hBC := baryLine_baryCross_eq_line hind (by norm_num) (by norm_num) hBneC
    rwa [hcBC, baryPoint_zero_one_zero, baryPoint_zero_zero_one] at hBC
  have hnpar : ¬ AreBaryParallel c.1 c.2.1 c.2.2 1 0 0 := by
    rw [areBaryParallel_iff, baryDet3_apply, hc2, hc3]
    linarith
  have hinter := baryLine_inter_baryLine_eq_singleton hind hnpar
  have hD_eq : baryPoint (T.points 0) (T.points 1) (T.points 2)
      (baryCross (c.1, c.2.1, c.2.2) (1, 0, 0)).1
      (baryCross (c.1, c.2.1, c.2.2) (1, 0, 0)).2.1
      (baryCross (c.1, c.2.1, c.2.2) (1, 0, 0)).2.2 = D := by
    have hcr : baryCross (c.1, c.2.1, c.2.2) (1, 0, 0) = (0, -d₂, -d₃) := by
      rw [baryCross_def, hc2, hc3]; ext <;> dsimp <;> ring
    rw [hcr]; dsimp [D]
    simpa using baryPoint_smul (T.points 0) (T.points 1) (T.points 2)
      (by norm_num : (-1 : ℝ) ≠ 0) 0 d₂ d₃
  rw [hL1, hL2, hD_eq] at hinter
  have hmemBC : AffineMap.lineMap (T.points 1) (T.points 2) r ∈ line[ℝ, T.points 1, T.points 2] :=
    AffineMap.lineMap_mem_affineSpan_pair r (T.points 1) (T.points 2)
  have hmem : AffineMap.lineMap (T.points 1) (T.points 2) r ∈ ({D} : Set P) := by
    rw [← hinter]; exact ⟨hD'1, hmemBC⟩
  simpa using hmem

/-- Existence of the intersection point $D$ of $X_1 Y_2$ with side $BC$ in an isosceles right
triangle with right angle at $A$. -/
theorem isoscelesRight_exists_inter_incenterSecondYff_BC (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T) (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    ∃ D : P, D ∈ line[ℝ, incenterCenter T, secondYffPoint T] ∧
      D ∈ line[ℝ, T.points 1, T.points 2] := by
  obtain ⟨D, ⟨h1, r, _, rfl⟩, _⟩ :=
    isoscelesRight_existsUnique_inter_incenterSecondYff_BC T hb hA
  exact ⟨_, h1, AffineMap.lineMap_mem_affineSpan_pair r (T.points 1) (T.points 2)⟩

private lemma sq_add_sq_pos_of_lin_pos {s y c₁ c₂ : ℝ} (h : 0 < s * c₁ + y * c₂) :
    0 < s ^ 2 + y ^ 2 := by
  by_cases hs : s = 0
  · have hy : y ≠ 0 := fun hy ↦ by rw [hs, hy] at h; simp at h
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)

private lemma isoscelesRight_N1_red {a b u : ℝ}
    (ha2 : a ^ 2 = 2 * b ^ 2) (hcub : u ^ 3 = (a - u) * (b - u) * (b - u)) :
    (2 * b * ((a - u) * (b - u) - b * u) +
        ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u))) ^ 2 +
      ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) ^ 2 =
    b ^ 3 * (-a * b ^ 2 + 3 * a * b * u / 2 - 4 * a * u ^ 2 +
      3 * b ^ 3 + 3 * b ^ 2 * u - 8 * b * u ^ 2) := by
  linear_combination (3 * b ^ 4 / 2 + b ^ 3 * u - 9 * b ^ 2 * u ^ 2 / 2 + 2 * u ^ 4) * ha2 +
    (-a * b ^ 2 / 2 + 4 * a * b * u - b ^ 3 + 7 * b ^ 2 * u) * hcub

private lemma isoscelesRight_N2_red {a b u : ℝ}
    (ha2 : a ^ 2 = 2 * b ^ 2) (hcub : u ^ 3 = (a - u) * (b - u) * (b - u)) :
    ((a - u) * (b - u) + u ^ 2) ^ 2 + (u ^ 2) ^ 2 =
      b ^ 2 * (a * b / 2 + a * u / 4 + b ^ 2 / 2 - 3 * b * u / 2) := by
  linear_combination (b ^ 2 / 4 - b * u / 2 + u ^ 2 / 4) * ha2 +
    (-3 * a / 4 + b / 2 + 5 * u / 2) * hcub

/-- Theorem 9.1 (`isoscelesRight`): in an isosceles right triangle $ABC$ with right angle at $A$,
if $D$ is the intersection of $X_1 Y_2$ with side $BC$, then $\angle D Y_2 C = \angle C B X_8$. -/
theorem isoscelesRight_angle_D_secondYff_C (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T) (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2)
    {D : P} (hD₁ : D ∈ line[ℝ, incenterCenter T, secondYffPoint T])
    (hD₂ : D ∈ line[ℝ, T.points 1, T.points 2]) :
    ∠ D (secondYffPoint T) (T.points 2) = ∠ (T.points 2) (T.points 1) (nagelCenter T) := by
  have hind := triangle_affineIndependent T
  have ha := sideA_pos T; have hb0 := sideB_pos T; have hu := yffParam_pos T
  have ha2 := isoscelesRight_sideA_sq T hb hA; have hcub := yffParam_cubed T; rw [← hb] at hcub
  have hbu_lt := isoscelesRight_bu_gt_prod T hb hA; have hu_bds := isoscelesRight_u_bounds T hb hA
  have hS2_pos : (0 : ℝ) < _ := secondYffWeightSum_pos T
  have ha2b_pos : 0 < sideA T + 2 * sideB T := by positivity
  set a := sideA T; set b := sideB T; set u := yffParam T
  set S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
  have hsub1 := AffineSubspace.vsub_mem_direction hD₁
    (left_mem_affineSpan_pair ℝ (incenterCenter T) (secondYffPoint T))
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hsub1
  rcases hsub1 with ⟨s, hs⟩
  have hsub2 := AffineSubspace.vsub_mem_direction hD₂
    (left_mem_affineSpan_pair ℝ (T.points 1) (T.points 2))
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hsub2
  rcases hsub2 with ⟨r, hr⟩
  have hX1C : incenterCenter T -ᵥ T.points 2 = baryDisp (T.points 0) (T.points 1) (T.points 2)
      ((a + 2 * b)⁻¹ * a) ((a + 2 * b)⁻¹ * b) := by
    rw [isoscelesRight_incenter_vsub_C T hb, baryDisp_smul]
  have hY2C : secondYffPoint T -ᵥ T.points 2 = baryDisp (T.points 0) (T.points 1) (T.points 2)
      (S₂⁻¹ * ((a - u) * (b - u))) (S₂⁻¹ * u ^ 2) := by
    rw [isoscelesRight_secondYff_vsub_C T, baryDisp_smul]
  have hDC_2 : D -ᵥ T.points 2 = baryDisp (T.points 0) (T.points 1) (T.points 2) 0 (1 - r) := by
    rw [← vsub_add_vsub_cancel D (T.points 1) (T.points 2), ← hr, baryDisp_def,
      ← neg_vsub_eq_vsub_rev (T.points 1) (T.points 2)]; module
  have hDC_1 : D -ᵥ T.points 2 = baryDisp (T.points 0) (T.points 1) (T.points 2)
      ((a + 2 * b)⁻¹ * a + s * (S₂⁻¹ * ((a - u) * (b - u)) - (a + 2 * b)⁻¹ * a))
      ((a + 2 * b)⁻¹ * b + s * (S₂⁻¹ * u ^ 2 - (a + 2 * b)⁻¹ * b)) := by
    rw [← vsub_add_vsub_cancel D (incenterCenter T) (T.points 2), ← hs,
      ← vsub_sub_vsub_cancel_right (secondYffPoint T) (incenterCenter T) (T.points 2),
      hX1C, hY2C, baryDisp_def, baryDisp_def, baryDisp_def]; module
  have hcoeffA :
      (a + 2 * b)⁻¹ * a + s * (S₂⁻¹ * ((a - u) * (b - u)) - (a + 2 * b)⁻¹ * a) = 0 := by
    set c₁ := (a + 2 * b)⁻¹ * a + s * (S₂⁻¹ * ((a - u) * (b - u)) - (a + 2 * b)⁻¹ * a)
    set c₂ := (a + 2 * b)⁻¹ * b + s * (S₂⁻¹ * u ^ 2 - (a + 2 * b)⁻¹ * b) - (1 - r)
    have hlin := Fintype.linearIndependent_iff.mp
      (linearIndependent_vsub_right_of_affineIndependent hind) ![c₁, c₂]
    have heq := hDC_1.symm.trans hDC_2; rw [baryDisp_def, baryDisp_def] at heq
    have hz : (∑ i : Fin 2, ![c₁, c₂] i •
        ![T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2] i) = 0 := by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← sub_eq_zero.mpr heq]; dsimp [c₂]; module
    simpa using hlin hz 0
  have hs_gt_one : 1 < s := by
    have hdiff_pos : 0 < (a + 2 * b)⁻¹ * a - S₂⁻¹ * ((a - u) * (b - u)) := by
      rw [← sub_pos] at hbu_lt
      have hnum : a * S₂ - (a + 2 * b) * ((a - u) * (b - u)) =
          2 * b * (b * u - (a - u) * (b - u)) := by dsimp [S₂]; linear_combination u * ha2
      have hdiv : (a + 2 * b)⁻¹ * a - S₂⁻¹ * ((a - u) * (b - u)) =
          (2 * b * (b * u - (a - u) * (b - u))) / ((a + 2 * b) * S₂) := by
        field_simp [ha2b_pos.ne', hS2_pos.ne']; linarith
      rw [hdiv]; exact div_pos (mul_pos (mul_pos two_pos hb0) hbu_lt) (mul_pos ha2b_pos hS2_pos)
    have hs_eq : s = ((a + 2 * b)⁻¹ * a) / ((a + 2 * b)⁻¹ * a - S₂⁻¹ * ((a - u) * (b - u))) := by
      rw [eq_div_iff hdiff_pos.ne']; linear_combination -hcoeffA
    have hpos_term : 0 < S₂⁻¹ * ((a - u) * (b - u)) := by
      have := sideA_sub_yffParam_pos T; have := sideB_sub_yffParam_pos T; positivity
    rw [hs_eq, one_lt_div hdiff_pos]; linarith
  have hDY2 : D -ᵥ secondYffPoint T = (s - 1) • (secondYffPoint T -ᵥ incenterCenter T) := by
    rw [← vsub_sub_vsub_cancel_right D (secondYffPoint T) (incenterCenter T), ← hs]; module
  set x₁ := 2 * b * ((a - u) * (b - u) - b * u)
  set y₁ := (a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)
  have hDY2_w1 : D -ᵥ secondYffPoint T = ((s - 1) * ((a + 2 * b) * S₂)⁻¹) •
      baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁ := by
    rw [hDY2, isoscelesRight_secondYff_vsub_incenter T hb hA, smul_smul]
  have hCY2_w2 : T.points 2 -ᵥ secondYffPoint T =
      S₂⁻¹ • baryDisp (T.points 0) (T.points 1) (T.points 2) (-((a - u) * (b - u))) (-u ^ 2) := by
    rw [← neg_vsub_eq_vsub_rev (secondYffPoint T) (T.points 2), hY2C, ← neg_one_smul ℝ,
      baryDisp_smul]; simp
  have hCB_v1 : T.points 2 -ᵥ T.points 1 =
      (1 : ℝ) • baryDisp (T.points 0) (T.points 1) (T.points 2) 0 (-1) := by
    rw [one_smul, baryDisp_def, zero_smul, zero_add, neg_one_smul, neg_vsub_eq_vsub_rev]
  have hX8B_v2 : nagelCenter T -ᵥ T.points 1 =
      (a + 2 * b)⁻¹ • baryDisp (T.points 0) (T.points 1) (T.points 2) (2 * b - a) (-2 * b) := by
    have hsum8 : (sideB T + sideB T - sideA T) + (sideB T + sideA T - sideB T) +
        (sideA T + sideB T - sideB T) = a + 2 * b := by dsimp [a, b]; ring
    have hcB : (sideA T + 2 * sideB T)⁻¹ * (sideB T + sideA T - sideB T) =
        1 + (sideA T + 2 * sideB T)⁻¹ * (-2 * sideB T) := by
      apply mul_left_cancel₀ ha2b_pos.ne'
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha2b_pos.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ ha2b_pos.ne', one_mul, mul_one]; ring
    dsimp [a, b]
    rw [nagelCenter_def, ← hb, ← vsub_sub_vsub_cancel_right _ (T.points 1) (T.points 2),
      baryPoint_vsub_right _ _ _ _ (by rw [hsum8]; exact ha2b_pos.ne'), baryDisp_def, hsum8]
    simp only [vsub_self, smul_zero, add_zero]
    rw [show (sideA T + 2 * sideB T)⁻¹ * (sideB T + sideB T - sideA T) =
          (sideA T + 2 * sideB T)⁻¹ * (2 * sideB T - sideA T) by ring, hcB]; module
  set s₁ := x₁ + y₁; set s₂ := -((a - u) * (b - u)) + -u ^ 2
  set I₁ := s₁ * s₂ + y₁ * -u ^ 2; set N₁ := s₁ ^ 2 + y₁ ^ 2; set N₂ := s₂ ^ 2 + (-u ^ 2) ^ 2
  set I₁' := -a * b * u / 4 + a * u ^ 2 - b ^ 3 / 2 + 2 * b * u ^ 2
  set N₁' :=
    -a * b ^ 2 + 3 * a * b * u / 2 - 4 * a * u ^ 2 + 3 * b ^ 3 + 3 * b ^ 2 * u - 8 * b * u ^ 2
  set N₂' := a * b / 2 + a * u / 4 + b ^ 2 / 2 - 3 * b * u / 2
  have hI1_red : I₁ = b ^ 2 * I₁' := by
    dsimp [I₁, I₁', s₁, s₂, x₁, y₁]; linear_combination
      (-b ^ 3 / 4 + 3 * b * u ^ 2 / 4 - u ^ 3 / 2) * ha2 +
        (3 * a * b / 4 - 3 * a * u / 2 - 7 * b * u / 2) * hcub
  have hN1_red : N₁ = b ^ 3 * N₁' := isoscelesRight_N1_red ha2 hcub
  have hN2_red : N₂ = b ^ 2 * N₂' := by convert isoscelesRight_N2_red ha2 hcub using 2 <;> ring
  have hI1_pos : 0 < I₁ := by
    rw [hI1_red]; dsimp [I₁']; have := hu_bds.1
    have h4 : 0 < a * u * (4 * u - b) + 2 * b * (4 * u ^ 2 - b ^ 2) := by nlinarith
    exact mul_pos (sq_pos_of_pos hb0) (by linarith)
  refine isoscelesRight_angle_eq_of_baryDisp T hb hA
    (mul_pos (sub_pos.mpr hs_gt_one) (inv_pos.mpr (mul_pos ha2b_pos hS2_pos)))
    (inv_pos.mpr hS2_pos) zero_lt_one (inv_pos.mpr ha2b_pos)
    hDY2_w1 hCY2_w2 hCB_v1 hX8B_v2 hI1_pos (by nlinarith) (sq_add_sq_pos_of_lin_pos hI1_pos)
    (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hu.ne'))))
    (by positivity) (by positivity) ?_
  have hpoly' : 6 * I₁' ^ 2 - (3 * b + 2 * a) * N₁' * N₂' = 0 := by
    dsimp [I₁', N₁', N₂']; linear_combination
      (7 * a * b ^ 3 - 13 * a * b ^ 2 * u + 37 * a * b * u ^ 2 / 4 + 2 * a * u ^ 3 +
        3 * b ^ 4 / 2 - 17 * b ^ 3 * u / 2 + 41 * b ^ 2 * u ^ 2 / 4 - 8 * b * u ^ 3 + 6 * u ^ 4) *
        ha2 + (6 * a ^ 2 * b + 2 * a * b ^ 2 + 12 * a * b * u - 8 * b ^ 3 + 18 * b ^ 2 * u) * hcub
  have hpoly : 6 * b * I₁ ^ 2 - (3 * b + 2 * a) * N₁ * N₂ = 0 := by
    rw [hI1_red, hN1_red, hN2_red]; linear_combination b ^ 5 * hpoly'
  have hid_rhs : ((0 + -1) * (2 * b - a + -2 * b) + -1 * (-2 * b)) ^ 2 * (N₁ * N₂) -
        I₁ ^ 2 * (((0 + -1) ^ 2 + (-1) ^ 2) * ((2 * b - a + -2 * b) ^ 2 + (-2 * b) ^ 2)) =
      2 * b * ((3 * b + 2 * a) * N₁ * N₂ - 6 * b * I₁ ^ 2) +
        (N₁ * N₂ - 2 * I₁ ^ 2) * (a ^ 2 - 2 * b ^ 2) := by ring
  change I₁ ^ 2 * (((0 + -1) ^ 2 + (-1) ^ 2) * ((2 * b - a + -2 * b) ^ 2 + (-2 * b) ^ 2)) =
    ((0 + -1) * (2 * b - a + -2 * b) + -1 * (-2 * b)) ^ 2 * (N₁ * N₂)
  clear_value x₁ y₁ s₁ s₂ I₁ N₁ N₂ I₁' N₁' N₂'
  linear_combination -hid_rhs + 2 * b * hpoly - (N₁ * N₂ - 2 * I₁ ^ 2) * ha2

private lemma isoscelesRight_IB_red {a b u : ℝ} (ha2 : a ^ 2 = 2 * b ^ 2) :
    ((a - u) * (b - u) + u ^ 2) * (3 * b - a) + u ^ 2 * b =
      3 * a * b ^ 2 - 2 * a * b * u - 2 * a * u ^ 2 - 2 * b ^ 3 - b ^ 2 * u + 7 * b * u ^ 2 := by
  linear_combination (-b + u) * ha2

private lemma isoscelesRight_mittenpunkt_poly {a b u : ℝ}
    (ha2 : a ^ 2 = 2 * b ^ 2) (hcub : u ^ 3 = (a - u) * (b - u) * (b - u)) :
    ((2 * b * ((a - u) * (b - u) - b * u) +
          ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u))) * -(a + b) +
        ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) * -b) ^ 2 *
      ((((a - u) * (b - u) + u ^ 2) ^ 2 + (u ^ 2) ^ 2) * ((2 * b - a + b) ^ 2 + b ^ 2)) =
    (((a - u) * (b - u) + u ^ 2) * (3 * b - a) + u ^ 2 * b) ^ 2 *
      (((2 * b * ((a - u) * (b - u) - b * u) +
            ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u))) ^ 2 +
          ((a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)) ^ 2) *
        ((-a + -b) ^ 2 + (-b) ^ 2)) := by
  set x₁ := 2 * b * ((a - u) * (b - u) - b * u)
  set y₁ := (a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)
  set s₁ := x₁ + y₁; set s₂ := (a - u) * (b - u) + u ^ 2
  set IA := s₁ * -(a + b) + y₁ * -b; set IB := s₂ * (3 * b - a) + u ^ 2 * b
  set N₁ := s₁ ^ 2 + y₁ ^ 2; set N₂ := s₂ ^ 2 + (u ^ 2) ^ 2
  set NA := (-a + -b) ^ 2 + (-b) ^ 2; set NB := (2 * b - a + b) ^ 2 + b ^ 2
  set IA' := 5 * a * b * u - 5 * a * u ^ 2 - 2 * b ^ 3 + 6 * b ^ 2 * u - 6 * b * u ^ 2
  set N₁' :=
    -a * b ^ 2 + 3 * a * b * u / 2 - 4 * a * u ^ 2 + 3 * b ^ 3 + 3 * b ^ 2 * u - 8 * b * u ^ 2
  set N₂' := a * b / 2 + a * u / 4 + b ^ 2 / 2 - 3 * b * u / 2
  have hIA_red : IA = b * IA' := by
    dsimp [IA, IA', s₁, x₁, y₁]; linear_combination (-b ^ 2 + 2 * b * u - u ^ 2) * ha2
  have hN1_red : N₁ = b ^ 3 * N₁' := isoscelesRight_N1_red ha2 hcub
  have hN2_red : N₂ = b ^ 2 * N₂' := isoscelesRight_N2_red ha2 hcub
  have hIA2 : IA' ^ 2 = -13 * a * b ^ 5 + 115 * a * b ^ 4 * u / 2 - 66 * a * b ^ 3 * u ^ 2 -
      13 * b ^ 6 + 83 * b ^ 5 * u - 96 * b ^ 4 * u ^ 2 := by
    dsimp [IA']; linear_combination
      (15 * a * b ^ 3 - 30 * a * b ^ 2 * u + 15 * a * b * u ^ 2 - 17 * b ^ 4 / 2 +
        32 * b ^ 3 * u - 27 * b ^ 2 * u ^ 2 / 2 - 50 * b * u ^ 3 + 25 * u ^ 4) * ha2 +
      (15 * a ^ 2 * b - 17 * a * b ^ 2 / 2 + 30 * a * b * u - 43 * b ^ 3 + 43 * b ^ 2 * u) * hcub
  have hIB2 : IB ^ 2 = 7 * a * b ^ 5 / 2 + 45 * a * b ^ 4 * u / 4 + 3 * a * b ^ 3 * u ^ 2 -
      3 * b ^ 6 / 2 - 33 * b ^ 5 * u / 2 - 8 * b ^ 4 * u ^ 2 := by
    dsimp [IB, s₂]; rw [isoscelesRight_IB_red ha2]; linear_combination
      (-7 * a * b ^ 3 + 14 * a * b ^ 2 * u - 7 * a * b * u ^ 2 - 11 * b ^ 4 / 4 +
        9 * b ^ 3 * u / 2 - 23 * b ^ 2 * u ^ 2 / 4 + 8 * b * u ^ 3 + 4 * u ^ 4) * ha2 +
      (-7 * a ^ 2 * b - 47 * a * b ^ 2 / 4 - 14 * a * b * u + 59 * b ^ 3 / 2 + 57 * b ^ 2 * u / 2) *
        hcub
  have hA_part : b * IA' ^ 2 * N₂' * (12 * b ^ 2 - 6 * a * b) =
      177 * a * b ^ 10 - 183 * a * b ^ 9 * u - 99 * a * b ^ 8 * u ^ 2 / 2 +
        156 * b ^ 11 - 378 * b ^ 10 * u - 93 * b ^ 9 * u ^ 2 := by
    rw [hIA2]; dsimp [N₂']; linear_combination
      (39 * a * b ^ 8 - 153 * a * b ^ 7 * u + 447 * a * b ^ 6 * u ^ 2 / 4 + 99 * a * b ^ 5 * u ^ 3 +
        117 * b ^ 9 - 447 * b ^ 8 * u + 1545 * b ^ 7 * u ^ 2 / 2 - 648 * b ^ 6 * u ^ 3) * ha2 +
      (117 * a * b ^ 7 + 216 * b ^ 8) * hcub
  have hB_part : IB ^ 2 * N₁' * (4 * b ^ 2 + 2 * a * b) =
      177 * a * b ^ 10 - 183 * a * b ^ 9 * u - 99 * a * b ^ 8 * u ^ 2 / 2 +
        156 * b ^ 11 - 378 * b ^ 10 * u - 93 * b ^ 9 * u ^ 2 := by
    rw [hIB2]; dsimp [N₁']; linear_combination
      (21 * a * b ^ 8 - 68 * a * b ^ 7 * u + 111 * a * b ^ 6 * u ^ 2 / 4 - 81 * a * b ^ 5 * u ^ 3 -
        24 * a * b ^ 4 * u ^ 4 + 87 * b ^ 9 - 33 * b ^ 8 * u + 57 * b ^ 7 * u ^ 2 / 2 -
        216 * b ^ 6 * u ^ 3 - 32 * b ^ 5 * u ^ 4) * ha2 +
      (28 * a ^ 2 * b ^ 6 + 77 * a * b ^ 7 + 56 * a * b ^ 6 * u + 96 * b ^ 8 + 96 * b ^ 7 * u) *
        hcub
  rw [hIA_red, hN1_red, hN2_red,
    show NA = 2 * a * b + 4 * b ^ 2 by dsimp [NA]; linear_combination ha2,
    show NB = -6 * a * b + 12 * b ^ 2 by dsimp [NB]; linear_combination ha2]
  clear_value x₁ y₁ s₁ s₂ IA IB N₁ N₂ NA NB IA' N₁' N₂'
  linear_combination b ^ 3 * (hA_part - hB_part)

/-- Theorem 9.2 (`Mittenpunkt`): in an isosceles right triangle $ABC$ with right angle at $A$,
$\angle Y_2 X_1 C = \angle Y_2 C X_9$. -/
theorem isoscelesRight_angle_mittenpunkt (T : Affine.Triangle ℝ P)
    (hb : sideB T = sideC T) (hA : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2) :
    ∠ (secondYffPoint T) (incenterCenter T) (T.points 2) =
      ∠ (secondYffPoint T) (T.points 2) (mittenpunktCenter T) := by
  have ha := sideA_pos T; have hb0 := sideB_pos T; have hu := yffParam_pos T
  have ha2 := isoscelesRight_sideA_sq T hb hA; have hcub := yffParam_cubed T; rw [← hb] at hcub
  have hu_bds := isoscelesRight_u_bounds T hb hA
  have hS2_pos : (0 : ℝ) < _ := secondYffWeightSum_pos T
  have ha2b_pos : 0 < sideA T + 2 * sideB T := by positivity
  set a := sideA T; set b := sideB T; set u := yffParam T
  set S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
  have hba : b < a := by nlinarith
  have hS9_pos : 0 < 2 * b * (2 * a - b) := mul_pos (mul_pos two_pos hb0) (by linarith)
  set x₁ := 2 * b * ((a - u) * (b - u) - b * u)
  set y₁ := (a + b) * u ^ 2 - b * (a - u) * (b - u) - b * u * (a - u)
  have hCX1 : T.points 2 -ᵥ incenterCenter T =
      (a + 2 * b)⁻¹ • baryDisp (T.points 0) (T.points 1) (T.points 2) (-a) (-b) := by
    rw [← neg_vsub_eq_vsub_rev, isoscelesRight_incenter_vsub_C T hb, ← neg_one_smul ℝ,
      smul_comm, baryDisp_smul]; dsimp [a, b]; congr 2 <;> ring
  have hX9C : mittenpunktCenter T -ᵥ T.points 2 = (a * (2 * b * (2 * a - b))⁻¹) •
      baryDisp (T.points 0) (T.points 1) (T.points 2) (2 * b - a) b := by
    have hsum9 : sideA T * (sideB T + sideB T - sideA T) +
        sideB T * (sideB T + sideA T - sideB T) +
        sideB T * (sideA T + sideB T - sideB T) = 2 * b * (2 * a - b) := by
      dsimp [a, b]; linear_combination -ha2
    rw [mittenpunktCenter_def, ← hb,
      baryPoint_vsub_right _ _ _ _ (by rw [hsum9]; exact hS9_pos.ne'), baryDisp_def, hsum9]
    simp only [vsub_self, smul_zero, add_zero]
    rw [show (2 * b * (2 * a - b))⁻¹ * (sideA T * (sideB T + sideB T - sideA T)) =
          a * (2 * b * (2 * a - b))⁻¹ * (2 * b - a) by dsimp [a, b]; ring,
      show (2 * b * (2 * a - b))⁻¹ * (sideB T * (sideB T + sideA T - sideB T)) =
          a * (2 * b * (2 * a - b))⁻¹ * b by dsimp [a, b]; ring]; module
  have hIA_pos : 0 < (x₁ + y₁) * -(a + b) + y₁ * -b := by
    rw [show (x₁ + y₁) * -(a + b) + y₁ * -b = b * ((5 * a + 6 * b) * (u * (b - u)) - 2 * b ^ 3) by
      dsimp [x₁, y₁]; linear_combination (-b ^ 2 + 2 * b * u - u ^ 2) * ha2]
    have hlow : 12 / 49 * b ^ 2 < u * (b - u) := by
      have hp := mul_pos (by linarith [hu_bds.1] : 0 < u - 3 * b / 7)
        (by linarith [hu_bds.2] : 0 < 4 * b / 7 - u)
      linarith
    have ha75 : 7 * b / 5 < a := by nlinarith
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb0
    exact mul_pos hb0 (by nlinarith)
  have hIB_pos : 0 < ((a - u) * (b - u) + u ^ 2) * (3 * b - a) + u ^ 2 * b := by
    rw [isoscelesRight_IB_red ha2]; have hu1 := hu_bds.1; have hu2 := hu_bds.2
    have : 0 < 3 * b ^ 2 - 2 * b * u - 2 * u ^ 2 := by nlinarith
    nlinarith
  refine isoscelesRight_angle_eq_of_baryDisp T hb hA
    (inv_pos.mpr (mul_pos ha2b_pos hS2_pos)) (inv_pos.mpr ha2b_pos)
    (inv_pos.mpr hS2_pos) (mul_pos ha (inv_pos.mpr hS9_pos))
    (isoscelesRight_secondYff_vsub_incenter T hb hA) hCX1 (isoscelesRight_secondYff_vsub_C T) hX9C
    ?_ ?_ (sq_add_sq_pos_of_lin_pos (by convert hIA_pos using 2))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hb0.ne')))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sq_pos_of_pos hu)))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb0))
    (by convert isoscelesRight_mittenpunkt_poly ha2 hcub using 2 <;> ring)
  · convert hIA_pos using 2; ring
  · convert hIB_pos using 2; ring

end IsoscelesRightTriangles

end Papers.arxiv_2601_17881
