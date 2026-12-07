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
# Cevian Triangle Areas and the Yff Area Formula (Section 11)

Formalization of Section 11 (*Cevian Triangles*) of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), proving under
standard Lean axioms:

* Lemma 11.1 (The Common Angle Theorem): `commonAngleTriangleC`, `commonAngle_area_C`,
  `commonAngleTriangleA`, `commonAngle_area_A`, `commonAngleTriangleB`, `commonAngle_area_B`.
* Theorem 11.2 (`\label{thm:area}`, Area of Cevian Triangle): `cevianFeet_mem_cevians`,
  `cevianTriangle`, `cevianFoot_lengths`, `cevianTriangle_area`, `cevianTriangle_area_eq_sub`.
* Theorem 11.3 (Yff Area Formula): `yffCevianTriangle1`, `yffCevianTriangle2`,
  `yffCevianTriangle1_area`, `yffCevianTriangle2_area`, proving
  $[D_1 E_1 F_1] = [D_2 E_2 F_2] = u^3 / (2R)$.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 11, Lemma 11.1 (Common Angle Theorem): `commonAngle_area_C`, `commonAngle_area_A`,
    `commonAngle_area_B`.
  - Section 11, Theorem 11.2: `cevianTriangle`, `cevianTriangle_area`,
    `cevianTriangle_area_eq_sub`.
  - Section 11, Theorem 11.3 (Yff Area Formula): `yffCevianTriangle1`, `yffCevianTriangle2`,
    `yffCevianTriangle1_area`, `yffCevianTriangle2_area`.

## Formalization Notes
* `GeometricYff.tex:1119,1136` (Theorem 11.2 `\label{thm:area}` and its proof) prints
  `b_1 a_2 / (ac)` in the third subtracted term; the mathematically true formula uses
  `b_1 a_2 / (ab)` (matching the Common Angle Theorem applied at vertex $C$ and line 1166 in
  the proof of Theorem 11.3). `cevianTriangle_area` proves the sharp identity with `a * b`.
  See `README.md#formalization-notes`.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section CommonAngleTheorem

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem linearIndependent_vsub_edges (T : Affine.Triangle ℝ P)
    {i₀ i₁ i₂ : Fin 3} (h₁₀ : i₁ ≠ i₀) (h₂₀ : i₂ ≠ i₀) (h₁₂ : i₁ ≠ i₂) :
    LinearIndependent ℝ ![T.points i₁ -ᵥ T.points i₀, T.points i₂ -ᵥ T.points i₀] := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points i₀).mp T.independent
  let emb : Fin 2 ↪ {x : Fin 3 // x ≠ i₀} :=
    ⟨![⟨i₁, h₁₀⟩, ⟨i₂, h₂₀⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hcomp :
      ((fun x : {x : Fin 3 // x ≠ i₀} ↦ T.points x.1 -ᵥ T.points i₀) ∘ emb) =
        ![T.points i₁ -ᵥ T.points i₀, T.points i₂ -ᵥ T.points i₀] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hli.comp emb emb.injective

private theorem affineIndependent_of_vsub_smul {O Q₁ Q₂ X₁ X₂ : P}
    (hli : LinearIndependent ℝ ![X₁ -ᵥ O, X₂ -ᵥ O])
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hQ₁ : Q₁ -ᵥ O = r₁ • (X₁ -ᵥ O)) (hQ₂ : Q₂ -ᵥ O = r₂ • (X₂ -ᵥ O)) :
    AffineIndependent ℝ ![O, Q₁, Q₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![O, Q₁, Q₂] (0 : Fin 3),
    Fintype.linearIndependent_iff]
  rw [Fintype.linearIndependent_iff] at hli
  have huniv :
      (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  intro g hg
  have hg' : g ⟨1, by decide⟩ • (Q₁ -ᵥ O) + g ⟨2, by decide⟩ • (Q₂ -ᵥ O) = 0 := by
    rw [huniv, Finset.sum_pair (by decide)] at hg
    simpa using hg
  have hsum :
      ∑ i : Fin 2, ![g ⟨1, by decide⟩ * r₁, g ⟨2, by decide⟩ * r₂] i •
        ![X₁ -ᵥ O, X₂ -ᵥ O] i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul]
    rw [← hQ₁, ← hQ₂]
    exact hg'
  have hc := hli ![g ⟨1, by decide⟩ * r₁, g ⟨2, by decide⟩ * r₂] hsum
  intro i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exfalso; exact hk rfl
  · exact (mul_eq_zero.mp (by simpa using hc 0)).resolve_right hr₁
  · exact (mul_eq_zero.mp (by simpa using hc 1)).resolve_right hr₂
  · exfalso; omega

private theorem vsub_baryPoint_edge01 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z s t 0 -ᵥ X = (t / (s + t)) • (Y -ᵥ X) := by
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  conv_lhs => arg 2; rw [hX]
  conv_rhs => arg 2; arg 1; rw [hY]
  conv_rhs => arg 2; arg 2; rw [hX]
  have hs0 : s + t + 0 ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (s + t + 0)⁻¹ * s - (1 + 0 + 0)⁻¹ * 1 =
      t / (s + t) * ((0 + 1 + 0)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 1) := by field_simp [hst]; ring
  have hc2 : (s + t + 0)⁻¹ * t - (1 + 0 + 0)⁻¹ * 0 =
      t / (s + t) * ((0 + 1 + 0)⁻¹ * 1 - (1 + 0 + 0)⁻¹ * 0) := by field_simp [hst]; ring
  rw [hc1, hc2]; module

private theorem vsub_baryPoint_edge12 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z 0 s t -ᵥ Y = (t / (s + t)) • (Z -ᵥ Y) := by
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  conv_lhs => arg 2; rw [hY]
  conv_rhs => arg 2; arg 1; rw [hZ]
  conv_rhs => arg 2; arg 2; rw [hY]
  have hs0 : 0 + s + t ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (0 + s + t)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0 =
      t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0) := by ring
  have hc2 : (0 + s + t)⁻¹ * s - (0 + 1 + 0)⁻¹ * 1 =
      t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 1) := by field_simp [hst]; ring
  rw [hc1, hc2]; module

private theorem vsub_baryPoint_edge21 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z 0 t s -ᵥ Z = (t / (s + t)) • (Y -ᵥ Z) := by
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  conv_lhs => arg 2; rw [hZ]
  conv_rhs => arg 2; arg 1; rw [hY]
  conv_rhs => arg 2; arg 2; rw [hZ]
  have hs0 : 0 + t + s ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (0 + t + s)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0 =
      t / (s + t) * ((0 + 1 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) := by ring
  have hc2 : (0 + t + s)⁻¹ * t - (0 + 0 + 1)⁻¹ * 0 =
      t / (s + t) * ((0 + 1 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) := by field_simp [hst]; ring
  rw [hc1, hc2]; module

private theorem vsub_baryPoint_edge20 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z t 0 s -ᵥ Z = (t / (s + t)) • (X -ᵥ Z) := by
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  conv_lhs => arg 2; rw [hZ]
  conv_rhs => arg 2; arg 1; rw [hX]
  conv_rhs => arg 2; arg 2; rw [hZ]
  have hs0 : t + 0 + s ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (t + 0 + s)⁻¹ * t - (0 + 0 + 1)⁻¹ * 0 =
      t / (s + t) * ((1 + 0 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) := by field_simp [hst]; ring
  have hc2 : (t + 0 + s)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0 =
      t / (s + t) * ((1 + 0 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) := by ring
  rw [hc1, hc2]; module

private theorem vsub_baryPoint_edge02 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z s 0 t -ᵥ X = (t / (s + t)) • (Z -ᵥ X) := by
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  conv_lhs => arg 2; rw [hX]
  conv_rhs => arg 2; arg 1; rw [hZ]
  conv_rhs => arg 2; arg 2; rw [hX]
  have hs0 : s + 0 + t ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (s + 0 + t)⁻¹ * s - (1 + 0 + 0)⁻¹ * 1 =
      t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 1) := by field_simp [hst]; ring
  have hc2 : (s + 0 + t)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 0 =
      t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 0) := by ring
  rw [hc1, hc2]; module

private theorem vsub_baryPoint_edge10 {X Y Z : P} {s t : ℝ} (hst : s + t ≠ 0) :
    baryPoint X Y Z t s 0 -ᵥ Y = (t / (s + t)) • (X -ᵥ Y) := by
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  conv_lhs => arg 2; rw [hY]
  conv_rhs => arg 2; arg 1; rw [hX]
  conv_rhs => arg 2; arg 2; rw [hY]
  have hs0 : t + s + 0 ≠ 0 := by intro h0; apply hst; linarith
  rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
    baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
  have hc1 : (t + s + 0)⁻¹ * t - (0 + 1 + 0)⁻¹ * 0 =
      t / (s + t) * ((1 + 0 + 0)⁻¹ * 1 - (0 + 1 + 0)⁻¹ * 0) := by field_simp [hst]; ring
  have hc2 : (t + s + 0)⁻¹ * s - (0 + 1 + 0)⁻¹ * 1 =
      t / (s + t) * ((1 + 0 + 0)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 1) := by field_simp [hst]; ring
  rw [hc1, hc2]; module

/-- Affine independence of $(C, D, E)$ for interior points $D$ on $BC$ and $E$ on $CA$. -/
theorem commonAngle_affineIndependent_C (T : Affine.Triangle ℝ P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T) :
    AffineIndependent ℝ
      ![T.points 2,
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
        baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂] := by
  have _ := ha; have _ := hb
  refine affineIndependent_of_vsub_smul
    (linearIndependent_vsub_edges T (by decide) (by decide) (by decide))
    (div_ne_zero ha₂.ne' (by linarith)) (div_ne_zero hb₁.ne' (by linarith))
    (vsub_baryPoint_edge21 (by linarith)) (vsub_baryPoint_edge20 (by linarith))

/-- Corner triangle $\triangle CDE$ at vertex $C$ in the Common Angle Theorem (Lemma 11.1). -/
noncomputable def commonAngleTriangleC (T : Affine.Triangle ℝ P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T) : Affine.Triangle ℝ P :=
  ⟨![T.points 2,
     baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
     baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂],
   commonAngle_affineIndependent_C T ha₁ ha₂ ha hb₁ hb₂ hb⟩

/-- Definitional vertex vector unfolding of `commonAngleTriangleC`. -/
theorem commonAngleTriangleC_points (T : Affine.Triangle ℝ P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T) :
    (commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb).points =
      ![T.points 2,
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
        baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂] := by rfl

/-- Lemma 11.1 (The Common Angle Theorem) at vertex $C$:
$[CDE] = \frac{CE \cdot CD}{CA \cdot CB} [ABC]$. -/
theorem commonAngle_area_C (T : Affine.Triangle ℝ P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T) :
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂
    triangleArea (commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb) =
      (dist (T.points 2) E * dist (T.points 2) D / (sideB T * sideA T)) * triangleArea T := by
  intro D E
  have hT : commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb =
      ⟨![T.points 2, D, E], commonAngle_affineIndependent_C T ha₁ ha₂ ha hb₁ hb₂ hb⟩ := rfl
  have hang : ∠ D (T.points 2) E = ∠ (T.points 0) (T.points 2) (T.points 1) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
      vsub_baryPoint_edge21 (by linarith), vsub_baryPoint_edge20 (by linarith),
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos ha₂ (by linarith)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hb₁ (by linarith)),
      InnerProductGeometry.angle_comm]
  rw [hT, triangleArea_eq_half_sideB_sideC_sin_A, sideB_def, sideC_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rw [dist_comm E (T.points 2), hang, triangleArea_def]
  have ha_pos := sideA_pos T
  have hb_pos := sideB_pos T
  field_simp [ha_pos.ne', hb_pos.ne']

/-- Affine independence of $(A, F, E)$ for interior points $E$ on $CA$ and $F$ on $AB$. -/
theorem commonAngle_affineIndependent_A (T : Affine.Triangle ℝ P)
    {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    AffineIndependent ℝ
      ![T.points 0,
        baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0,
        baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂] := by
  have _ := hb; have _ := hc
  refine affineIndependent_of_vsub_smul
    (linearIndependent_vsub_edges T (by decide) (by decide) (by decide))
    (div_ne_zero hc₁.ne' (by linarith)) (div_ne_zero hb₂.ne' (by linarith))
    (vsub_baryPoint_edge01 (by linarith)) (vsub_baryPoint_edge02 (by linarith))

/-- Corner triangle $\triangle AFE$ at vertex $A$ in the Common Angle Theorem (Lemma 11.1). -/
noncomputable def commonAngleTriangleA (T : Affine.Triangle ℝ P)
    {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) : Affine.Triangle ℝ P :=
  ⟨![T.points 0,
     baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0,
     baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂],
   commonAngle_affineIndependent_A T hb₁ hb₂ hb hc₁ hc₂ hc⟩

/-- Definitional vertex vector unfolding of `commonAngleTriangleA`. -/
theorem commonAngleTriangleA_points (T : Affine.Triangle ℝ P)
    {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    (commonAngleTriangleA T hb₁ hb₂ hb hc₁ hc₂ hc).points =
      ![T.points 0,
        baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0,
        baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂] := by rfl

/-- Lemma 11.1 (The Common Angle Theorem) at vertex $A$:
$[AFE] = \frac{AF \cdot AE}{AB \cdot AC} [ABC]$. -/
theorem commonAngle_area_A (T : Affine.Triangle ℝ P)
    {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ = sideB T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0
    triangleArea (commonAngleTriangleA T hb₁ hb₂ hb hc₁ hc₂ hc) =
      (dist (T.points 0) F * dist (T.points 0) E / (sideC T * sideB T)) * triangleArea T := by
  intro E F
  have hang : ∠ F (T.points 0) E = ∠ (T.points 1) (T.points 0) (T.points 2) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
      vsub_baryPoint_edge01 (by linarith), vsub_baryPoint_edge02 (by linarith),
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hc₁ (by linarith)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hb₂ (by linarith))]
  rw [commonAngleTriangleA, triangleArea_eq_half_sideB_sideC_sin_A, sideB_def, sideC_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rw [dist_comm E (T.points 0), hang, triangleArea_eq_half_sideB_sideC_sin_A]
  have hb_pos := sideB_pos T
  have hc_pos := sideC_pos T
  field_simp [hb_pos.ne', hc_pos.ne']
  dsimp [F]
  ring

/-- Affine independence of $(B, D, F)$ for interior points $D$ on $BC$ and $F$ on $AB$. -/
theorem commonAngle_affineIndependent_B (T : Affine.Triangle ℝ P)
    {a₁ a₂ c₁ c₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    AffineIndependent ℝ
      ![T.points 1,
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
        baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0] := by
  have _ := ha; have _ := hc
  refine affineIndependent_of_vsub_smul
    (linearIndependent_vsub_edges T (by decide) (by decide) (by decide))
    (div_ne_zero ha₁.ne' (by linarith)) (div_ne_zero hc₂.ne' (by linarith))
    (vsub_baryPoint_edge12 (by linarith)) (vsub_baryPoint_edge10 (by linarith))

/-- Corner triangle $\triangle BDF$ at vertex $B$ in the Common Angle Theorem (Lemma 11.1). -/
noncomputable def commonAngleTriangleB (T : Affine.Triangle ℝ P)
    {a₁ a₂ c₁ c₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) : Affine.Triangle ℝ P :=
  ⟨![T.points 1,
     baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
     baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0],
   commonAngle_affineIndependent_B T ha₁ ha₂ ha hc₁ hc₂ hc⟩

/-- Definitional vertex vector unfolding of `commonAngleTriangleB`. -/
theorem commonAngleTriangleB_points (T : Affine.Triangle ℝ P)
    {a₁ a₂ c₁ c₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    (commonAngleTriangleB T ha₁ ha₂ ha hc₁ hc₂ hc).points =
      ![T.points 1,
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁,
        baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0] := by rfl

/-- Lemma 11.1 (The Common Angle Theorem) at vertex $B$:
$[BDF] = \frac{BD \cdot BF}{BC \cdot BA} [ABC]$. -/
theorem commonAngle_area_B (T : Affine.Triangle ℝ P)
    {a₁ a₂ c₁ c₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = sideA T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = sideC T) :
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0
    triangleArea (commonAngleTriangleB T ha₁ ha₂ ha hc₁ hc₂ hc) =
      (dist (T.points 1) D * dist (T.points 1) F / (sideA T * sideC T)) * triangleArea T := by
  intro D F
  have hang : ∠ D (T.points 1) F = ∠ (T.points 2) (T.points 1) (T.points 0) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
      vsub_baryPoint_edge12 (by linarith), vsub_baryPoint_edge10 (by linarith),
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos ha₁ (by linarith)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hc₂ (by linarith))]
  rw [commonAngleTriangleB, triangleArea_eq_half_sideB_sideC_sin_A, sideB_def, sideC_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rw [dist_comm F (T.points 1), hang, triangleArea_eq_half_sideC_sideA_sin_B]
  have ha_pos := sideA_pos T
  have hc_pos := sideC_pos T
  field_simp [ha_pos.ne', hc_pos.ne']
  dsimp [D]
  ring

end CommonAngleTheorem

section CevianTriangleArea

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- For an interior point $P_0 = \mathrm{bary}_{A, B, C}(w_A, w_B, w_C)$ ($w_A, w_B, w_C > 0$),
the cevians $AD, BE, CF$ through the side feet $D = (0 : w_B : w_C)$, $E = (w_A : 0 : w_C)$,
$F = (w_A : w_B : 0)$ all pass through $P_0$. -/
theorem cevianFeet_mem_cevians (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    let P₀ := baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wC
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0
    P₀ ∈ line[ℝ, T.points 0, D] ∧
      P₀ ∈ line[ℝ, T.points 1, E] ∧
      P₀ ∈ line[ℝ, T.points 2, F] := by
  intro P₀ D E F
  have hind := triangle_affineIndependent T
  have hsum : wA + wB + wC ≠ 0 := by linarith
  have hA0 : T.points 0 = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 :=
    (baryPoint_one_zero_zero _ _ _).symm
  have hB0 : T.points 1 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 :=
    (baryPoint_zero_one_zero _ _ _).symm
  have hC0 : T.points 2 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 :=
    (baryPoint_zero_zero_one _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp [P₀, D]; nth_rw 1 [hA0]
    have hne : baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 ≠
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, hk1, _, _⟩; norm_num at hk1
    rw [← baryLine_baryCross_eq_line hind (by norm_num) (by linarith) hne,
      baryPoint_mem_baryLine_iff hind hsum]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring
  · dsimp [P₀, E]; nth_rw 1 [hB0]
    have hne : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ≠
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, hk2, _⟩; norm_num at hk2
    rw [← baryLine_baryCross_eq_line hind (by norm_num) (by linarith) hne,
      baryPoint_mem_baryLine_iff hind hsum]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring
  · dsimp [P₀, F]; nth_rw 1 [hC0]
    have hne : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 ≠
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0 := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, _, hk3⟩; norm_num at hk3
    rw [← baryLine_baryCross_eq_line hind (by norm_num) (by linarith) hne,
      baryPoint_mem_baryLine_iff hind hsum]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring

/-- Affine independence of the cevian feet $(D, E, F)$ of an interior point with positive
barycentric weights $w_A, w_B, w_C > 0$. -/
theorem cevianTriangle_affineIndependent (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    AffineIndependent ℝ
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC,
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC,
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0] := by
  have hli := linearIndependent_vsub_edges T (i₀ := 2) (i₁ := 0) (i₂ := 1)
    (by decide) (by decide) (by decide)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  rw [Fintype.linearIndependent_iff] at hli
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set sA := wB + wC
  set sB := wC + wA
  set sC := wA + wB
  have hsA : sA ≠ 0 := by dsimp [sA]; linarith
  have hsB : sB ≠ 0 := by dsimp [sB]; linarith
  have hsC : sC ≠ 0 := by dsimp [sC]; linarith
  intro g hg
  have hED :
      baryPoint A B C wA 0 wC -ᵥ baryPoint A B C 0 wB wC =
        (sB⁻¹ * wA) • (A -ᵥ C) + (-sA⁻¹ * wB) • (B -ᵥ C) := by
    rw [baryPoint_vsub_baryPoint A B C (by dsimp [sB]; linarith) (by dsimp [sA]; linarith)]
    dsimp [sA, sB]; congr 1 <;> congr 1 <;> ring
  have hFD :
      baryPoint A B C wA wB 0 -ᵥ baryPoint A B C 0 wB wC =
        (sC⁻¹ * wA) • (A -ᵥ C) + (sC⁻¹ * wB - sA⁻¹ * wB) • (B -ᵥ C) := by
    rw [baryPoint_vsub_baryPoint A B C (by dsimp [sC]; linarith) (by dsimp [sA]; linarith)]
    dsimp [sA, sC]; congr 1 <;> congr 1 <;> ring
  have huniv :
      (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  have hg' :
      g ⟨1, by decide⟩ • (baryPoint A B C wA 0 wC -ᵥ baryPoint A B C 0 wB wC) +
        g ⟨2, by decide⟩ • (baryPoint A B C wA wB 0 -ᵥ baryPoint A B C 0 wB wC) = 0 := by
    rw [huniv, Finset.sum_pair (by decide)] at hg
    simpa using hg
  rw [hED, hFD] at hg'
  let c₀ := g ⟨1, by decide⟩ * (sB⁻¹ * wA) + g ⟨2, by decide⟩ * (sC⁻¹ * wA)
  let c₁ := g ⟨1, by decide⟩ * (-sA⁻¹ * wB) + g ⟨2, by decide⟩ * (sC⁻¹ * wB - sA⁻¹ * wB)
  have hsum : ∑ i : Fin 2, ![c₀, c₁] i • ![A -ᵥ C, B -ᵥ C] i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, c₀, c₁]
    rw [← hg']; module
  have hc := hli ![c₀, c₁] hsum
  have hc₀ : c₀ = 0 := by simpa using hc 0
  have hc₁ : c₁ = 0 := by simpa using hc 1
  have hg2 : 2 * wA * wB * wC * g ⟨2, by decide⟩ = 0 := by
    have hlin :
        sA * sB * sC * ((sB⁻¹ * wA) * c₁ - (-sA⁻¹ * wB) * c₀) =
          2 * wA * wB * wC * g ⟨2, by decide⟩ := by
      dsimp [c₀, c₁, sA, sB, sC]; field_simp [hsA, hsB, hsC]; ring
    rw [hc₀, hc₁] at hlin
    linarith
  have hg2_zero : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hg2).resolve_left (by positivity)
  have hg1_zero : g ⟨1, by decide⟩ = 0 := by
    have h0 : g ⟨1, by decide⟩ * (sB⁻¹ * wA) = 0 := by
      dsimp [c₀] at hc₀; rw [hg2_zero, zero_mul, add_zero] at hc₀; exact hc₀
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (inv_ne_zero hsB) hwA.ne')
  intro i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exfalso; exact hk rfl
  · exact hg1_zero
  · exact hg2_zero
  · exfalso; omega

/-- The cevian triangle $\triangle DEF$ of an interior point with barycentric weights
$(w_A, w_B, w_C)$ ($w_A, w_B, w_C > 0$). -/
noncomputable def cevianTriangle (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) : Affine.Triangle ℝ P :=
  ⟨![baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC,
     baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC,
     baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0],
   cevianTriangle_affineIndependent T hwA hwB hwC⟩

/-- Definitional vertex vector unfolding of `cevianTriangle`. -/
theorem cevianTriangle_points (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    (cevianTriangle T hwA hwB hwC).points =
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC,
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC,
        baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0] := by rfl

/-- Exact side-division lengths $a_1, a_2, b_1, b_2, c_1, c_2$ along $BC, CA, AB$ for the cevian
feet $D = (0 : w_B : w_C)$, $E = (w_A : 0 : w_C)$, $F = (w_A : w_B : 0)$. -/
theorem cevianFoot_lengths (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0
    dist (T.points 1) D = (wC / (wB + wC)) * sideA T ∧
      dist D (T.points 2) = (wB / (wB + wC)) * sideA T ∧
      dist (T.points 2) E = (wA / (wC + wA)) * sideB T ∧
      dist E (T.points 0) = (wC / (wC + wA)) * sideB T ∧
      dist (T.points 0) F = (wB / (wA + wB)) * sideC T ∧
      dist F (T.points 1) = (wA / (wA + wB)) * sideC T := by
  intro D E F
  have hsA : 0 < wB + wC := by linarith
  have hsB : 0 < wC + wA := by linarith
  have hsC : 0 < wA + wB := by linarith
  have hD : D = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC := rfl
  have hE : E = baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC := rfl
  have hF : F = baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm_vsub V, hD, vsub_baryPoint_edge12 hsA.ne', norm_smul,
      Real.norm_of_nonneg (div_nonneg hwC.le hsA.le), ← dist_eq_norm_vsub V, dist_comm, ← sideA_def]
  · rw [dist_eq_norm_vsub V, hD, vsub_baryPoint_edge21 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hwB.le (by linarith)),
      ← dist_eq_norm_vsub V, ← sideA_def, add_comm wC wB]
  · rw [dist_comm, dist_eq_norm_vsub V, hE, vsub_baryPoint_edge20 (by linarith), norm_smul,
      Real.norm_of_nonneg (div_nonneg hwA.le (by linarith)),
      ← dist_eq_norm_vsub V, dist_comm, ← sideB_def]
  · rw [dist_eq_norm_vsub V, hE, vsub_baryPoint_edge02 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hwC.le (by linarith)),
      ← dist_eq_norm_vsub V, ← sideB_def, add_comm wA wC]
  · rw [dist_comm, dist_eq_norm_vsub V, hF, vsub_baryPoint_edge01 hsC.ne', norm_smul,
      Real.norm_of_nonneg (div_nonneg hwB.le hsC.le), ← dist_eq_norm_vsub V, dist_comm, ← sideC_def]
  · rw [dist_eq_norm_vsub V, hF, vsub_baryPoint_edge10 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hwA.le (by linarith)),
      ← dist_eq_norm_vsub V, ← sideC_def, add_comm wB wA]

private theorem four_mul_triangleArea_sq_eq_gram_C (T : Affine.Triangle ℝ P) :
    4 * triangleArea T ^ 2 =
      ‖T.points 0 -ᵥ T.points 2‖ ^ 2 * ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
        ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ ^ 2 := by
  have h16 := sixteen_mul_triangleArea_sq T
  rw [heronPoly16_apply, sideA_def, sideB_def, sideC_def,
    dist_eq_norm_vsub V (T.points 1) (T.points 2),
    dist_eq_norm_vsub V (T.points 2) (T.points 0),
    dist_eq_norm_vsub V (T.points 0) (T.points 1)] at h16
  have hbc : ‖T.points 2 -ᵥ T.points 0‖ = ‖T.points 0 -ᵥ T.points 2‖ := by
    rw [← neg_vsub_eq_vsub_rev, norm_neg]
  have hsub : (T.points 0 -ᵥ T.points 2) - (T.points 1 -ᵥ T.points 2) =
      T.points 0 -ᵥ T.points 1 := vsub_sub_vsub_cancel_right _ _ _
  have hcos : ‖T.points 0 -ᵥ T.points 1‖ ^ 2 =
      ‖T.points 0 -ᵥ T.points 2‖ ^ 2 + ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
        2 * ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ := by
    rw [← hsub, norm_sub_sq_real]; ring
  rw [show ‖T.points 0 -ᵥ T.points 1‖ ^ 4 = (‖T.points 0 -ᵥ T.points 1‖ ^ 2) ^ 2 by ring,
    hbc, hcos] at h16
  linarith [show 4 * (‖T.points 0 -ᵥ T.points 2‖ ^ 2 * ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
      ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ ^ 2) =
    2 * ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * ‖T.points 0 -ᵥ T.points 2‖ ^ 2 +
      2 * ‖T.points 0 -ᵥ T.points 2‖ ^ 2 *
        (‖T.points 0 -ᵥ T.points 2‖ ^ 2 + ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
          2 * ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ) +
      2 * (‖T.points 0 -ᵥ T.points 2‖ ^ 2 + ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
          2 * ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ) *
        ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
      ‖T.points 1 -ᵥ T.points 2‖ ^ 4 - ‖T.points 0 -ᵥ T.points 2‖ ^ 4 -
      (‖T.points 0 -ᵥ T.points 2‖ ^ 2 + ‖T.points 1 -ᵥ T.points 2‖ ^ 2 -
        2 * ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫_ℝ) ^ 2 by ring]

private theorem gram_det_linear_comb (e₁ e₂ : V) (p₁ q₁ p₂ q₂ : ℝ) :
    ‖p₁ • e₁ + q₁ • e₂‖ ^ 2 * ‖p₂ • e₁ + q₂ • e₂‖ ^ 2 -
        ⟪p₁ • e₁ + q₁ • e₂, p₂ • e₁ + q₂ • e₂⟫_ℝ ^ 2 =
      (p₁ * q₂ - q₁ * p₂) ^ 2 * (‖e₁‖ ^ 2 * ‖e₂‖ ^ 2 - ⟪e₁, e₂⟫_ℝ ^ 2) := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm e₂ e₁]
  ring

/-- Theorem 11.2 (`\label{thm:area}`, Area of Cevian Triangle):
$[DEF] = \left(1 - \frac{c_1 b_2}{bc} - \frac{a_1 c_2}{ca} - \frac{b_1 a_2}{ab}\right) K$
(with the sharp denominator `a * b` in the third term; see `README.md#formalization-notes`). -/
theorem cevianTriangle_area (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0
    let a₁ := dist (T.points 1) D
    let a₂ := dist D (T.points 2)
    let b₁ := dist (T.points 2) E
    let b₂ := dist E (T.points 0)
    let c₁ := dist (T.points 0) F
    let c₂ := dist F (T.points 1)
    triangleArea (cevianTriangle T hwA hwB hwC) =
      (1 - (c₁ * b₂) / (sideB T * sideC T) - (a₁ * c₂) / (sideC T * sideA T) -
        (b₁ * a₂) / (sideA T * sideB T)) * triangleArea T := by
  intro D E F a₁ a₂ b₁ b₂ c₁ c₂
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩ := cevianFoot_lengths T hwA hwB hwC
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hsA : 0 < wB + wC := by linarith
  have hsB : 0 < wC + wA := by linarith
  have hsC : 0 < wA + wB := by linarith
  have hfactor :
      1 - (c₁ * b₂) / (sideB T * sideC T) - (a₁ * c₂) / (sideC T * sideA T) -
        (b₁ * a₂) / (sideA T * sideB T) =
      (2 * wA * wB * wC) / ((wB + wC) * (wC + wA) * (wA + wB)) := by
    dsimp [a₁, a₂, b₁, b₂, c₁, c₂]
    rw [ha₁, ha₂, hb₁, hb₂, hc₁, hc₂]
    field_simp [ha.ne', hb.ne', hc.ne', hsA.ne', hsB.ne', hsC.ne']
    ring
  rw [hfactor]
  have hT_pos : 0 < triangleArea (cevianTriangle T hwA hwB hwC) := triangleArea_pos _
  have hrhs_pos :
      0 < (2 * wA * wB * wC) / ((wB + wC) * (wC + wA) * (wA + wB)) * triangleArea T := by
    have := triangleArea_pos T; positivity
  set T' := cevianTriangle T hwA hwB hwC
  set sA := wB + wC
  set sB := wC + wA
  set sC := wA + wB
  have hDF : T'.points 0 -ᵥ T'.points 2 =
      (-sC⁻¹ * wA) • (T.points 0 -ᵥ T.points 2) +
        (sA⁻¹ * wB - sC⁻¹ * wB) • (T.points 1 -ᵥ T.points 2) := by
    change D -ᵥ F = _; dsimp [D, F]
    rw [baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2)
      (by dsimp [sA]; linarith) (by dsimp [sC]; linarith)]
    dsimp [sA, sC]; congr 1 <;> congr 1 <;> ring
  have hEF : T'.points 1 -ᵥ T'.points 2 =
      (sB⁻¹ * wA - sC⁻¹ * wA) • (T.points 0 -ᵥ T.points 2) +
        (-sC⁻¹ * wB) • (T.points 1 -ᵥ T.points 2) := by
    change E -ᵥ F = _; dsimp [E, F]
    rw [baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2)
      (by dsimp [sB]; linarith) (by dsimp [sC]; linarith)]
    dsimp [sB, sC]; congr 1 <;> congr 1 <;> ring
  have hdet :
      (-sC⁻¹ * wA) * (-sC⁻¹ * wB) - (sA⁻¹ * wB - sC⁻¹ * wB) * (sB⁻¹ * wA - sC⁻¹ * wA) =
        (2 * wA * wB * wC) / (sA * sB * sC) := by
    dsimp [sA, sB, sC]; field_simp [hsA.ne', hsB.ne', hsC.ne']; ring
  have hsq :
      triangleArea T' ^ 2 =
        ((2 * wA * wB * wC) / (sA * sB * sC) * triangleArea T) ^ 2 := by
    have h4' := four_mul_triangleArea_sq_eq_gram_C T'
    have h4 := four_mul_triangleArea_sq_eq_gram_C T
    rw [hDF, hEF, gram_det_linear_comb, hdet, ← h4] at h4'
    linarith [show ((2 * wA * wB * wC) / (sA * sB * sC)) ^ 2 * (4 * triangleArea T ^ 2) =
      4 * ((2 * wA * wB * wC) / (sA * sB * sC) * triangleArea T) ^ 2 by ring]
  nlinarith

/-- Corner-area decomposition $[DEF] = [ABC] - [AFE] - [BDF] - [CED]$ of Theorem 11.2 via the
Common Angle Theorem (Lemma 11.1). -/
theorem cevianTriangle_area_eq_sub (T : Affine.Triangle ℝ P)
    {wA wB wC : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hwC : 0 < wC) :
    let D := baryPoint (T.points 0) (T.points 1) (T.points 2) 0 wB wC
    let E := baryPoint (T.points 0) (T.points 1) (T.points 2) wA 0 wC
    let F := baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB 0
    let a₁ := dist (T.points 1) D
    let a₂ := dist D (T.points 2)
    let b₁ := dist (T.points 2) E
    let b₂ := dist E (T.points 0)
    let c₁ := dist (T.points 0) F
    let c₂ := dist F (T.points 1)
    have ha₁ : 0 < a₁ := by
      have := (cevianFoot_lengths T hwA hwB hwC).1
      have ha := sideA_pos T; dsimp [a₁, D]; rw [this]; positivity
    have ha₂ : 0 < a₂ := by
      have := (cevianFoot_lengths T hwA hwB hwC).2.1
      have ha := sideA_pos T; dsimp [a₂, D]; rw [this]; positivity
    have ha : a₁ + a₂ = sideA T := by
      obtain ⟨h1, h2, _⟩ := cevianFoot_lengths T hwA hwB hwC
      dsimp [a₁, a₂, D]; rw [h1, h2]; field_simp [(by linarith : wB + wC ≠ 0)]; ring
    have hb₁ : 0 < b₁ := by
      have := (cevianFoot_lengths T hwA hwB hwC).2.2.1
      have hb := sideB_pos T; dsimp [b₁, E]; rw [this]; positivity
    have hb₂ : 0 < b₂ := by
      have := (cevianFoot_lengths T hwA hwB hwC).2.2.2.1
      have hb := sideB_pos T; dsimp [b₂, E]; rw [this]; positivity
    have hb : b₁ + b₂ = sideB T := by
      obtain ⟨_, _, h1, h2, _⟩ := cevianFoot_lengths T hwA hwB hwC
      dsimp [b₁, b₂, E]; rw [h1, h2]; field_simp [(by linarith : wC + wA ≠ 0)]; ring
    have hc₁ : 0 < c₁ := by
      have := (cevianFoot_lengths T hwA hwB hwC).2.2.2.2.1
      have hc := sideC_pos T; dsimp [c₁, F]; rw [this]; positivity
    have hc₂ : 0 < c₂ := by
      have := (cevianFoot_lengths T hwA hwB hwC).2.2.2.2.2
      have hc := sideC_pos T; dsimp [c₂, F]; rw [this]; positivity
    have hc : c₁ + c₂ = sideC T := by
      obtain ⟨_, _, _, _, h1, h2⟩ := cevianFoot_lengths T hwA hwB hwC
      dsimp [c₁, c₂, F]; rw [h1, h2]; field_simp [(by linarith : wA + wB ≠ 0)]; ring
    triangleArea (cevianTriangle T hwA hwB hwC) =
      triangleArea T -
        triangleArea (commonAngleTriangleA T hb₁ hb₂ hb hc₁ hc₂ hc) -
        triangleArea (commonAngleTriangleB T ha₁ ha₂ ha hc₁ hc₂ hc) -
        triangleArea (commonAngleTriangleC T ha₁ ha₂ ha hb₁ hb₂ hb) := by
  intro D E F a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₂ ha hb₁ hb₂ hb hc₁ hc₂ hc
  have hD : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 a₂ a₁ = D := by
    obtain ⟨h1, h2, _⟩ := cevianFoot_lengths T hwA hwB hwC
    have ha_pos := sideA_pos T
    have hratio : sideA T / (wB + wC) ≠ 0 := div_ne_zero ha_pos.ne' (by linarith)
    dsimp [D, a₁, a₂]; rw [h1, h2]; symm; rw [← baryPoint_smul _ _ _ hratio]
    congr 1
    · ring
    · field_simp [(by linarith : wB + wC ≠ 0)]
    · field_simp [(by linarith : wB + wC ≠ 0)]
  have hE : baryPoint (T.points 0) (T.points 1) (T.points 2) b₁ 0 b₂ = E := by
    obtain ⟨_, _, h1, h2, _⟩ := cevianFoot_lengths T hwA hwB hwC
    have hb_pos := sideB_pos T
    have hratio : sideB T / (wC + wA) ≠ 0 := div_ne_zero hb_pos.ne' (by linarith)
    dsimp [E, b₁, b₂]; rw [h1, h2]; symm; rw [← baryPoint_smul _ _ _ hratio]
    congr 1
    · field_simp [(by linarith : wC + wA ≠ 0)]
    · ring
    · field_simp [(by linarith : wC + wA ≠ 0)]
  have hF : baryPoint (T.points 0) (T.points 1) (T.points 2) c₂ c₁ 0 = F := by
    obtain ⟨_, _, _, _, h1, h2⟩ := cevianFoot_lengths T hwA hwB hwC
    have hc_pos := sideC_pos T
    have hratio : sideC T / (wA + wB) ≠ 0 := div_ne_zero hc_pos.ne' (by linarith)
    dsimp [F, c₁, c₂]; rw [h1, h2]; symm; rw [← baryPoint_smul _ _ _ hratio]
    congr 1
    · field_simp [(by linarith : wA + wB ≠ 0)]
    · field_simp [(by linarith : wA + wB ≠ 0)]
    · ring
  have hA := commonAngle_area_A T hb₁ hb₂ hb hc₁ hc₂ hc
  have hB := commonAngle_area_B T ha₁ ha₂ ha hc₁ hc₂ hc
  have hC := commonAngle_area_C T ha₁ ha₂ ha hb₁ hb₂ hb
  dsimp only at hA hB hC
  rw [hE, hF] at hA
  rw [hD, hF] at hB
  rw [hD, hE] at hC
  rw [cevianTriangle_area T hwA hwB hwC, hA, hB, hC]
  dsimp [a₁, a₂, b₁, b₂, c₁, c₂, D, E, F]
  simp only [dist_comm]
  ring

end CevianTriangleArea

section YffAreaFormula

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem yffSide1_baryPoint_eq (T : Affine.Triangle ℝ P) :
    baryPoint (T.points 0) (T.points 1) (T.points 2)
        0 ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T * (sideB T - yffParam T)) = yffSideD1 T ∧
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (yffParam T ^ 2) 0 (yffParam T * (sideB T - yffParam T)) = yffSideE1 T ∧
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T)) 0 = yffSideF1 T := by
  have hu := yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have hcub := yffParam_cubed T
  refine ⟨?_, ?_, ?_⟩
  · rw [yffSideD1_def]; symm; rw [← baryPoint_smul _ _ _ hbu.ne']; congr 1 <;> ring
  · rw [yffSideE1_def]; symm; rw [← baryPoint_smul _ _ _ hu.ne']; congr 1 <;> ring
  · have h1 :
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((sideC T - yffParam T) * (yffParam T ^ 2))
          ((sideC T - yffParam T) * ((sideA T - yffParam T) * (sideB T - yffParam T)))
          ((sideC T - yffParam T) * 0) =
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (yffParam T ^ 2 * (sideC T - yffParam T))
          (yffParam T ^ 2 * yffParam T)
          (yffParam T ^ 2 * 0) := by
      congr 1
      · ring
      · linear_combination -hcub
      · ring
    rw [baryPoint_smul _ _ _ hcu.ne', baryPoint_smul _ _ _ (pow_ne_zero 2 hu.ne'),
      ← yffSideF1_def] at h1
    exact h1

private theorem yffSide2_baryPoint_eq (T : Affine.Triangle ℝ P) :
    baryPoint (T.points 0) (T.points 1) (T.points 2)
        0 (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) = yffSideD2 T ∧
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((sideA T - yffParam T) * (sideB T - yffParam T)) 0
        (yffParam T * (sideA T - yffParam T)) = yffSideE2 T ∧
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T ^ 2) 0 = yffSideF2 T := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have hcub := yffParam_cubed T
  refine ⟨?_, ?_, ?_⟩
  · rw [yffSideD2_def]; symm; rw [← baryPoint_smul _ _ _ hu.ne']; congr 1 <;> ring
  · rw [yffSideE2_def]; symm; rw [← baryPoint_smul _ _ _ hau.ne']; congr 1 <;> ring
  · have h1 :
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((sideC T - yffParam T) * ((sideA T - yffParam T) * (sideB T - yffParam T)))
          ((sideC T - yffParam T) * (yffParam T ^ 2))
          ((sideC T - yffParam T) * 0) =
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (yffParam T ^ 2 * yffParam T)
          (yffParam T ^ 2 * (sideC T - yffParam T))
          (yffParam T ^ 2 * 0) := by
      congr 1
      · linear_combination -hcub
      · ring
      · ring
    rw [baryPoint_smul _ _ _ hcu.ne', baryPoint_smul _ _ _ (pow_ne_zero 2 hu.ne'),
      ← yffSideF2_def] at h1
    exact h1

/-- Affine independence of the first Yff cevian vertices $(D_1, E_1, F_1)$. -/
theorem yffCevianTriangle1_affineIndependent (T : Affine.Triangle ℝ P) :
    AffineIndependent ℝ ![yffSideD1 T, yffSideE1 T, yffSideF1 T] := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hind := cevianTriangle_affineIndependent T (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu)
  obtain ⟨hD, hE, hF⟩ := yffSide1_baryPoint_eq T
  have hvec :
      ![baryPoint (T.points 0) (T.points 1) (T.points 2) 0
          ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T * (sideB T - yffParam T)),
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (yffParam T ^ 2) 0 (yffParam T * (sideB T - yffParam T)),
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T)) 0] =
      ![yffSideD1 T, yffSideE1 T, yffSideF1 T] := by
    ext i; fin_cases i <;> simp [hD, hE, hF]
  rwa [hvec] at hind

/-- The first Yff cevian triangle $\triangle D_1 E_1 F_1$. -/
noncomputable def yffCevianTriangle1 (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P :=
  ⟨![yffSideD1 T, yffSideE1 T, yffSideF1 T], yffCevianTriangle1_affineIndependent T⟩

/-- Definitional vertex vector unfolding of `yffCevianTriangle1`. -/
theorem yffCevianTriangle1_points (T : Affine.Triangle ℝ P) :
    (yffCevianTriangle1 T).points = ![yffSideD1 T, yffSideE1 T, yffSideF1 T] := by rfl

/-- Affine independence of the second Yff cevian vertices $(D_2, E_2, F_2)$. -/
theorem yffCevianTriangle2_affineIndependent (T : Affine.Triangle ℝ P) :
    AffineIndependent ℝ ![yffSideD2 T, yffSideE2 T, yffSideF2 T] := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hind := cevianTriangle_affineIndependent T (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau)
  obtain ⟨hD, hE, hF⟩ := yffSide2_baryPoint_eq T
  have hvec :
      ![baryPoint (T.points 0) (T.points 1) (T.points 2)
          0 (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)),
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((sideA T - yffParam T) * (sideB T - yffParam T)) 0 (yffParam T * (sideA T - yffParam T)),
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((sideA T - yffParam T) * (sideB T - yffParam T)) (yffParam T ^ 2) 0] =
      ![yffSideD2 T, yffSideE2 T, yffSideF2 T] := by
    ext i; fin_cases i <;> simp [hD, hE, hF]
  rwa [hvec] at hind

/-- The second Yff cevian triangle $\triangle D_2 E_2 F_2$. -/
noncomputable def yffCevianTriangle2 (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P :=
  ⟨![yffSideD2 T, yffSideE2 T, yffSideF2 T], yffCevianTriangle2_affineIndependent T⟩

/-- Definitional vertex vector unfolding of `yffCevianTriangle2`. -/
theorem yffCevianTriangle2_points (T : Affine.Triangle ℝ P) :
    (yffCevianTriangle2 T).points = ![yffSideD2 T, yffSideE2 T, yffSideF2 T] := by rfl

/-- Theorem 11.3 (Yff Area Formula) for the first Yff cevian triangle:
$[D_1 E_1 F_1] = \frac{u^3}{2R}$. -/
theorem yffCevianTriangle1_area (T : Affine.Triangle ℝ P) :
    triangleArea (yffCevianTriangle1 T) = yffParam T ^ 3 / (2 * T.circumradius) := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcub := yffParam_cubed T
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hK := triangleArea_pos T
  have hR := circumradius_eq_prod_sides_div_four_area T
  obtain ⟨hAF1, hBD1, hCE1, _, _, _⟩ := yffSide_lengths T
  have harea := cevianTriangle_area T (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu)
  dsimp only at harea
  obtain ⟨hD, hE, hF⟩ := yffSide1_baryPoint_eq T
  have hT_eq : cevianTriangle T (pow_pos hu 2) (mul_pos hau hbu) (mul_pos hu hbu) =
      yffCevianTriangle1 T := by
    ext i; fin_cases i <;> simp [cevianTriangle, yffCevianTriangle1, hD, hE, hF]
  rw [hT_eq, hD, hE, hF] at harea
  have hD1C : dist (yffSideD1 T) (T.points 2) = sideA T - yffParam T := by
    rw [yffSideD1_def, dist_eq_norm_vsub V,
      vsub_baryPoint_edge21 (by linarith), norm_smul,
      Real.norm_of_nonneg (div_nonneg hau.le (by linarith)), ← dist_eq_norm_vsub V,
      ← sideA_def]
    field_simp [ha.ne']; ring
  have hE1A : dist (yffSideE1 T) (T.points 0) = sideB T - yffParam T := by
    rw [dist_comm, yffSideE1_def, dist_comm, dist_eq_norm_vsub V,
      vsub_baryPoint_edge02 (by linarith), norm_smul,
      Real.norm_of_nonneg (div_nonneg hbu.le (by linarith)), ← dist_eq_norm_vsub V,
      ← sideB_def]
    field_simp [hb.ne']; ring
  have hF1B : dist (yffSideF1 T) (T.points 1) = sideC T - yffParam T := by
    have hcu := sideC_sub_yffParam_pos T
    rw [dist_comm, yffSideF1_def, dist_comm, dist_eq_norm_vsub V,
      vsub_baryPoint_edge10 (by linarith), norm_smul,
      Real.norm_of_nonneg (div_nonneg hcu.le (by linarith)), ← dist_eq_norm_vsub V,
      ← sideC_def]
    field_simp [hc.ne']; ring
  rw [hAF1, hBD1, hCE1, hD1C, hE1A, hF1B] at harea
  rw [harea, hR]
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set u := yffParam T
  have halg :
      1 - u * (b - u) / (b * c) - u * (c - u) / (c * a) - u * (a - u) / (a * b) =
        (2 * u ^ 3) / (a * b * c) := by
    have hnum :
        a * b * c - a * u * (b - u) - b * u * (c - u) - c * u * (a - u) = 2 * u ^ 3 := by
      linear_combination -hcub
    field_simp [ha.ne', hb.ne', hc.ne']
    linarith
  rw [halg]
  field_simp [ha.ne', hb.ne', hc.ne', hK.ne']
  ring

/-- Theorem 11.3 (Yff Area Formula) for the second Yff cevian triangle:
$[D_2 E_2 F_2] = \frac{u^3}{2R}$. -/
theorem yffCevianTriangle2_area (T : Affine.Triangle ℝ P) :
    triangleArea (yffCevianTriangle2 T) = yffParam T ^ 3 / (2 * T.circumradius) := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have hcub := yffParam_cubed T
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hK := triangleArea_pos T
  have hR := circumradius_eq_prod_sides_div_four_area T
  obtain ⟨_, _, _, hAE2, hBF2, hCD2⟩ := yffSide_lengths T
  have harea := cevianTriangle_area T (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau)
  dsimp only at harea
  obtain ⟨hD, hE, hF⟩ := yffSide2_baryPoint_eq T
  have hT_eq : cevianTriangle T (mul_pos hau hbu) (pow_pos hu 2) (mul_pos hu hau) =
      yffCevianTriangle2 T := by
    ext i; fin_cases i <;> simp [cevianTriangle, yffCevianTriangle2, hD, hE, hF]
  rw [hT_eq, hD, hE, hF] at harea
  have hBD2 : dist (T.points 1) (yffSideD2 T) = sideA T - yffParam T := by
    rw [yffSideD2_def, dist_comm, dist_eq_norm_vsub V, vsub_baryPoint_edge12 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hau.le (by linarith)), ← dist_eq_norm_vsub V,
      dist_comm, ← sideA_def]
    field_simp [ha.ne']; ring
  have hCE2 : dist (T.points 2) (yffSideE2 T) = sideB T - yffParam T := by
    rw [yffSideE2_def, dist_comm, dist_eq_norm_vsub V, vsub_baryPoint_edge20 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hbu.le (by linarith)), ← dist_eq_norm_vsub V,
      dist_comm, ← sideB_def]
    field_simp [hb.ne']; ring
  have hAF2 : dist (T.points 0) (yffSideF2 T) = sideC T - yffParam T := by
    rw [yffSideF2_def, dist_comm, dist_eq_norm_vsub V, vsub_baryPoint_edge01 (by linarith),
      norm_smul, Real.norm_of_nonneg (div_nonneg hcu.le (by linarith)), ← dist_eq_norm_vsub V,
      dist_comm, ← sideC_def]
    field_simp [hc.ne']; ring
  rw [hBD2, hCE2, hAF2, dist_comm (yffSideD2 T), dist_comm (yffSideE2 T),
    dist_comm (yffSideF2 T), hCD2, hAE2, hBF2] at harea
  rw [harea, hR]
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set u := yffParam T
  have halg :
      1 - (c - u) * u / (b * c) - (a - u) * u / (c * a) - (b - u) * u / (a * b) =
        (2 * u ^ 3) / (a * b * c) := by
    have hnum :
        a * b * c - a * (c - u) * u - b * (a - u) * u - c * (b - u) * u = 2 * u ^ 3 := by
      linear_combination -hcub
    field_simp [ha.ne', hb.ne', hc.ne']
    linarith
  rw [halg]
  field_simp [ha.ne', hb.ne', hc.ne', hK.ne']
  ring

end YffAreaFormula

end Papers.arxiv_2601_17881
