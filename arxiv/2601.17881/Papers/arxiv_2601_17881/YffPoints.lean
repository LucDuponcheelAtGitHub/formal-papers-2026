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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_17881.YffParam

/-!
# Yff Side Division Points, First and Second Yff Points, and $Y_1 Y_2 \perp X_1 X_3$

Definitions and foundational theorems for the six side division points
$D_1, E_1, F_1, D_2, E_2, F_2$, the first and second Yff points $Y_1, Y_2$ (in simple, rational,
and symmetric cube-root barycentric coordinates), concurrence and uniqueness of the Yff cevians,
isotomic conjugacy, coincidence iff equilateral, barycentric
characterization of the line $Y_1 Y_2$, and orthogonality $Y_1 Y_2 \perp X_1 X_3$.

## Main declarations
* `Papers.arxiv_2601_17881.yffSideD1`, `Papers.arxiv_2601_17881.yffSideE1`,
  `Papers.arxiv_2601_17881.yffSideF1`, `Papers.arxiv_2601_17881.yffSideD2`,
  `Papers.arxiv_2601_17881.yffSideE2`, `Papers.arxiv_2601_17881.yffSideF2`: the six side
  division points at distance $u$ from the vertices along open side segments
  (`yffSide_mem_openSegment`).
* `Papers.arxiv_2601_17881.firstYffPoint`, `Papers.arxiv_2601_17881.secondYffPoint`: the Yff
  points $Y_1$ and $Y_2$, their symmetric cube-root coordinates, isotomic
  conjugacy (`yff_isotomic_weights`), coincidence iff equilateral
  (`firstYffPoint_eq_secondYffPoint_iff_equilateral`), and unique cevian concurrence.
* `Papers.arxiv_2601_17881.yffLineTriple`, `Papers.arxiv_2601_17881.yffLine_eq_baryLine`,
  `Papers.arxiv_2601_17881.yffLine_perp_incenter_circumcenter`: Theorem 1.2,
  establishing $Y_1 Y_2 \perp X_1 X_3$.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 1, Theorem 1.1: `yffSideD1`..`yffSideF2`, `yffSide_lengths`,
    `yffSide_mem_openSegment`, `firstYffPoint`, `secondYffPoint`, `firstYffPoint_mem_cevians`,
    `secondYffPoint_mem_cevians`, `firstYffPoint_existsUnique_cevians`,
    `secondYffPoint_existsUnique_cevians`, `yff_isotomic_weights`,
    `firstYffPoint_eq_secondYffPoint_iff_equilateral`.
  - Section 1, Theorem 1.2: `inner_yffLine_incenter_circumcenter`,
    `yffLine_perp_incenter_circumcenter`.
  - Section 2, display `\label{Y1Y2}`: `firstYffPoint_def`, `secondYffPoint_def`,
    `firstYffPoint_eq_baryPoint_div`, `firstYffPoint_eq_baryPoint_rpow`,
    `secondYffPoint_eq_baryPoint_rpow`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section YffPointsAndTheorem1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Side division point $D_1 = (0 : a - u : u)$ on side $BC$ with $BD_1 = u$. -/
noncomputable def yffSideD1 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (sideA T - yffParam T) (yffParam T)

/-- Side division point $E_1 = (u : 0 : b - u)$ on side $CA$ with $CE_1 = u$. -/
noncomputable def yffSideE1 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T) 0 (sideB T - yffParam T)

/-- Side division point $F_1 = (c - u : u : 0)$ on side $AB$ with $AF_1 = u$. -/
noncomputable def yffSideF1 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) (sideC T - yffParam T) (yffParam T) 0

/-- Side division point $D_2 = (0 : u : a - u)$ on side $BC$ with $CD_2 = u$. -/
noncomputable def yffSideD2 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (yffParam T) (sideA T - yffParam T)

/-- Side division point $E_2 = (b - u : 0 : u)$ on side $CA$ with $AE_2 = u$. -/
noncomputable def yffSideE2 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) (sideB T - yffParam T) 0 (yffParam T)

/-- Side division point $F_2 = (u : c - u : 0)$ on side $AB$ with $BF_2 = u$. -/
noncomputable def yffSideF2 (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T) (sideC T - yffParam T) 0

/-- Definitional unfolding of `yffSideD1`. -/
theorem yffSideD1_def (T : Affine.Triangle ℝ P) :
    yffSideD1 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (sideA T - yffParam T) (yffParam T) :=
  rfl

/-- Definitional unfolding of `yffSideE1`. -/
theorem yffSideE1_def (T : Affine.Triangle ℝ P) :
    yffSideE1 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T) 0 (sideB T - yffParam T) :=
  rfl

/-- Definitional unfolding of `yffSideF1`. -/
theorem yffSideF1_def (T : Affine.Triangle ℝ P) :
    yffSideF1 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (sideC T - yffParam T) (yffParam T) 0 :=
  rfl

/-- Definitional unfolding of `yffSideD2`. -/
theorem yffSideD2_def (T : Affine.Triangle ℝ P) :
    yffSideD2 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (yffParam T) (sideA T - yffParam T) :=
  rfl

/-- Definitional unfolding of `yffSideE2`. -/
theorem yffSideE2_def (T : Affine.Triangle ℝ P) :
    yffSideE2 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (sideB T - yffParam T) 0 (yffParam T) :=
  rfl

/-- Definitional unfolding of `yffSideF2`. -/
theorem yffSideF2_def (T : Affine.Triangle ℝ P) :
    yffSideF2 T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T) (sideC T - yffParam T) 0 :=
  rfl

private theorem dist_baryPoint_edge01 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist X (baryPoint X Y Z s t 0) = (t / (s + t)) * dist X Y := by
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hv : baryPoint X Y Z s t 0 -ᵥ X = (t / (s + t)) • (Y -ᵥ X) := by
    conv_lhs => arg 2; rw [hX]
    conv_rhs => arg 2; arg 1; rw [hY]
    conv_rhs => arg 2; arg 2; rw [hX]
    have hs0 : s + t + 0 ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (s + t + 0)⁻¹ * s - (1 + 0 + 0)⁻¹ * 1 =
          t / (s + t) * ((0 + 1 + 0)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    have hc2 :
        (s + t + 0)⁻¹ * t - (1 + 0 + 0)⁻¹ * 0 =
          t / (s + t) * ((0 + 1 + 0)⁻¹ * 1 - (1 + 0 + 0)⁻¹ * 0) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

private theorem dist_baryPoint_edge10 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist Y (baryPoint X Y Z t s 0) = (t / (s + t)) * dist Y X := by
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hv : baryPoint X Y Z t s 0 -ᵥ Y = (t / (s + t)) • (X -ᵥ Y) := by
    conv_lhs => arg 2; rw [hY]
    conv_rhs => arg 2; arg 1; rw [hX]
    conv_rhs => arg 2; arg 2; rw [hY]
    have hs0 : t + s + 0 ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (t + s + 0)⁻¹ * t - (0 + 1 + 0)⁻¹ * 0 =
          t / (s + t) * ((1 + 0 + 0)⁻¹ * 1 - (0 + 1 + 0)⁻¹ * 0) := by
      field_simp [hst]; ring
    have hc2 :
        (t + s + 0)⁻¹ * s - (0 + 1 + 0)⁻¹ * 1 =
          t / (s + t) * ((1 + 0 + 0)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

private theorem dist_baryPoint_edge12 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist Y (baryPoint X Y Z 0 s t) = (t / (s + t)) * dist Y Z := by
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hv : baryPoint X Y Z 0 s t -ᵥ Y = (t / (s + t)) • (Z -ᵥ Y) := by
    conv_lhs => arg 2; rw [hY]
    conv_rhs => arg 2; arg 1; rw [hZ]
    conv_rhs => arg 2; arg 2; rw [hY]
    have hs0 : 0 + s + t ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (0 + s + t)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0 =
          t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 0) := by
      ring
    have hc2 :
        (0 + s + t)⁻¹ * s - (0 + 1 + 0)⁻¹ * 1 =
          t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (0 + 1 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

private theorem dist_baryPoint_edge21 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist Z (baryPoint X Y Z 0 t s) = (t / (s + t)) * dist Z Y := by
  have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hv : baryPoint X Y Z 0 t s -ᵥ Z = (t / (s + t)) • (Y -ᵥ Z) := by
    conv_lhs => arg 2; rw [hZ]
    conv_rhs => arg 2; arg 1; rw [hY]
    conv_rhs => arg 2; arg 2; rw [hZ]
    have hs0 : 0 + t + s ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (0 + t + s)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0 =
          t / (s + t) * ((0 + 1 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) := by
      ring
    have hc2 :
        (0 + t + s)⁻¹ * t - (0 + 0 + 1)⁻¹ * 0 =
          t / (s + t) * ((0 + 1 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

private theorem dist_baryPoint_edge20 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist Z (baryPoint X Y Z t 0 s) = (t / (s + t)) * dist Z X := by
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hv : baryPoint X Y Z t 0 s -ᵥ Z = (t / (s + t)) • (X -ᵥ Z) := by
    conv_lhs => arg 2; rw [hZ]
    conv_rhs => arg 2; arg 1; rw [hX]
    conv_rhs => arg 2; arg 2; rw [hZ]
    have hs0 : t + 0 + s ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (t + 0 + s)⁻¹ * t - (0 + 0 + 1)⁻¹ * 0 =
          t / (s + t) * ((1 + 0 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) := by
      field_simp [hst]; ring
    have hc2 :
        (t + 0 + s)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0 =
          t / (s + t) * ((1 + 0 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) := by
      ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

private theorem dist_baryPoint_edge02 {X Y Z : P} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≠ 0) :
    dist X (baryPoint X Y Z s 0 t) = (t / (s + t)) * dist X Z := by
  have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
  have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
  have hv : baryPoint X Y Z s 0 t -ᵥ X = (t / (s + t)) • (Z -ᵥ X) := by
    conv_lhs => arg 2; rw [hX]
    conv_rhs => arg 2; arg 1; rw [hZ]
    conv_rhs => arg 2; arg 2; rw [hX]
    have hs0 : s + 0 + t ≠ 0 := by intro h0; apply hst; linarith
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 :
        (s + 0 + t)⁻¹ * s - (1 + 0 + 0)⁻¹ * 1 =
          t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    have hc2 :
        (s + 0 + t)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 0 =
          t / (s + t) * ((0 + 0 + 1)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 0) := by
      ring
    rw [hc1, hc2]; module
  rw [dist_comm, dist_eq_norm_vsub V, hv, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (add_nonneg hs ht)), ← dist_eq_norm_vsub V, dist_comm]

/-- Segment length condition $AF_1 = BD_1 = CE_1 = AE_2 = BF_2 = CD_2 = u$ of Theorem 1.1. -/
theorem yffSide_lengths (T : Affine.Triangle ℝ P) :
    dist (T.points 0) (yffSideF1 T) = yffParam T ∧
      dist (T.points 1) (yffSideD1 T) = yffParam T ∧
      dist (T.points 2) (yffSideE1 T) = yffParam T ∧
      dist (T.points 0) (yffSideE2 T) = yffParam T ∧
      dist (T.points 1) (yffSideF2 T) = yffParam T ∧
      dist (T.points 2) (yffSideD2 T) = yffParam T := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yffSideF1_def, dist_baryPoint_edge01 hcu.le hu.le (by linarith), ← sideC_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  · rw [yffSideD1_def, dist_baryPoint_edge12 hau.le hu.le (by linarith), ← sideA_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  · rw [yffSideE1_def, dist_baryPoint_edge20 hbu.le hu.le (by linarith), ← sideB_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  · rw [yffSideE2_def, dist_baryPoint_edge02 hbu.le hu.le (by linarith), dist_comm, ← sideB_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  · rw [yffSideF2_def, dist_baryPoint_edge10 hcu.le hu.le (by linarith), dist_comm, ← sideC_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  · rw [yffSideD2_def, dist_baryPoint_edge21 hau.le hu.le (by linarith), dist_comm, ← sideA_def]
    field_simp [ha.ne', hb.ne', hc.ne']; ring

private theorem mem_openAffineSegment_of_vsub_eq {X Y P₀ : P} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv : P₀ -ᵥ X = r • (Y -ᵥ X)) :
    P₀ ∈ AffineMap.lineMap X Y '' Set.Ioo (0 : ℝ) 1 :=
  ⟨r, ⟨hr0, hr1⟩, by rw [AffineMap.lineMap_apply, ← hv, vsub_vadd]⟩

private theorem baryPoint_edge01_mem_openAffineSegment {X Y Z : P} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    baryPoint X Y Z s t 0 ∈ AffineMap.lineMap X Y '' Set.Ioo (0 : ℝ) 1 := by
  have hst : s + t ≠ 0 := by linarith
  have hs0 : s + t + 0 ≠ 0 := by linarith
  have hv : baryPoint X Y Z s t 0 -ᵥ X = (t / (s + t)) • (Y -ᵥ X) := by
    have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
    have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
    conv_lhs => arg 2; rw [hX]
    conv_rhs => arg 2; arg 1; rw [hY]
    conv_rhs => arg 2; arg 2; rw [hX]
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 : (s + t + 0)⁻¹ * s - (1 + 0 + 0)⁻¹ * 1 =
        t / (s + t) * ((0 + 1 + 0)⁻¹ * 0 - (1 + 0 + 0)⁻¹ * 1) := by
      field_simp [hst]; ring
    have hc2 : (s + t + 0)⁻¹ * t - (1 + 0 + 0)⁻¹ * 0 =
        t / (s + t) * ((0 + 1 + 0)⁻¹ * 1 - (1 + 0 + 0)⁻¹ * 0) := by
      field_simp [hst]; ring
    rw [hc1, hc2]; module
  exact mem_openAffineSegment_of_vsub_eq (div_pos ht (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) hv

private theorem baryPoint_edge12_mem_openAffineSegment {X Y Z : P} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    baryPoint X Y Z 0 s t ∈ AffineMap.lineMap Y Z '' Set.Ioo (0 : ℝ) 1 := by
  have hst : s + t ≠ 0 := by linarith
  have hs0 : 0 + s + t ≠ 0 := by linarith
  have hv : baryPoint X Y Z 0 s t -ᵥ Y = (t / (s + t)) • (Z -ᵥ Y) := by
    have hY : Y = baryPoint X Y Z 0 1 0 := (baryPoint_zero_one_zero X Y Z).symm
    have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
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
  exact mem_openAffineSegment_of_vsub_eq (div_pos ht (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) hv

private theorem baryPoint_edge20_mem_openAffineSegment {X Y Z : P} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    baryPoint X Y Z t 0 s ∈ AffineMap.lineMap Z X '' Set.Ioo (0 : ℝ) 1 := by
  have hst : s + t ≠ 0 := by linarith
  have hs0 : t + 0 + s ≠ 0 := by linarith
  have hv : baryPoint X Y Z t 0 s -ᵥ Z = (t / (s + t)) • (X -ᵥ Z) := by
    have hZ : Z = baryPoint X Y Z 0 0 1 := (baryPoint_zero_zero_one X Y Z).symm
    have hX : X = baryPoint X Y Z 1 0 0 := (baryPoint_one_zero_zero X Y Z).symm
    conv_lhs => arg 2; rw [hZ]
    conv_rhs => arg 2; arg 1; rw [hX]
    conv_rhs => arg 2; arg 2; rw [hZ]
    rw [baryPoint_vsub_baryPoint X Y Z hs0 (by norm_num),
      baryPoint_vsub_baryPoint X Y Z (by norm_num) (by norm_num)]
    have hc1 : (t + 0 + s)⁻¹ * t - (0 + 0 + 1)⁻¹ * 0 =
        t / (s + t) * ((1 + 0 + 0)⁻¹ * 1 - (0 + 0 + 1)⁻¹ * 0) := by
      field_simp [hst]; ring
    have hc2 : (t + 0 + s)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0 =
        t / (s + t) * ((1 + 0 + 0)⁻¹ * 0 - (0 + 0 + 1)⁻¹ * 0) := by ring
    rw [hc1, hc2]; module
  exact mem_openAffineSegment_of_vsub_eq (div_pos ht (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) hv

/-- All six division points $D_1, D_2 \in BC$, $E_1, E_2 \in CA$, and $F_1, F_2 \in AB$ lie in
the open side segments (and hence in `affineSegment`) of triangle `T`. -/
theorem yffSide_mem_openSegment (T : Affine.Triangle ℝ P) :
    yffSideD1 T ∈ AffineMap.lineMap (T.points 1) (T.points 2) '' Set.Ioo (0 : ℝ) 1 ∧
      yffSideD2 T ∈ AffineMap.lineMap (T.points 1) (T.points 2) '' Set.Ioo (0 : ℝ) 1 ∧
      yffSideE1 T ∈ AffineMap.lineMap (T.points 2) (T.points 0) '' Set.Ioo (0 : ℝ) 1 ∧
      yffSideE2 T ∈ AffineMap.lineMap (T.points 2) (T.points 0) '' Set.Ioo (0 : ℝ) 1 ∧
      yffSideF1 T ∈ AffineMap.lineMap (T.points 0) (T.points 1) '' Set.Ioo (0 : ℝ) 1 ∧
      yffSideF2 T ∈ AffineMap.lineMap (T.points 0) (T.points 1) '' Set.Ioo (0 : ℝ) 1 := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yffSideD1_def]; exact baryPoint_edge12_mem_openAffineSegment hau hu
  · rw [yffSideD2_def]; exact baryPoint_edge12_mem_openAffineSegment hu hau
  · rw [yffSideE1_def]; exact baryPoint_edge20_mem_openAffineSegment hbu hu
  · rw [yffSideE2_def]; exact baryPoint_edge20_mem_openAffineSegment hu hbu
  · rw [yffSideF1_def]; exact baryPoint_edge01_mem_openAffineSegment hcu hu
  · rw [yffSideF2_def]; exact baryPoint_edge01_mem_openAffineSegment hu hcu

/-- Closed `affineSegment` membership for the six Yff side division points. -/
theorem yffSide_mem_affineSegment (T : Affine.Triangle ℝ P) :
    yffSideD1 T ∈ affineSegment ℝ (T.points 1) (T.points 2) ∧
      yffSideD2 T ∈ affineSegment ℝ (T.points 1) (T.points 2) ∧
      yffSideE1 T ∈ affineSegment ℝ (T.points 2) (T.points 0) ∧
      yffSideE2 T ∈ affineSegment ℝ (T.points 2) (T.points 0) ∧
      yffSideF1 T ∈ affineSegment ℝ (T.points 0) (T.points 1) ∧
      yffSideF2 T ∈ affineSegment ℝ (T.points 0) (T.points 1) := by
  obtain ⟨hD1, hD2, hE1, hE2, hF1, hF2⟩ := yffSide_mem_openSegment T
  exact ⟨Set.image_mono Set.Ioo_subset_Icc_self hD1, Set.image_mono Set.Ioo_subset_Icc_self hD2,
    Set.image_mono Set.Ioo_subset_Icc_self hE1, Set.image_mono Set.Ioo_subset_Icc_self hE2,
    Set.image_mono Set.Ioo_subset_Icc_self hF1, Set.image_mono Set.Ioo_subset_Icc_self hF2⟩

/-- The first Yff point $Y_1 = (u^2 : (a - u)(b - u) : u(b - u))$. -/
noncomputable def firstYffPoint (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (yffParam T ^ 2)
    ((sideA T - yffParam T) * (sideB T - yffParam T))
    (yffParam T * (sideB T - yffParam T))

/-- Definitional unfolding of `firstYffPoint`. -/
theorem firstYffPoint_def (T : Affine.Triangle ℝ P) :
    firstYffPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (yffParam T ^ 2)
        ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T * (sideB T - yffParam T)) := rfl

/-- The second Yff point $Y_2 = ((a - u)(b - u) : u^2 : u(a - u))$. -/
noncomputable def secondYffPoint (T : Affine.Triangle ℝ P) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    ((sideA T - yffParam T) * (sideB T - yffParam T))
    (yffParam T ^ 2)
    (yffParam T * (sideA T - yffParam T))

/-- Definitional unfolding of `secondYffPoint`. -/
theorem secondYffPoint_def (T : Affine.Triangle ℝ P) :
    secondYffPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T ^ 2)
        (yffParam T * (sideA T - yffParam T)) := rfl

/-- Strict positivity of the simple barycentric weight sum for $Y_1$. -/
theorem firstYffWeightSum_pos (T : Affine.Triangle ℝ P) :
    0 < yffParam T ^ 2 + (sideA T - yffParam T) * (sideB T - yffParam T) +
      yffParam T * (sideB T - yffParam T) := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  positivity

/-- Strict positivity of the simple barycentric weight sum for $Y_2$. -/
theorem secondYffWeightSum_pos (T : Affine.Triangle ℝ P) :
    0 < (sideA T - yffParam T) * (sideB T - yffParam T) + yffParam T ^ 2 +
      yffParam T * (sideA T - yffParam T) := by
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  positivity

/-- Rational form $Y_1 = \left(\frac{u}{b - u} : \frac{a - u}{u} : 1\right)$ from Section 2. -/
theorem firstYffPoint_eq_baryPoint_div (T : Affine.Triangle ℝ P) :
    firstYffPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (yffParam T / (sideB T - yffParam T))
        ((sideA T - yffParam T) / yffParam T)
        1 := by
  have hu := (yffParam_pos T).ne'
  have hbu := (sideB_sub_yffParam_pos T).ne'
  have hk : (yffParam T * (sideB T - yffParam T))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hu hbu)
  rw [firstYffPoint_def, ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk]
  congr 1 <;> field_simp [hu, hbu]

private theorem eq_of_nonneg_of_pow_three_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ^ 3 = y ^ 3) : x = y := by
  have hdiff : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination hxy
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;>
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]

private theorem yffParam_pos_facts (T : Affine.Triangle ℝ P) :
    0 < yffParam T ∧ 0 < sideA T - yffParam T ∧ 0 < sideB T - yffParam T ∧
      0 < sideC T - yffParam T ∧
      yffParam T ^ 3 =
        (sideA T - yffParam T) * (sideB T - yffParam T) * (sideC T - yffParam T) :=
  ⟨yffParam_pos T, sideA_sub_yffParam_pos T, sideB_sub_yffParam_pos T,
    sideC_sub_yffParam_pos T, yffParam_cubed T⟩

/-- Symmetric cube-root coordinates $Y_1 = \left(\left(\frac{c - u}{b - u}\right)^{1/3} :
\left(\frac{a - u}{c - u}\right)^{1/3} : \left(\frac{b - u}{a - u}\right)^{1/3}\right)$
from Section 2 (`\cite{Yff}`). -/
theorem firstYffPoint_eq_baryPoint_rpow (T : Affine.Triangle ℝ P) :
    firstYffPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (((sideC T - yffParam T) / (sideB T - yffParam T)) ^ ((1 : ℝ) / 3))
        (((sideA T - yffParam T) / (sideC T - yffParam T)) ^ ((1 : ℝ) / 3))
        (((sideB T - yffParam T) / (sideA T - yffParam T)) ^ ((1 : ℝ) / 3)) := by
  set u := yffParam T
  set a := sideA T
  set b := sideB T
  set c := sideC T
  obtain ⟨hu, hau, hbu, hcu, hcub⟩ := yffParam_pos_facts T
  set r₁ := ((c - u) / (b - u)) ^ ((1 : ℝ) / 3)
  set r₂ := ((a - u) / (c - u)) ^ ((1 : ℝ) / 3)
  set r₃ := ((b - u) / (a - u)) ^ ((1 : ℝ) / 3)
  have hr1_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos hcu hbu) _
  have hr2_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hau hcu) _
  have hr3_pos : 0 < r₃ := Real.rpow_pos_of_pos (div_pos hbu hau) _
  have hr1_id : r₁ * (u * (b - u)) = u ^ 2 * r₃ := by
    refine eq_of_nonneg_of_pow_three_eq (by positivity) (by positivity) ?_
    have hr1c : r₁ ^ 3 = (c - u) / (b - u) := by
      dsimp [r₁, b, c, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hcu hbu).le]; norm_num
    have hr3c : r₃ ^ 3 = (b - u) / (a - u) := by
      dsimp [r₃, a, b, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hbu hau).le]; norm_num
    have hu6 : u ^ 6 = u ^ 3 * ((a - u) * (b - u) * (c - u)) := by
      linear_combination u ^ 3 * hcub
    have hlhs :
        (r₁ * (u * (b - u))) ^ 3 = u ^ 3 * (b - u) ^ 2 * (c - u) := by
      calc
        (r₁ * (u * (b - u))) ^ 3 = r₁ ^ 3 * (b - u) * (u ^ 3 * (b - u) ^ 2) := by ring
        _ = (c - u) * (u ^ 3 * (b - u) ^ 2) := by rw [hr1c, div_mul_cancel₀ _ hbu.ne']
        _ = u ^ 3 * (b - u) ^ 2 * (c - u) := by ring
    have hrhs :
        (u ^ 2 * r₃) ^ 3 = u ^ 3 * (b - u) ^ 2 * (c - u) := by
      calc
        (u ^ 2 * r₃) ^ 3 = u ^ 6 * r₃ ^ 3 := by ring
        _ = (u ^ 3 * (b - u) * (c - u)) * (r₃ ^ 3 * (a - u)) := by rw [hu6]; ring
        _ = (u ^ 3 * (b - u) * (c - u)) * (b - u) := by rw [hr3c, div_mul_cancel₀ _ hau.ne']
        _ = u ^ 3 * (b - u) ^ 2 * (c - u) := by ring
    exact hlhs.trans hrhs.symm
  have hr2_id : r₂ * (u * (b - u)) = (a - u) * (b - u) * r₃ := by
    refine eq_of_nonneg_of_pow_three_eq (by positivity) (by positivity) ?_
    have hr2c : r₂ ^ 3 = (a - u) / (c - u) := by
      dsimp [r₂, a, c, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hau hcu).le]; norm_num
    have hr3c : r₃ ^ 3 = (b - u) / (a - u) := by
      dsimp [r₃, a, b, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hbu hau).le]; norm_num
    have hlhs :
        (r₂ * (u * (b - u))) ^ 3 = (a - u) ^ 2 * (b - u) ^ 4 := by
      calc
        (r₂ * (u * (b - u))) ^ 3 = r₂ ^ 3 * (u ^ 3 * (b - u) ^ 3) := by ring
        _ = (r₂ ^ 3 * (c - u)) * ((a - u) * (b - u) ^ 4) := by rw [hcub]; ring
        _ = (a - u) * ((a - u) * (b - u) ^ 4) := by rw [hr2c, div_mul_cancel₀ _ hcu.ne']
        _ = (a - u) ^ 2 * (b - u) ^ 4 := by ring
    have hrhs :
        ((a - u) * (b - u) * r₃) ^ 3 = (a - u) ^ 2 * (b - u) ^ 4 := by
      calc
        ((a - u) * (b - u) * r₃) ^ 3 = (a - u) ^ 2 * (b - u) ^ 3 * (r₃ ^ 3 * (a - u)) := by ring
        _ = (a - u) ^ 2 * (b - u) ^ 3 * (b - u) := by rw [hr3c, div_mul_cancel₀ _ hau.ne']
        _ = (a - u) ^ 2 * (b - u) ^ 4 := by ring
    exact hlhs.trans hrhs.symm
  have hk : r₃ / (u * (b - u)) ≠ 0 := div_ne_zero hr3_pos.ne' (mul_ne_zero hu.ne' hbu.ne')
  rw [firstYffPoint_def]
  change baryPoint (T.points 0) (T.points 1) (T.points 2) (u ^ 2) ((a - u) * (b - u))
    (u * (b - u)) = baryPoint (T.points 0) (T.points 1) (T.points 2) r₁ r₂ r₃
  rw [← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk]
  congr 1
  · rw [div_mul_eq_mul_div, mul_comm r₃, ← hr1_id,
      mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hbu.ne')]
  · rw [div_mul_eq_mul_div, mul_comm r₃, ← hr2_id,
      mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hbu.ne')]
  · rw [div_mul_cancel₀ _ (mul_ne_zero hu.ne' hbu.ne')]

/-- Symmetric cube-root coordinates $Y_2 = \left(\left(\frac{b - u}{c - u}\right)^{1/3} :
\left(\frac{c - u}{a - u}\right)^{1/3} : \left(\frac{a - u}{b - u}\right)^{1/3}\right)$
from Section 2 (`\cite{Yff}`). -/
theorem secondYffPoint_eq_baryPoint_rpow (T : Affine.Triangle ℝ P) :
    secondYffPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (((sideB T - yffParam T) / (sideC T - yffParam T)) ^ ((1 : ℝ) / 3))
        (((sideC T - yffParam T) / (sideA T - yffParam T)) ^ ((1 : ℝ) / 3))
        (((sideA T - yffParam T) / (sideB T - yffParam T)) ^ ((1 : ℝ) / 3)) := by
  set u := yffParam T
  set a := sideA T
  set b := sideB T
  set c := sideC T
  obtain ⟨hu, hau, hbu, hcu, hcub⟩ := yffParam_pos_facts T
  set r₁ := ((b - u) / (c - u)) ^ ((1 : ℝ) / 3)
  set r₂ := ((c - u) / (a - u)) ^ ((1 : ℝ) / 3)
  set r₃ := ((a - u) / (b - u)) ^ ((1 : ℝ) / 3)
  have hr1_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos hbu hcu) _
  have hr2_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hcu hau) _
  have hr3_pos : 0 < r₃ := Real.rpow_pos_of_pos (div_pos hau hbu) _
  have hr1_id : r₁ * (u * (a - u)) = (a - u) * (b - u) * r₃ := by
    refine eq_of_nonneg_of_pow_three_eq (by positivity) (by positivity) ?_
    have hr1c : r₁ ^ 3 = (b - u) / (c - u) := by
      dsimp [r₁, b, c, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hbu hcu).le]; norm_num
    have hr3c : r₃ ^ 3 = (a - u) / (b - u) := by
      dsimp [r₃, a, b, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hau hbu).le]; norm_num
    have hlhs :
        (r₁ * (u * (a - u))) ^ 3 = (a - u) ^ 4 * (b - u) ^ 2 := by
      calc
        (r₁ * (u * (a - u))) ^ 3 = r₁ ^ 3 * (u ^ 3 * (a - u) ^ 3) := by ring
        _ = (r₁ ^ 3 * (c - u)) * ((a - u) ^ 4 * (b - u)) := by rw [hcub]; ring
        _ = (b - u) * ((a - u) ^ 4 * (b - u)) := by rw [hr1c, div_mul_cancel₀ _ hcu.ne']
        _ = (a - u) ^ 4 * (b - u) ^ 2 := by ring
    have hrhs :
        ((a - u) * (b - u) * r₃) ^ 3 = (a - u) ^ 4 * (b - u) ^ 2 := by
      calc
        ((a - u) * (b - u) * r₃) ^ 3 = (a - u) ^ 3 * (b - u) ^ 2 * (r₃ ^ 3 * (b - u)) := by ring
        _ = (a - u) ^ 3 * (b - u) ^ 2 * (a - u) := by rw [hr3c, div_mul_cancel₀ _ hbu.ne']
        _ = (a - u) ^ 4 * (b - u) ^ 2 := by ring
    exact hlhs.trans hrhs.symm
  have hr2_id : r₂ * (u * (a - u)) = u ^ 2 * r₃ := by
    refine eq_of_nonneg_of_pow_three_eq (by positivity) (by positivity) ?_
    have hr2c : r₂ ^ 3 = (c - u) / (a - u) := by
      dsimp [r₂, a, c, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hcu hau).le]; norm_num
    have hr3c : r₃ ^ 3 = (a - u) / (b - u) := by
      dsimp [r₃, a, b, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hau hbu).le]; norm_num
    have hu6 : u ^ 6 = u ^ 3 * ((a - u) * (b - u) * (c - u)) := by
      linear_combination u ^ 3 * hcub
    have hlhs :
        (r₂ * (u * (a - u))) ^ 3 = u ^ 3 * (a - u) ^ 2 * (c - u) := by
      calc
        (r₂ * (u * (a - u))) ^ 3 = r₂ ^ 3 * (a - u) * (u ^ 3 * (a - u) ^ 2) := by ring
        _ = (c - u) * (u ^ 3 * (a - u) ^ 2) := by rw [hr2c, div_mul_cancel₀ _ hau.ne']
        _ = u ^ 3 * (a - u) ^ 2 * (c - u) := by ring
    have hrhs :
        (u ^ 2 * r₃) ^ 3 = u ^ 3 * (a - u) ^ 2 * (c - u) := by
      calc
        (u ^ 2 * r₃) ^ 3 = u ^ 6 * r₃ ^ 3 := by ring
        _ = (u ^ 3 * (a - u) * (c - u)) * (r₃ ^ 3 * (b - u)) := by rw [hu6]; ring
        _ = (u ^ 3 * (a - u) * (c - u)) * (a - u) := by rw [hr3c, div_mul_cancel₀ _ hbu.ne']
        _ = u ^ 3 * (a - u) ^ 2 * (c - u) := by ring
    exact hlhs.trans hrhs.symm
  have hk : r₃ / (u * (a - u)) ≠ 0 := div_ne_zero hr3_pos.ne' (mul_ne_zero hu.ne' hau.ne')
  rw [secondYffPoint_def]
  change baryPoint (T.points 0) (T.points 1) (T.points 2) ((a - u) * (b - u)) (u ^ 2)
    (u * (a - u)) = baryPoint (T.points 0) (T.points 1) (T.points 2) r₁ r₂ r₃
  rw [← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk]
  congr 1
  · rw [div_mul_eq_mul_div, mul_comm r₃, ← hr1_id,
      mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hau.ne')]
  · rw [div_mul_eq_mul_div, mul_comm r₃, ← hr2_id,
      mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hau.ne')]
  · rw [div_mul_cancel₀ _ (mul_ne_zero hu.ne' hau.ne')]

private theorem mem_line_baryPoint_iff_baryDet3_eq_zero {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  set c := baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)
  rw [← baryLine_baryCross_eq_line h hs₁ hs₂ hne, baryPoint_mem_baryLine_iff h hs₃ c.1 c.2.1 c.2.2]
  simp only [c, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  constructor <;> intro h0 <;> linear_combination h0

/-- Theorem 1.1, part 1: the three cevians $A D_1$, $B E_1$, $C F_1$ concur at
the first Yff point $Y_1$. -/
theorem firstYffPoint_mem_cevians (T : Affine.Triangle ℝ P) :
    firstYffPoint T ∈ line[ℝ, T.points 0, yffSideD1 T] ∧
      firstYffPoint T ∈ line[ℝ, T.points 1, yffSideE1 T] ∧
      firstYffPoint T ∈ line[ℝ, T.points 2, yffSideF1 T] := by
  have hind := triangle_affineIndependent T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have hu := yffParam_pos T
  have hsum := (firstYffWeightSum_pos T).ne'
  have hcub := yffParam_cubed T
  have hA0 : T.points 0 = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 :=
    (baryPoint_one_zero_zero _ _ _).symm
  have hB0 : T.points 1 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 :=
    (baryPoint_zero_one_zero _ _ _).symm
  have hC0 : T.points 2 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 :=
    (baryPoint_zero_zero_one _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [firstYffPoint_def, yffSideD1_def]
    nth_rw 1 [hA0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (sideA T - yffParam T)
            (yffParam T) := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, hk1, _, _⟩
      norm_num at hk1
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    ring
  · rw [firstYffPoint_def, yffSideE1_def]
    nth_rw 1 [hB0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T) 0
            (sideB T - yffParam T) := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, hk2, _⟩
      norm_num at hk2
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    ring
  · rw [firstYffPoint_def, yffSideF1_def]
    nth_rw 1 [hC0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) (sideC T - yffParam T)
            (yffParam T) 0 := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, _, hk3⟩
      norm_num at hk3
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    linear_combination -hcub

/-- Theorem 1.1, part 2: the three cevians $A D_2$, $B E_2$, $C F_2$ concur at
the second Yff point $Y_2$. -/
theorem secondYffPoint_mem_cevians (T : Affine.Triangle ℝ P) :
    secondYffPoint T ∈ line[ℝ, T.points 0, yffSideD2 T] ∧
      secondYffPoint T ∈ line[ℝ, T.points 1, yffSideE2 T] ∧
      secondYffPoint T ∈ line[ℝ, T.points 2, yffSideF2 T] := by
  have hind := triangle_affineIndependent T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hcu := sideC_sub_yffParam_pos T
  have hu := yffParam_pos T
  have hsum := (secondYffWeightSum_pos T).ne'
  have hcub := yffParam_cubed T
  have hA0 : T.points 0 = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 :=
    (baryPoint_one_zero_zero _ _ _).symm
  have hB0 : T.points 1 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 :=
    (baryPoint_zero_one_zero _ _ _).symm
  have hC0 : T.points 2 = baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 :=
    (baryPoint_zero_zero_one _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [secondYffPoint_def, yffSideD2_def]
    nth_rw 1 [hA0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) 0 (yffParam T)
            (sideA T - yffParam T) := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, hk1, _, _⟩
      norm_num at hk1
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    ring
  · rw [secondYffPoint_def, yffSideE2_def]
    nth_rw 1 [hB0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) (sideB T - yffParam T) 0
            (yffParam T) := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, hk2, _⟩
      norm_num at hk2
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    ring
  · rw [secondYffPoint_def, yffSideF2_def]
    nth_rw 1 [hC0]
    have hne :
        baryPoint (T.points 0) (T.points 1) (T.points 2) 0 0 1 ≠
          baryPoint (T.points 0) (T.points 1) (T.points 2) (yffParam T)
            (sideC T - yffParam T) 0 := by
      rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
      rintro ⟨k, _, _, _, hk3⟩
      norm_num at hk3
    rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind (by norm_num) (by linarith) hsum hne,
      baryDet3_apply]
    linear_combination hcub

end YffPointsAndTheorem1

section YffLineAndTheorem2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Symmetric homogeneous line coefficients
$(a(a - 2u)(b - u)(c - u),\; b(b - 2u)(c - u)(a - u),\; c(c - 2u)(a - u)(b - u))$
of the line $Y_1 Y_2$. -/
noncomputable def yffLineTriple (T : Affine.Triangle ℝ P) : ℝ × ℝ × ℝ :=
  (sideA T * (sideA T - 2 * yffParam T) * (sideB T - yffParam T) * (sideC T - yffParam T),
   sideB T * (sideB T - 2 * yffParam T) * (sideC T - yffParam T) * (sideA T - yffParam T),
   sideC T * (sideC T - 2 * yffParam T) * (sideA T - yffParam T) * (sideB T - yffParam T))

/-- Definitional unfolding of `yffLineTriple`. -/
theorem yffLineTriple_def (T : Affine.Triangle ℝ P) :
    yffLineTriple T =
      (sideA T * (sideA T - 2 * yffParam T) * (sideB T - yffParam T) * (sideC T - yffParam T),
       sideB T * (sideB T - 2 * yffParam T) * (sideC T - yffParam T) * (sideA T - yffParam T),
       sideC T * (sideC T - 2 * yffParam T) * (sideA T - yffParam T) * (sideB T - yffParam T)) :=
  rfl

/-- The simple coordinates of $Y_1$ lie on `yffLineTriple T`. -/
theorem firstYffPoint_on_yffLineTriple (T : Affine.Triangle ℝ P) :
    (yffLineTriple T).1 * yffParam T ^ 2 +
      (yffLineTriple T).2.1 * ((sideA T - yffParam T) * (sideB T - yffParam T)) +
      (yffLineTriple T).2.2 * (yffParam T * (sideB T - yffParam T)) = 0 := by
  have hcub := yffParam_cubed T
  rw [yffLineTriple_def]
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set u := yffParam T
  linear_combination (b - u) * (-a * b + a * u + b * u - c * u) * hcub

/-- The simple coordinates of $Y_2$ lie on `yffLineTriple T`. -/
theorem secondYffPoint_on_yffLineTriple (T : Affine.Triangle ℝ P) :
    (yffLineTriple T).1 * ((sideA T - yffParam T) * (sideB T - yffParam T)) +
      (yffLineTriple T).2.1 * yffParam T ^ 2 +
      (yffLineTriple T).2.2 * (yffParam T * (sideA T - yffParam T)) = 0 := by
  have hcub := yffParam_cubed T
  rw [yffLineTriple_def]
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set u := yffParam T
  linear_combination (a - u) * (-a * b + a * u + b * u - c * u) * hcub

/-- The displacement vector $Y_2 -_{\mathrm{v}} Y_1$ is a scalar multiple of the $X_{513}$
barycentric displacement vector $a(b - c)(A -_{\mathrm{v}} C) + b(c - a)(B -_{\mathrm{v}} C)$. -/
theorem secondYffPoint_vsub_firstYffPoint_proportional_etc513 (T : Affine.Triangle ℝ P) :
    ∃ t : ℝ,
      secondYffPoint T -ᵥ firstYffPoint T =
        t • (baryDisp (T.points 0) (T.points 1) (T.points 2)
          (sideA T * (sideB T - sideC T)) (sideB T * (sideC T - sideA T))) := by
  have hs1 := (firstYffWeightSum_pos T).ne'
  have hs2 := (secondYffWeightSum_pos T).ne'
  have hcub := yffParam_cubed T
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set u := yffParam T
  set S₁ := u ^ 2 + (a - u) * (b - u) + u * (b - u)
  set S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
  refine ⟨(a - u) * (b - u) / (S₁ * S₂), ?_⟩
  rw [secondYffPoint_def, firstYffPoint_def,
    baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) hs2 hs1, baryDisp_def]
  have hA :
      S₂⁻¹ * ((a - u) * (b - u)) - S₁⁻¹ * u ^ 2 =
        (a - u) * (b - u) / (S₁ * S₂) * (a * (b - c)) := by
    have hnum :
        ((a - u) * (b - u)) * S₁ - u ^ 2 * S₂ =
          (a - u) * (b - u) * (a * (b - c)) := by
      dsimp [S₁, S₂]
      linear_combination -a * hcub
    field_simp [hs1, hs2]
    linarith [hnum]
  have hB :
      S₂⁻¹ * u ^ 2 - S₁⁻¹ * ((a - u) * (b - u)) =
        (a - u) * (b - u) / (S₁ * S₂) * (b * (c - a)) := by
    have hnum :
        u ^ 2 * S₁ - ((a - u) * (b - u)) * S₂ =
          (a - u) * (b - u) * (b * (c - a)) := by
      dsimp [S₁, S₂]
      linear_combination b * hcub
    field_simp [hs1, hs2]
    linarith [hnum]
  rw [hA, hB]
  module

/-- Orthogonality of the displacement vectors $Y_2 -_{\mathrm{v}} Y_1$ and
$X_3 -_{\mathrm{v}} X_1$ for every Euclidean triangle `T`. -/
theorem inner_yffLine_incenter_circumcenter (T : Affine.Triangle ℝ P) :
    ⟪secondYffPoint T -ᵥ firstYffPoint T, circumcenterCenter T -ᵥ incenterCenter T⟫_ℝ = 0 := by
  obtain ⟨t, ht⟩ := secondYffPoint_vsub_firstYffPoint_proportional_etc513 T
  rw [ht, inner_smul_left, RCLike.conj_to_real]
  suffices h0 :
      ⟪baryDisp (T.points 0) (T.points 1) (T.points 2)
          (sideA T * (sideB T - sideC T)) (sideB T * (sideC T - sideA T)),
        circumcenterCenter T -ᵥ incenterCenter T⟫_ℝ = 0 by
    rw [h0, mul_zero]
  have h2SA := two_mul_innerFactorA_sides T
  have h2SB := two_mul_innerFactorB_sides T
  have h2SC := two_mul_innerFactorC_sides T
  have hDelta := sum_sq_mul_innerFactor_eq T
  have hHeron := heronPoly16_sides_pos T
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  set a := sideA T
  set b := sideB T
  set c := sideC T
  set SA := innerFactorA (T.points 0) (T.points 1) (T.points 2)
  set SB := innerFactorB (T.points 0) (T.points 1) (T.points 2)
  set SC := innerFactorC (T.points 0) (T.points 1) (T.points 2)
  have hDpos : 0 < a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC := by rw [hDelta]; positivity
  have hDne : a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC ≠ 0 := hDpos.ne'
  have habc : a + b + c ≠ 0 := by positivity
  rw [circumcenterCenter_eq_baryPoint, incenterCenter_eq_baryPoint,
    baryPoint_vsub_baryPoint (T.points 0) (T.points 1) (T.points 2) hDne habc,
    ← baryDisp_def, inner_baryDisp]
  have hid :
      (a + b + c) * (a ^ 2 * SA * (b * (a * b * (b - c) + (c - a) * SC)) +
        b ^ 2 * SB * (a * (a * b * (c - a) + (b - c) * SC))) =
      (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) *
        (a * (b * (a * b * (b - c) + (c - a) * SC)) +
          b * (a * (a * b * (c - a) + (b - c) * SC))) := by
    have hpoly :
        (a + b + c) * (a ^ 2 * (b ^ 2 + c ^ 2 - a ^ 2) *
            (b * (2 * a * b * (b - c) + (c - a) * (a ^ 2 + b ^ 2 - c ^ 2))) +
          b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) *
            (a * (2 * a * b * (c - a) + (b - c) * (a ^ 2 + b ^ 2 - c ^ 2)))) =
        (a ^ 2 * (b ^ 2 + c ^ 2 - a ^ 2) + b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) +
            c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) *
          (a * (b * (2 * a * b * (b - c) + (c - a) * (a ^ 2 + b ^ 2 - c ^ 2))) +
            b * (a * (2 * a * b * (c - a) + (b - c) * (a ^ 2 + b ^ 2 - c ^ 2)))) := by
      ring
    linear_combination (1 / 4 : ℝ) * hpoly +
      (1 / 4 : ℝ) * (a + b + c) * b * (2 * a * b * (b - c) + (c - a) * (a ^ 2 + b ^ 2 - c ^ 2)) *
        a ^ 2 * h2SA +
      (1 / 4 : ℝ) * (a + b + c) * a * (2 * a * b * (c - a) + (b - c) * (a ^ 2 + b ^ 2 - c ^ 2)) *
        b ^ 2 * h2SB +
      (1 / 2 : ℝ) * (a + b + c) * (a ^ 2 * SA * b * (c - a) + b ^ 2 * SB * a * (b - c)) * h2SC -
      (1 / 4 : ℝ) * (a * (b * (2 * a * b * (b - c) + (c - a) * (a ^ 2 + b ^ 2 - c ^ 2))) +
          b * (a * (2 * a * b * (c - a) + (b - c) * (a ^ 2 + b ^ 2 - c ^ 2)))) *
        (a ^ 2 * h2SA + b ^ 2 * h2SB + c ^ 2 * h2SC) -
      (1 / 2 : ℝ) * (a ^ 2 * SA + b ^ 2 * SB + c ^ 2 * SC) *
        (a * b * (c - a) + b * a * (b - c)) * h2SC
  field_simp [hDne, habc]
  linear_combination hid

/-- Theorem 1.2: in any triangle $ABC$, the line $Y_1 Y_2$ joining the Yff
points is perpendicular to the line $X_1 X_3$ joining the incenter and circumcenter. -/
theorem yffLine_perp_incenter_circumcenter (T : Affine.Triangle ℝ P) :
    (affineSpan ℝ ({firstYffPoint T, secondYffPoint T} : Set P)).direction ⟂
      (affineSpan ℝ ({incenterCenter T, circumcenterCenter T} : Set P)).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
  intro w hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨s, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real,
    ← neg_vsub_eq_vsub_rev (secondYffPoint T), ← neg_vsub_eq_vsub_rev (circumcenterCenter T),
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm,
    inner_yffLine_incenter_circumcenter, mul_zero]

/-- An `Affine.Triangle` is equilateral if and only if its three side lengths are equal. -/
theorem equilateral_iff_sides_eq (T : Affine.Triangle ℝ P) :
    T.Equilateral ↔ sideA T = sideB T ∧ sideB T = sideC T := by
  constructor
  · rintro ⟨r, hr⟩
    have ha : sideA T = r := hr 1 2 (by decide)
    have hb : sideB T = r := hr 2 0 (by decide)
    have hc : sideC T = r := hr 0 1 (by decide)
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  · rintro ⟨hab, hbc⟩
    refine ⟨sideA T, fun i j hij ↦ ?_⟩
    have ha' : dist (T.points 1) (T.points 2) = sideA T := rfl
    have hb' : dist (T.points 2) (T.points 0) = sideA T := by rw [← sideB_def, ← hab]
    have hc' : dist (T.points 0) (T.points 1) = sideA T := by rw [← sideC_def, ← hbc, ← hab]
    fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact ha'
    | exact hb'
    | exact hc'
    | exact (dist_comm _ _).trans ha'
    | exact (dist_comm _ _).trans hb'
    | exact (dist_comm _ _).trans hc'

/-- The first and second Yff points coincide if and only if `T` is equilateral. -/
theorem firstYffPoint_eq_secondYffPoint_iff_equilateral (T : Affine.Triangle ℝ P) :
    firstYffPoint T = secondYffPoint T ↔ T.Equilateral := by
  rw [equilateral_iff_sides_eq]
  have hind := triangle_affineIndependent T
  obtain ⟨hu, hau, hbu, hcu, hcub⟩ := yffParam_pos_facts T
  have hs1 := (firstYffWeightSum_pos T).ne'
  have hs2 := (secondYffWeightSum_pos T).ne'
  constructor
  · intro heq
    rw [firstYffPoint_def, secondYffPoint_def,
      baryPoint_eq_baryPoint_iff hind hs1 hs2] at heq
    rcases heq with ⟨k, hk, hk1, hk2, hk3⟩
    have hk_sq : k ^ 2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 hu.ne')
      (show k ^ 2 * yffParam T ^ 2 = 1 * yffParam T ^ 2 by linear_combination -hk1 - k * hk2)
    have hk_pos : 0 < k := by
      have hpos : 0 < k * ((sideA T - yffParam T) * (sideB T - yffParam T)) := by
        rw [← hk1]; exact pow_pos hu 2
      exact (mul_pos_iff.mp hpos).resolve_right (fun h ↦ by linarith [mul_pos hau hbu]) |>.1
    have hk1' : k = 1 := by nlinarith
    have hab : sideA T = sideB T := by
      have h3 : yffParam T * (sideB T - yffParam T) = yffParam T * (sideA T - yffParam T) := by
        rw [hk3, hk1', one_mul]
      linarith [mul_left_cancel₀ hu.ne' h3]
    have ha2u : sideA T = 2 * yffParam T := by
      rw [hk1', one_mul, hab] at hk1
      nlinarith
    have hb2u : sideB T = 2 * yffParam T := hab.symm.trans ha2u
    have hc2u : sideC T = 2 * yffParam T := by
      rw [ha2u, hb2u] at hcub
      have hmul : yffParam T ^ 2 * (sideC T - 2 * yffParam T) = 0 := by
        linear_combination -hcub
      linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hu.ne')]
    exact ⟨hab, hb2u.trans hc2u.symm⟩
  · rintro ⟨hab, hbc⟩
    have hcub' : yffParam T ^ 3 = (sideA T - yffParam T) ^ 3 := by
      rw [hcub, hab, hbc]; ring
    have ha_eq : yffParam T = sideA T - yffParam T :=
      eq_of_nonneg_of_pow_three_eq hu.le hau.le hcub'
    have ha2u : sideA T = 2 * yffParam T := by linarith
    have hb2u : sideB T = 2 * yffParam T := hab.symm.trans ha2u
    rw [firstYffPoint_def, secondYffPoint_def, ha2u, hb2u]
    congr 1 <;> ring

/-- Isotomic conjugacy of $Y_1$ and $Y_2$: equal componentwise products of simple barycentric
weights and reciprocal homogeneous barycentric representations. -/
theorem yff_isotomic_weights (T : Affine.Triangle ℝ P) :
    let u := yffParam T
    let a := sideA T
    let b := sideB T
    u ^ 2 * ((a - u) * (b - u)) = ((a - u) * (b - u)) * u ^ 2 ∧
      u ^ 2 * ((a - u) * (b - u)) = (u * (b - u)) * (u * (a - u)) ∧
      secondYffPoint T = baryPoint (T.points 0) (T.points 1) (T.points 2)
        (u ^ 2)⁻¹ ((a - u) * (b - u))⁻¹ (u * (b - u))⁻¹ ∧
      firstYffPoint T = baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((a - u) * (b - u))⁻¹ (u ^ 2)⁻¹ (u * (a - u))⁻¹ := by
  intro u a b
  have hu := (yffParam_pos T).ne'
  have hau := (sideA_sub_yffParam_pos T).ne'
  have hbu := (sideB_sub_yffParam_pos T).ne'
  have hk : u ^ 2 * (a - u) * (b - u) ≠ 0 := by positivity
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [secondYffPoint_def]; symm
    rw [← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk]
    congr 1 <;> dsimp [a, b, u] <;> field_simp [hu, hau, hbu]
  · rw [firstYffPoint_def]; symm
    rw [← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk]
    congr 1 <;> dsimp [a, b, u] <;> field_simp [hu, hau, hbu]

/-- Theorem 1.1, unique concurrence for $Y_1$: the three cevians $A D_1$,
$B E_1$, $C F_1$ meet at the unique point `firstYffPoint T`. -/
theorem firstYffPoint_existsUnique_cevians (T : Affine.Triangle ℝ P) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, yffSideD1 T] ∧
        P₀ ∈ line[ℝ, T.points 1, yffSideE1 T] ∧
        P₀ ∈ line[ℝ, T.points 2, yffSideF1 T] := by
  refine ⟨firstYffPoint T, firstYffPoint_mem_cevians T, ?_⟩
  rintro P₀ ⟨hP₁, hP₂, _⟩
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hAD₁ : T.points 0 ≠ yffSideD1 T := by
    rw [yffSideD1_def]
    nth_rw 1 [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
    rintro ⟨k, _, hk1, _, _⟩
    norm_num at hk1
  have hBE₁ : T.points 1 ≠ yffSideE1 T := by
    rw [yffSideE1_def]
    nth_rw 1 [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
    rintro ⟨k, _, _, hk2, _⟩
    norm_num at hk2
  have hc₁ : baryCross (1, 0, 0) (0, sideA T - yffParam T, yffParam T) =
      (0, -yffParam T, sideA T - yffParam T) := by
    rw [baryCross_def]; ext <;> dsimp <;> ring
  have hc₂ : baryCross (0, 1, 0) (yffParam T, 0, sideB T - yffParam T) =
      (sideB T - yffParam T, 0, -yffParam T) := by
    rw [baryCross_def]; ext <;> dsimp <;> ring
  have hL₁ : baryLine hind
      (baryCross (1, 0, 0) (0, sideA T - yffParam T, yffParam T)).1
      (baryCross (1, 0, 0) (0, sideA T - yffParam T, yffParam T)).2.1
      (baryCross (1, 0, 0) (0, sideA T - yffParam T, yffParam T)).2.2 =
      line[ℝ, T.points 0, yffSideD1 T] := by
    rw [baryLine_baryCross_eq_line hind (by norm_num) (by linarith),
      baryPoint_one_zero_zero, yffSideD1_def]
    rwa [baryPoint_one_zero_zero, ← yffSideD1_def]
  rw [hc₁] at hL₁
  have hL₂ : baryLine hind
      (baryCross (0, 1, 0) (yffParam T, 0, sideB T - yffParam T)).1
      (baryCross (0, 1, 0) (yffParam T, 0, sideB T - yffParam T)).2.1
      (baryCross (0, 1, 0) (yffParam T, 0, sideB T - yffParam T)).2.2 =
      line[ℝ, T.points 1, yffSideE1 T] := by
    rw [baryLine_baryCross_eq_line hind (by norm_num) (by linarith),
      baryPoint_zero_one_zero, yffSideE1_def]
    rwa [baryPoint_zero_one_zero, ← yffSideE1_def]
  rw [hc₂] at hL₂
  have hnpar : ¬ AreBaryParallel 0 (-yffParam T) (sideA T - yffParam T)
      (sideB T - yffParam T) 0 (-yffParam T) := by
    rw [areBaryParallel_iff, baryDet3_apply]
    have hpos := firstYffWeightSum_pos T
    intro h0
    linarith
  have hinter := baryLine_inter_baryLine_eq_singleton hind hnpar
  have hpt : baryPoint (T.points 0) (T.points 1) (T.points 2)
      (baryCross (0, -yffParam T, sideA T - yffParam T)
        (sideB T - yffParam T, 0, -yffParam T)).1
      (baryCross (0, -yffParam T, sideA T - yffParam T)
        (sideB T - yffParam T, 0, -yffParam T)).2.1
      (baryCross (0, -yffParam T, sideA T - yffParam T)
        (sideB T - yffParam T, 0, -yffParam T)).2.2 = firstYffPoint T := by
    rw [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, firstYffPoint_def]
    congr 1 <;> dsimp <;> ring
  rw [hpt, hL₁, hL₂] at hinter
  have hmem : P₀ ∈ ({firstYffPoint T} : Set P) := by
    rw [← hinter]
    exact ⟨hP₁, hP₂⟩
  simpa using hmem

/-- Theorem 1.1, unique concurrence for $Y_2$: the three cevians $A D_2$,
$B E_2$, $C F_2$ meet at the unique point `secondYffPoint T`. -/
theorem secondYffPoint_existsUnique_cevians (T : Affine.Triangle ℝ P) :
    ∃! P₀ : P,
      P₀ ∈ line[ℝ, T.points 0, yffSideD2 T] ∧
        P₀ ∈ line[ℝ, T.points 1, yffSideE2 T] ∧
        P₀ ∈ line[ℝ, T.points 2, yffSideF2 T] := by
  refine ⟨secondYffPoint T, secondYffPoint_mem_cevians T, ?_⟩
  rintro P₀ ⟨hP₁, hP₂, _⟩
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hAD₂ : T.points 0 ≠ yffSideD2 T := by
    rw [yffSideD2_def]
    nth_rw 1 [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
    rintro ⟨k, _, hk1, _, _⟩
    norm_num at hk1
  have hBE₂ : T.points 1 ≠ yffSideE2 T := by
    rw [yffSideE2_def]
    nth_rw 1 [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [ne_eq, baryPoint_eq_baryPoint_iff hind (by norm_num) (by linarith)]
    rintro ⟨k, _, _, hk2, _⟩
    norm_num at hk2
  have hc₁ : baryCross (1, 0, 0) (0, yffParam T, sideA T - yffParam T) =
      (0, -(sideA T - yffParam T), yffParam T) := by
    rw [baryCross_def]; ext <;> dsimp <;> ring
  have hc₂ : baryCross (0, 1, 0) (sideB T - yffParam T, 0, yffParam T) =
      (yffParam T, 0, -(sideB T - yffParam T)) := by
    rw [baryCross_def]; ext <;> dsimp <;> ring
  have hL₁ : baryLine hind
      (baryCross (1, 0, 0) (0, yffParam T, sideA T - yffParam T)).1
      (baryCross (1, 0, 0) (0, yffParam T, sideA T - yffParam T)).2.1
      (baryCross (1, 0, 0) (0, yffParam T, sideA T - yffParam T)).2.2 =
      line[ℝ, T.points 0, yffSideD2 T] := by
    rw [baryLine_baryCross_eq_line hind (by norm_num) (by linarith),
      baryPoint_one_zero_zero, yffSideD2_def]
    rwa [baryPoint_one_zero_zero, ← yffSideD2_def]
  rw [hc₁] at hL₁
  have hL₂ : baryLine hind
      (baryCross (0, 1, 0) (sideB T - yffParam T, 0, yffParam T)).1
      (baryCross (0, 1, 0) (sideB T - yffParam T, 0, yffParam T)).2.1
      (baryCross (0, 1, 0) (sideB T - yffParam T, 0, yffParam T)).2.2 =
      line[ℝ, T.points 1, yffSideE2 T] := by
    rw [baryLine_baryCross_eq_line hind (by norm_num) (by linarith),
      baryPoint_zero_one_zero, yffSideE2_def]
    rwa [baryPoint_zero_one_zero, ← yffSideE2_def]
  rw [hc₂] at hL₂
  have hnpar : ¬ AreBaryParallel 0 (-(sideA T - yffParam T)) (yffParam T)
      (yffParam T) 0 (-(sideB T - yffParam T)) := by
    rw [areBaryParallel_iff, baryDet3_apply]
    have hpos := secondYffWeightSum_pos T
    intro h0
    linarith
  have hinter := baryLine_inter_baryLine_eq_singleton hind hnpar
  have hpt : baryPoint (T.points 0) (T.points 1) (T.points 2)
      (baryCross (0, -(sideA T - yffParam T), yffParam T)
        (yffParam T, 0, -(sideB T - yffParam T))).1
      (baryCross (0, -(sideA T - yffParam T), yffParam T)
        (yffParam T, 0, -(sideB T - yffParam T))).2.1
      (baryCross (0, -(sideA T - yffParam T), yffParam T)
        (yffParam T, 0, -(sideB T - yffParam T))).2.2 = secondYffPoint T := by
    rw [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, secondYffPoint_def]
    congr 1 <;> dsimp <;> ring
  rw [hpt, hL₁, hL₂] at hinter
  have hmem : P₀ ∈ ({secondYffPoint T} : Set P) := by
    rw [← hinter]
    exact ⟨hP₁, hP₂⟩
  simpa using hmem

/-- When `T` is non-equilateral (`firstYffPoint T ≠ secondYffPoint T`), the homogeneous
coefficients `yffLineTriple T` of line $Y_1 Y_2$ are not all zero. -/
theorem yffLineTriple_ne_zero (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    yffLineTriple T ≠ (0, 0, 0) := by
  intro h0
  apply hY
  rw [firstYffPoint_eq_secondYffPoint_iff_equilateral, equilateral_iff_sides_eq]
  have ha := (sideA_pos T).ne'
  have hb := (sideB_pos T).ne'
  have hc := (sideC_pos T).ne'
  have hau := (sideA_sub_yffParam_pos T).ne'
  have hbu := (sideB_sub_yffParam_pos T).ne'
  have hcu := (sideC_sub_yffParam_pos T).ne'
  have hp1 : (yffLineTriple T).1 = 0 := congrArg Prod.fst h0
  have hp2 : (yffLineTriple T).2.1 = 0 := congrArg (fun x ↦ x.2.1) h0
  have hp3 : (yffLineTriple T).2.2 = 0 := congrArg (fun x ↦ x.2.2) h0
  rw [yffLineTriple_def] at hp1 hp2 hp3
  have ha2u : sideA T - 2 * yffParam T = 0 :=
    (mul_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hp1).resolve_right hcu)).resolve_right hbu)).resolve_left
      ha
  have hb2u : sideB T - 2 * yffParam T = 0 :=
    (mul_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hp2).resolve_right hau)).resolve_right hcu)).resolve_left
      hb
  have hc2u : sideC T - 2 * yffParam T = 0 :=
    (mul_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hp3).resolve_right hbu)).resolve_right hau)).resolve_left
      hc
  exact ⟨by linarith, by linarith⟩

/-- When $Y_1 \ne Y_2$, `yffLineTriple T` defines a non-degenerate barycentric line. -/
theorem isBaryNonDegenerate_yffLineTriple (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    IsBaryNonDegenerate (yffLineTriple T).1 (yffLineTriple T).2.1 (yffLineTriple T).2.2 := by
  rw [isBaryNonDegenerate_iff]
  rintro ⟨hpq, hqr⟩
  have hline := firstYffPoint_on_yffLineTriple T
  rw [← hqr, ← hpq] at hline
  have hsum := firstYffWeightSum_pos T
  have hp0 : (yffLineTriple T).1 = 0 := by
    have hmul : (yffLineTriple T).1 *
        (yffParam T ^ 2 + (sideA T - yffParam T) * (sideB T - yffParam T) +
          yffParam T * (sideB T - yffParam T)) = 0 := by linear_combination hline
    exact (mul_eq_zero.mp hmul).resolve_right hsum.ne'
  have h0 : yffLineTriple T = (0, 0, 0) := by
    ext <;> simp [← hqr, ← hpq, hp0]
  exact yffLineTriple_ne_zero T hY h0

/-- For any non-equilateral triangle (`firstYffPoint T ≠ secondYffPoint T`), the affine line
$Y_1 Y_2$ coincides with `baryLine (triangle_affineIndependent T)` of `yffLineTriple T`. -/
theorem yffLine_eq_baryLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    line[ℝ, firstYffPoint T, secondYffPoint T] =
      baryLine (triangle_affineIndependent T)
        (yffLineTriple T).1 (yffLineTriple T).2.1 (yffLineTriple T).2.2 := by
  have hind := triangle_affineIndependent T
  have hnd := isBaryNonDegenerate_yffLineTriple T hY
  have h1 : firstYffPoint T ∈
      baryLine hind (yffLineTriple T).1 (yffLineTriple T).2.1 (yffLineTriple T).2.2 := by
    rw [firstYffPoint_def, baryPoint_mem_baryLine_iff hind (firstYffWeightSum_pos T).ne']
    exact firstYffPoint_on_yffLineTriple T
  have h2 : secondYffPoint T ∈
      baryLine hind (yffLineTriple T).1 (yffLineTriple T).2.1 (yffLineTriple T).2.2 := by
    rw [secondYffPoint_def, baryPoint_mem_baryLine_iff hind (secondYffWeightSum_pos T).ne']
    exact secondYffPoint_on_yffLineTriple T
  have : FiniteDimensional ℝ
      (baryLine hind (yffLineTriple T).1 (yffLineTriple T).2.1 (yffLineTriple T).2.2).direction :=
    by rw [direction_baryLine hind hnd]; infer_instance
  have hdir :
      line[ℝ, firstYffPoint T, secondYffPoint T].direction =
        (baryLine hind (yffLineTriple T).1 (yffLineTriple T).2.1
          (yffLineTriple T).2.2).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem h1 h2))
    rw [finrank_direction_baryLine hind hnd, direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hY.symm)
  exact (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ _ _) h1).mpr hdir

end YffLineAndTheorem2

end Papers.arxiv_2601_17881
