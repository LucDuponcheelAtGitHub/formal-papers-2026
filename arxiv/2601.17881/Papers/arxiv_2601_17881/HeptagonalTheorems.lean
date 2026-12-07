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

public import Papers.arxiv_2601_17881.HeptagonalAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heptagonal Triangles: Angle, Parallelism, and Triangle-Center Theorems (Theorems 4.3–4.9)

Formalization of Theorems 4.3–4.9 of Section 4 (*Heptagonal Triangles*) of Rabinowitz and
García Capitán, *Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`):

* Theorem 4.3:
  `IsHeptagonalOrdered.direction_incenter_secondYff_eq_reflectFirstYff_C`
  ($X_1 Y_2 \parallel Y_1' C$).
* Theorem 4.4:
  `IsHeptagonalOrdered.cos_angle_C_incenter_secondYff_add_angle_incenter_C_firstYff`,
  `IsHeptagonalOrdered.angle_C_incenter_secondYff_add_angle_incenter_C_firstYff`
  ($\angle C X_1 Y_2 + \angle X_1 C Y_1 = \pi/7$).
* Theorem 4.5: `IsHeptagonalOrdered.heptagonal_yff_nine_angles`
  (formulas for $\angle 1, \dots, \angle 9$ in terms of $\theta = \angle Y_2 X_1 A$).
* Theorem 4.6:
  `IsHeptagonalOrdered.angle_C_incenter_secondYff_eq_angle_firstYff_C_circumcenter`
  ($\angle C X_1 Y_2 = \angle Y_1 C X_3$).
* Theorem 4.7: `footPerpFirstYffAC`,
  `footPerpFirstYffAC_eq_starProjection`,
  `IsHeptagonalOrdered.angle_C_B_ninePointCenter_eq_angle_secondYff_firstYff_foot`
  ($\angle C B X_5 = \angle Y_2 Y_1 P$).
* Theorem 4.8:
  `IsHeptagonalOrdered.angle_schiffler_incenter_secondYff_eq_angle_C_firstYff_secondYff`
  ($\angle X_{21} X_1 Y_2 = \angle C Y_1 Y_2$).
* Theorem 4.9:
  `IsHeptagonalOrdered.angle_incenter_secondYff_firstYff_eq_angle_etc28_C_firstYff`
  ($\angle X_1 Y_2 Y_1 = \angle X_{28} C Y_1$).

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 4, Theorems 4.3–4.9 (`\label{thm:HeptaY1reflect}` through `HeptaX1X28`).

## Formalization Notes
None.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section BarycentricBridge

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private noncomputable def bpt (T : Affine.Triangle ℝ P) (w : ℝ × ℝ × ℝ) : P :=
  baryPoint (T.points 0) (T.points 1) (T.points 2) w.1 w.2.1 w.2.2

private noncomputable def bdispS (T : Affine.Triangle ℝ P) (P₁ P₂ : ℝ × ℝ × ℝ) : V :=
  baryDisp (T.points 0) (T.points 1) (T.points 2)
    (heptaSDisp P₁ P₂).1 (heptaSDisp P₁ P₂).2

private def wsum (w : ℝ × ℝ × ℝ) : ℝ := w.1 + w.2.1 + w.2.2

private theorem IsHeptagonalOrdered.sides_and_inner_eq {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    let al := sideA T / sideC T
    sideA T = al * sideC T ∧ sideB T = heptaBeta al * sideC T ∧
      innerFactorA (T.points 0) (T.points 1) (T.points 2) = sideC T ^ 2 * heptaSA al ∧
      innerFactorB (T.points 0) (T.points 1) (T.points 2) = sideC T ^ 2 * heptaSB al ∧
      innerFactorC (T.points 0) (T.points 1) (T.points 2) = sideC T ^ 2 * heptaSC al := by
  intro al
  have hc := (sideC_pos T).ne'
  have hb := h.sideB_div_sideC_eq
  have ha_eq : sideA T = al * sideC T := (div_mul_cancel₀ _ hc).symm
  have hb_eq : sideB T = heptaBeta al * sideC T := by
    rw [heptaBeta_def, ← hb]
    exact (div_mul_cancel₀ _ hc).symm
  simp only [heptaSA_def, heptaSB_def, heptaSC_def]
  refine ⟨ha_eq, hb_eq, ?_, ?_, ?_⟩
  · linarith [two_mul_innerFactorA_sides T,
      show sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 =
        sideC T ^ 2 * (heptaBeta al ^ 2 + 1 - al ^ 2) by rw [ha_eq, hb_eq]; ring]
  · linarith [two_mul_innerFactorB_sides T,
      show sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2 =
        sideC T ^ 2 * (1 + al ^ 2 - heptaBeta al ^ 2) by rw [ha_eq, hb_eq]; ring]
  · linarith [two_mul_innerFactorC_sides T,
      show sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 =
        sideC T ^ 2 * (al ^ 2 + heptaBeta al ^ 2 - 1) by rw [ha_eq, hb_eq]; ring]

private theorem inner_baryDisp_eq_sideC_sq_mul_heptaDot {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪baryDisp (T.points 0) (T.points 1) (T.points 2) x₁ y₁,
      baryDisp (T.points 0) (T.points 1) (T.points 2) x₂ y₂⟫_ℝ =
      sideC T ^ 2 * heptaDot (sideA T / sideC T) x₁ y₁ x₂ y₂ := by
  have ⟨ha_eq, hb_eq, _, _, hSC⟩ := h.sides_and_inner_eq
  rw [inner_baryDisp, heptaDot_def, hSC, ha_eq, hb_eq]
  field_simp [(sideC_pos T).ne']

private theorem norm_baryDisp_sq_eq_sideC_sq_mul_heptaDot {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) (x y : ℝ) :
    ‖baryDisp (T.points 0) (T.points 1) (T.points 2) x y‖ ^ 2 =
      sideC T ^ 2 * heptaDot (sideA T / sideC T) x y x y := by
  rw [← real_inner_self_eq_norm_sq, inner_baryDisp_eq_sideC_sq_mul_heptaDot h]

private theorem vsub_bpt_eq {T : Affine.Triangle ℝ P} {P₁ P₂ : ℝ × ℝ × ℝ}
    (hs₁ : wsum P₁ ≠ 0) (hs₂ : wsum P₂ ≠ 0) :
    bpt T P₁ -ᵥ bpt T P₂ = (wsum P₁ * wsum P₂)⁻¹ • bdispS T P₁ P₂ := by
  dsimp [bpt, wsum, bdispS] at hs₁ hs₂ ⊢
  rw [baryPoint_vsub_baryPoint _ _ _ hs₁ hs₂, baryDisp_def, heptaSDisp_def,
    smul_add, smul_smul, smul_smul]
  congr 1 <;> (congr 1; field_simp [hs₁, hs₂])

private theorem norm_bdispS_pos {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T)
    {X Q₁ : ℝ × ℝ × ℝ} {nx : ℝ}
    (hX_eq : heptaDot (sideA T / sideC T) (heptaSDisp X Q₁).1 (heptaSDisp X Q₁).2
      (heptaSDisp X Q₁).1 (heptaSDisp X Q₁).2 = nx)
    (hX_pos : 0 < nx) :
    0 < ‖bdispS T X Q₁‖ := by
  have hc_pos := sideC_pos T
  dsimp [bdispS]
  have hsq : 0 < ‖baryDisp (T.points 0) (T.points 1) (T.points 2)
      (heptaSDisp X Q₁).1 (heptaSDisp X Q₁).2‖ ^ 2 := by
    rw [norm_baryDisp_sq_eq_sideC_sq_mul_heptaDot h, hX_eq]
    exact mul_pos (sq_pos_of_pos hc_pos) hX_pos
  nlinarith [norm_nonneg (baryDisp (T.points 0) (T.points 1) (T.points 2)
    (heptaSDisp X Q₁).1 (heptaSDisp X Q₁).2)]

private theorem cos_bpt_angle_pos {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T)
    {P₁ Q₁ R₁ : ℝ × ℝ × ℝ} (hsP : 0 < wsum P₁) (hsQ : 0 < wsum Q₁) (hsR : 0 < wsum R₁)
    {d nu nv : ℝ} (hd_eq : heptaDotPair (sideA T / sideC T) P₁ Q₁ R₁ = d)
    (hnu_eq : heptaDotPair (sideA T / sideC T) P₁ Q₁ P₁ = nu)
    (hnv_eq : heptaDotPair (sideA T / sideC T) R₁ Q₁ R₁ = nv)
    (hd_pos : 0 < d) (hnu_pos : 0 < nu) (hnv_pos : 0 < nv) :
    0 < Real.cos (∠ (bpt T P₁) (bpt T Q₁) (bpt T R₁)) := by
  have hc_pos := sideC_pos T
  rw [heptaDotPair_def, heptaDotSD_def] at hd_eq hnu_eq hnv_eq
  rw [angle, InnerProductGeometry.cos_angle, vsub_bpt_eq hsP.ne' hsQ.ne',
    vsub_bpt_eq hsR.ne' hsQ.ne', inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hn1 := norm_bdispS_pos h hnu_eq hnu_pos
  have hn2 := norm_bdispS_pos h hnv_eq hnv_pos
  dsimp only [bdispS] at hn1 hn2
  rw [bdispS, bdispS, inner_baryDisp_eq_sideC_sq_mul_heptaDot h, hd_eq]
  have h1 : 0 < |(wsum P₁ * wsum Q₁)⁻¹| := abs_pos.mpr (by positivity)
  have h2 : 0 < |(wsum R₁ * wsum Q₁)⁻¹| := abs_pos.mpr (by positivity)
  positivity

private theorem cos_bpt_angle_sq {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T)
    {P₁ Q₁ R₁ : ℝ × ℝ × ℝ} (hsP : 0 < wsum P₁) (hsQ : 0 < wsum Q₁) (hsR : 0 < wsum R₁)
    {d nu nv : ℝ} (hd_eq : heptaDotPair (sideA T / sideC T) P₁ Q₁ R₁ = d)
    (hnu_eq : heptaDotPair (sideA T / sideC T) P₁ Q₁ P₁ = nu)
    (hnv_eq : heptaDotPair (sideA T / sideC T) R₁ Q₁ R₁ = nv)
    (hnu_pos : 0 < nu) (hnv_pos : 0 < nv) :
    Real.cos (∠ (bpt T P₁) (bpt T Q₁) (bpt T R₁)) ^ 2 = d ^ 2 / (nu * nv) := by
  have hc_pos := sideC_pos T
  rw [heptaDotPair_def, heptaDotSD_def] at hd_eq hnu_eq hnv_eq
  rw [angle, InnerProductGeometry.cos_angle, vsub_bpt_eq hsP.ne' hsQ.ne',
    vsub_bpt_eq hsR.ne' hsQ.ne', inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, bdispS, bdispS,
    inner_baryDisp_eq_sideC_sq_mul_heptaDot h, hd_eq]
  simp only [div_pow, mul_pow, sq_abs, norm_baryDisp_sq_eq_sideC_sq_mul_heptaDot h,
    hnu_eq, hnv_eq]
  field_simp [hsP.ne', hsQ.ne', hsR.ne', hc_pos.ne', hnu_pos.ne', hnv_pos.ne']

private theorem hepta_vertex_eq (T : Affine.Triangle ℝ P) :
    T.points 0 = bpt T (1, 0, 0) ∧
      T.points 1 = bpt T (0, 1, 0) ∧
      T.points 2 = bpt T (0, 0, 1) :=
  ⟨(baryPoint_one_zero_zero _ _ _).symm, (baryPoint_zero_one_zero _ _ _).symm,
   (baryPoint_zero_zero_one _ _ _).symm⟩

private theorem baryPoint_eq_bpt_of_proportional (T : Affine.Triangle ℝ P)
    {k : ℝ} (hk : k ≠ 0) {w₁ w₂ w₃ : ℝ} {w : ℝ × ℝ × ℝ}
    (h1 : k * w₁ = w.1) (h2 : k * w₂ = w.2.1) (h3 : k * w₃ = w.2.2) :
    baryPoint (T.points 0) (T.points 1) (T.points 2) w₁ w₂ w₃ = bpt T w := by
  rw [bpt, ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hk, h1, h2, h3]

private theorem IsHeptagonalOrdered.incenter_eq_heptaX1 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    incenterCenter T = bpt T (heptaX1 (sideA T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [incenterCenter_eq_baryPoint]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero hc) ?_ ?_ ?_ <;>
    (simp only [heptaX1_def, heptaBeta_def]
     (try rw [← h.sideB_div_sideC_eq]); field_simp [hc])

private theorem IsHeptagonalOrdered.circumcenter_eq_heptaX3 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    circumcenterCenter T = bpt T (heptaX3 (sideA T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  have ⟨ha_eq, hb_eq, hSA, hSB, hSC⟩ := h.sides_and_inner_eq
  simp only [heptaSA_def, heptaSB_def, heptaSC_def] at hSA hSB hSC
  rw [circumcenterCenter_eq_baryPoint]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 4 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaX3_def, heptaSA_def, heptaSB_def, heptaSC_def]; rw [ha_eq]
     (try rw [hb_eq]); (try rw [hSA]); (try rw [hSB]); (try rw [hSC]); field_simp [hc])

private theorem IsHeptagonalOrdered.ninePoint_eq_heptaX5 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    ninePointCenter T = bpt T (heptaX5 (sideA T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [ninePointCenter_eq_baryPoint]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 4 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaX5_def, heptaBeta_def]; rw [← h.sideB_div_sideC_eq]; field_simp [hc])

private theorem IsHeptagonalOrdered.schiffler_eq_heptaX21 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    schifflerCenter T = bpt T (heptaX21 (sideA T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [schifflerCenter_def]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 4 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaX21_def, heptaBeta_def]; rw [← h.sideB_div_sideC_eq]; field_simp [hc])

private theorem IsHeptagonalOrdered.firstYff_eq_heptaY1 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    firstYffPoint T = bpt T (heptaY1 (sideA T / sideC T) (yffParam T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [firstYffPoint_def]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 2 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaY1_def, heptaBeta_def]
     (try rw [← h.sideB_div_sideC_eq]); field_simp [hc])

private theorem IsHeptagonalOrdered.secondYff_eq_heptaY2 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    secondYffPoint T = bpt T (heptaY2 (sideA T / sideC T) (yffParam T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [secondYffPoint_def]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 2 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaY2_def, heptaBeta_def]
     (try rw [← h.sideB_div_sideC_eq]); field_simp [hc])

private theorem IsHeptagonalOrdered.reflectFirstYff_eq_heptaY1Refl {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    reflectAcrossBC T (firstYffPoint T) =
      bpt T (heptaY1Refl (sideA T / sideC T) (yffParam T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  rw [firstYffPoint_def, reflectAcrossBC_baryPoint T (firstYffWeightSum_pos T).ne']
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 4 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaY1Refl_def, heptaBeta_def]
     (try rw [← h.sideB_div_sideC_eq]); field_simp [hc])

private theorem IsHeptagonalOrdered.etc28_eq_heptaX28 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    etc28Center T = bpt T (heptaX28 (sideA T / sideC T)) := by
  have hc := (sideC_pos T).ne'
  have ⟨ha_eq, hb_eq, hSA, hSB, hSC⟩ := h.sides_and_inner_eq
  simp only [heptaSA_def, heptaSB_def, heptaSC_def] at hSA hSB hSC
  rw [etc28Center_def]
  refine baryPoint_eq_bpt_of_proportional T (inv_ne_zero (pow_ne_zero 7 hc)) ?_ ?_ ?_ <;>
    (simp only [heptaX28_def, heptaSA_def, heptaSB_def, heptaSC_def]; rw [ha_eq, hb_eq]
     (try rw [hSA]); (try rw [hSB]); (try rw [hSC]); field_simp [hc])

private theorem wsum_unit_eq :
    wsum (1, 0, 0) = 1 ∧ wsum (0, 1, 0) = 1 ∧ wsum (0, 0, 1) = 1 :=
  ⟨by dsimp [wsum]; norm_num, by dsimp [wsum]; norm_num, by dsimp [wsum]; norm_num⟩

private theorem wsum_unit_pos :
    0 < wsum (1, 0, 0) ∧ 0 < wsum (0, 1, 0) ∧ 0 < wsum (0, 0, 1) :=
  ⟨by rw [wsum_unit_eq.1]; exact zero_lt_one,
   by rw [wsum_unit_eq.2.1]; exact zero_lt_one,
   by rw [wsum_unit_eq.2.2]; exact zero_lt_one⟩

private theorem wsum_unit_ne :
    wsum (1, 0, 0) ≠ 0 ∧ wsum (0, 1, 0) ≠ 0 ∧ wsum (0, 0, 1) ≠ 0 :=
  ⟨wsum_unit_pos.1.ne', wsum_unit_pos.2.1.ne', wsum_unit_pos.2.2.ne'⟩

private theorem heptaX1_sum_pos {al : ℝ} (hal1 : 56 / 25 < al) : 0 < wsum (heptaX1 al) := by
  dsimp only [wsum]
  simp only [heptaX1_def, heptaBeta_def]
  nlinarith

private theorem heptaX3_sum_pos {al : ℝ} (hPal : al ^ 3 - 2 * al ^ 2 - al + 1 = 0)
    (hal1 : 56 / 25 < al) : 0 < wsum (heptaX3 al) := by
  rw [show wsum (heptaX3 al) = al ^ 2 + al / 2 by
    dsimp only [wsum]
    simp only [heptaX3_def, heptaSA_def, heptaSB_def, heptaSC_def, heptaBeta_def]
    linear_combination
      (-al ^ 5 / 2 + al ^ 4 + 3 * al ^ 3 / 2 - 3 * al ^ 2 / 2 - al / 2) * hPal]
  positivity

private theorem heptaX5_sum_pos {al : ℝ} (hPal : al ^ 3 - 2 * al ^ 2 - al + 1 = 0)
    (hal1 : 56 / 25 < al) : 0 < wsum (heptaX5 al) := by
  rw [show wsum (heptaX5 al) = 4 * al ^ 2 + 2 * al by
    dsimp only [wsum]
    simp only [heptaX5_def, heptaBeta_def]
    linear_combination (-2 * al ^ 5 + 4 * al ^ 4 + 6 * al ^ 3 - 6 * al ^ 2 - 2 * al) * hPal]
  positivity

private theorem heptaX21_sum_pos {al : ℝ} (hal1 : 56 / 25 < al) (hal2 : al < 9 / 4) :
    0 < wsum (heptaX21 al) := by
  dsimp only [wsum]
  simp only [heptaX21_def, heptaBeta_def]
  have : 1 < al ^ 2 - al - 1 := by nlinarith
  have : 0 < al ^ 2 - al - 1 + 1 - al := by nlinarith only [hal1]
  have : 0 < 1 + al - (al ^ 2 - al - 1) := by nlinarith only [hal1, hal2]
  have : 0 < al + (al ^ 2 - al - 1) - 1 := by nlinarith only [hal1]
  positivity

private theorem heptaY1_sum_pos {al mu : ℝ} (hal1 : 56 / 25 < al) (hmu1 : 37 / 50 < mu)
    (hmu2 : mu < 3 / 4) : 0 < wsum (heptaY1 al mu) := by
  dsimp only [wsum]
  simp only [heptaY1_def, heptaBeta_def]
  nlinarith [show 1 < al ^ 2 - al - 1 by nlinarith]

private theorem heptaY2_sum_pos {al mu : ℝ} (hal1 : 56 / 25 < al) (hmu1 : 37 / 50 < mu)
    (hmu2 : mu < 3 / 4) : 0 < wsum (heptaY2 al mu) := by
  dsimp only [wsum]
  simp only [heptaY2_def, heptaBeta_def]
  nlinarith [show 1 < al ^ 2 - al - 1 by nlinarith]

private theorem heptaY1Refl_sum_ne {al mu : ℝ} (hal1 : 56 / 25 < al) (hmu1 : 37 / 50 < mu)
    (hmu2 : mu < 3 / 4) : wsum (heptaY1Refl al mu) ≠ 0 := by
  rw [show wsum (heptaY1Refl al mu) = -al ^ 2 * wsum (heptaY1 al mu) by
    dsimp only [wsum]
    simp only [heptaY1Refl_def, heptaY1_def]
    ring]
  exact mul_ne_zero (neg_ne_zero.mpr (by nlinarith)) (heptaY1_sum_pos hal1 hmu1 hmu2).ne'

private theorem heptaPFoot_sum_pos {al mu : ℝ} (hal1 : 56 / 25 < al) (hmu1 : 37 / 50 < mu)
    (hmu2 : mu < 3 / 4) : 0 < wsum (heptaPFoot al mu) := by
  rw [show wsum (heptaPFoot al mu) = heptaBeta al ^ 2 * wsum (heptaY1 al mu) by
    dsimp only [wsum]
    simp only [heptaPFoot_def, heptaY1_def]
    ring]
  exact mul_pos (sq_pos_of_ne_zero (by rw [heptaBeta_def]; nlinarith))
    (heptaY1_sum_pos hal1 hmu1 hmu2)

private theorem heptaX28_sum_pos {al : ℝ} (hPal : al ^ 3 - 2 * al ^ 2 - al + 1 = 0)
    (hal1 : 56 / 25 < al) : 0 < wsum (heptaX28 al) := by
  dsimp [wsum]
  exact etc28_sum_pos hPal hal1

end BarycentricBridge

section Theorem43Parallelism

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Theorem 4.3: in an ordered heptagonal triangle $ABC$, if
$Y_1'$ is the reflection of $Y_1$ across side $BC$, then $X_1 Y_2 \parallel Y_1' C$. -/
theorem IsHeptagonalOrdered.direction_incenter_secondYff_eq_reflectFirstYff_C
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    (affineSpan ℝ ({incenterCenter T, secondYffPoint T} : Set P)).direction =
      (affineSpan ℝ ({reflectAcrossBC T (firstYffPoint T), T.points 2} : Set P)).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    Submodule.span_singleton_eq_span_singleton]
  have ⟨hal1, hal2, hmu1, hmu2, hAlg⟩ := h.alg_data
  set al := sideA T / sideC T
  set mu := yffParam T / sideC T
  have hsX1 := (heptaX1_sum_pos hal1).ne'
  have hsY2 := (heptaY2_sum_pos hal1 hmu1 hmu2).ne'
  have hsY1r := heptaY1Refl_sum_ne hal1 hmu1 hmu2
  have hsC := wsum_unit_ne.2.2
  have hx1_ne : (heptaSDisp (heptaX1 al) (heptaY2 al mu)).1 ≠ 0 := by
    have hneg : 0 < -(heptaSDisp (heptaX1 al) (heptaY2 al mu)).1 :=
      (show -(heptaSDisp (heptaX1 al) (heptaY2 al mu)).1 =
        heptaPoly9 al mu (-1) 1 2 1 (-1) (-3) 0 (-1) 1 by
          simp only [heptaSDisp_def, heptaX1_def, heptaY2_def, heptaBeta_def, heptaPoly9_def]
          linear_combination (al ^ 2 - al * mu - mu + 1) * hAlg.1) ▸
        hepta_r_pos hal1 hal2 hmu1 hmu2
    linarith
  have hx2_pos : 0 < (heptaSDisp (heptaY1Refl al mu) (0, 0, 1)).1 := by
    simp only [heptaSDisp_def, heptaY1Refl_def, heptaBeta_def]
    nlinarith [show 1 < al ^ 2 - al - 1 by nlinarith]
  set k := ((wsum (0, 0, 1) * wsum (heptaY1Refl al mu))⁻¹ *
      (heptaSDisp (heptaY1Refl al mu) (0, 0, 1)).1) /
    ((wsum (heptaY2 al mu) * wsum (heptaX1 al))⁻¹ *
      (heptaSDisp (heptaX1 al) (heptaY2 al mu)).1)
  have hk_ne : k ≠ 0 :=
    div_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero hsC hsY1r)) hx2_pos.ne')
      (mul_ne_zero (inv_ne_zero (mul_ne_zero hsY2 hsX1)) hx1_ne)
  refine ⟨Units.mk0 k hk_ne, ?_⟩
  rw [Units.smul_def, ← neg_vsub_eq_vsub_rev (secondYffPoint T) (incenterCenter T),
    ← neg_vsub_eq_vsub_rev (T.points 2) (reflectAcrossBC T (firstYffPoint T)),
    smul_neg, neg_inj, h.secondYff_eq_heptaY2, h.incenter_eq_heptaX1, (hepta_vertex_eq T).2.2,
    h.reflectFirstYff_eq_heptaY1Refl, vsub_bpt_eq hsY2 hsX1, vsub_bpt_eq hsC hsY1r,
    bdispS, bdispS, smul_smul, baryDisp_smul, baryDisp_smul]
  have hs1 : heptaSDisp (heptaY2 al mu) (heptaX1 al) =
      (-(heptaSDisp (heptaX1 al) (heptaY2 al mu)).1,
       -(heptaSDisp (heptaX1 al) (heptaY2 al mu)).2) := by
    simp only [heptaSDisp_def]; ext <;> ring
  have hs2 : heptaSDisp (0, 0, 1) (heptaY1Refl al mu) =
      (-(heptaSDisp (heptaY1Refl al mu) (0, 0, 1)).1,
       -(heptaSDisp (heptaY1Refl al mu) (0, 0, 1)).2) := by
    simp only [heptaSDisp_def]; ext <;> ring
  rw [hs1, hs2]
  congr 1
  · dsimp [k]; field_simp [hsC, hsY1r, hsY2, hsX1, hx1_ne]
  · dsimp [k]; field_simp [hsC, hsY1r, hsY2, hsX1, hx1_ne]
    linear_combination thm43_cross_eq_zero hAlg

end Theorem43Parallelism

section PositiveConeAndTheorem44

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem angle_add_of_mem_pos_cone {u v w : V} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hw : w = s • u + t • v)
    (hnotcol : ⟪u, v⟫_ℝ ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2) :
    InnerProductGeometry.angle u w + InnerProductGeometry.angle w v =
      InnerProductGeometry.angle u v := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left, norm_zero] at hnotcol; norm_num at hnotcol
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right, norm_zero] at hnotcol; norm_num at hnotcol
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set γ := InnerProductGeometry.angle u v
  set α := InnerProductGeometry.angle u w
  set β := InnerProductGeometry.angle w v
  have hcosγ : Real.cos γ = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := InnerProductGeometry.cos_angle u v
  have hinner_uv : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ * Real.cos γ := by
    rw [hcosγ]; field_simp [ha.ne', hb.ne']
  have hsinγ_pos : 0 < Real.sin γ := by
    have hsq : 0 < Real.sin γ ^ 2 := by
      rw [Real.sin_sq, hcosγ, div_pow, mul_pow, lt_sub_iff_add_lt, zero_add,
        div_lt_one (by positivity)]
      exact hnotcol
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)]
  have hw_sq :
      ‖w‖ ^ 2 = (s * ‖u‖ + t * ‖v‖ * Real.cos γ) ^ 2 + (t * ‖v‖ * Real.sin γ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v, hinner_uv]
    linear_combination -(t * ‖v‖) ^ 2 * Real.sin_sq_add_cos_sq γ
  have hc : 0 < ‖w‖ := by
    have h1 : 0 < (t * ‖v‖ * Real.sin γ) ^ 2 := by positivity
    nlinarith only [hw_sq, h1, sq_nonneg (s * ‖u‖ + t * ‖v‖ * Real.cos γ), norm_nonneg w]
  have hcosα : Real.cos α = (s * ‖u‖ + t * ‖v‖ * Real.cos γ) / ‖w‖ := by
    have huw : ⟪u, w⟫_ℝ = ‖u‖ * (s * ‖u‖ + t * ‖v‖ * Real.cos γ) := by
      rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [real_inner_self_eq_norm_sq, hinner_uv]
      ring
    rw [InnerProductGeometry.cos_angle, huw]
    field_simp [ha.ne', hc.ne']
  have hcosβ : Real.cos β = (s * ‖u‖ * Real.cos γ + t * ‖v‖) / ‖w‖ := by
    have hwv : ⟪w, v⟫_ℝ = ‖v‖ * (s * ‖u‖ * Real.cos γ + t * ‖v‖) := by
      rw [hw, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hinner_uv]
      ring
    rw [InnerProductGeometry.cos_angle, hwv]
    field_simp [hb.ne', hc.ne']
  generalize ha_def : ‖u‖ = a at ha hinner_uv hw_sq hcosα hcosβ
  generalize hb_def : ‖v‖ = b at hb hinner_uv hw_sq hcosα hcosβ
  generalize hc_def : ‖w‖ = c at hc hw_sq hcosα hcosβ
  have hsinα_nn := Real.sin_nonneg_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg u w) (InnerProductGeometry.angle_le_pi u w)
  have hsinβ_nn := Real.sin_nonneg_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg w v) (InnerProductGeometry.angle_le_pi w v)
  have hsin2 := Real.sin_sq γ
  have hsinα : Real.sin α = t * b * Real.sin γ / c := by
    have hsq : Real.sin α ^ 2 = (t * b * Real.sin γ / c) ^ 2 := by
      rw [Real.sin_sq, hcosα]; field_simp [hc.ne']; rw [hw_sq, mul_pow, mul_pow, hsin2]; ring
    nlinarith [show 0 ≤ t * b * Real.sin γ / c by positivity]
  have hsinβ : Real.sin β = s * a * Real.sin γ / c := by
    have hsq : Real.sin β ^ 2 = (s * a * Real.sin γ / c) ^ 2 := by
      rw [Real.sin_sq, hcosβ]; field_simp [hc.ne']; rw [hw_sq, mul_pow, mul_pow, hsin2]; ring
    nlinarith [show 0 ≤ s * a * Real.sin γ / c by positivity]
  have hcos_sum : Real.cos (α + β) = Real.cos γ := by
    rw [Real.cos_add, hcosα, hcosβ, hsinα, hsinβ]
    field_simp [hc.ne']
    rw [hw_sq, mul_pow, mul_pow, hsin2]
    ring
  have hab_le_pi : α + β ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hsin_sum : Real.sin (α + β) = Real.sin γ := by
      rw [Real.sin_add, hsinα, hcosβ, hcosα, hsinβ]
      field_simp [hc.ne']
      rw [hw_sq, mul_pow, mul_pow, hsin2]
      ring
    have hle2 : α + β ≤ 2 * Real.pi := by
      linarith [InnerProductGeometry.angle_le_pi u w, InnerProductGeometry.angle_le_pi w v]
    have hnn : 0 ≤ Real.sin (α + β - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hnn
    linarith
  exact Real.injOn_cos
    ⟨add_nonneg (InnerProductGeometry.angle_nonneg u w)
      (InnerProductGeometry.angle_nonneg w v), hab_le_pi⟩
    ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩ hcos_sum

private theorem angle_lt_pi_div_seven_of_cos_gt {x : ℝ} (hxpi : x ≤ Real.pi)
    (hcos : Real.cos (Real.pi / 7) < Real.cos x) : x < Real.pi / 7 := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with h | hgt
  · rw [← h] at hcos; linarith
  · linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hxpi hgt]

variable {P : Type*} [MetricSpace P] [NormedAddTorsor V P]

private theorem IsHeptagonalOrdered.cos_angle_bounds_theorem44 {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    let α := ∠ (T.points 2) (incenterCenter T) (secondYffPoint T)
    let β := ∠ (incenterCenter T) (T.points 2) (firstYffPoint T)
    Real.cos (Real.pi / 7) < Real.cos α ∧ Real.cos (Real.pi / 7) < Real.cos β ∧
      (Real.cos (α + β) - Real.cos (Real.pi / 7)) *
        (Real.cos (α - β) - Real.cos (Real.pi / 7)) = 0 := by
  intro α β
  have ⟨hal1, hal2, hmu1, hmu2, hAlg⟩ := h.alg_data
  set al := sideA T / sideC T
  set mu := yffParam T / sideC T
  have hc_pos := sideC_pos T
  have hsX1 := heptaX1_sum_pos hal1
  have hsY2 := heptaY2_sum_pos hal1 hmu1 hmu2
  have hsY1 := heptaY1_sum_pos hal1 hmu1 hmu2
  have hsC := wsum_unit_pos.2.2
  have hda := hepta_small_dots_a hAlg
  have hdb := hepta_small_dots_b hAlg
  generalize hda_def : r_d_CX1_Y2X1 al mu = da
  generalize hnua_def : r_n_CX1 al mu = nua
  generalize hnva_def : r_n_Y2X1 al mu = nva
  generalize hdb_def : r_d_X1C_Y1C al mu = db
  generalize hnvb_def : r_n_Y1C al mu = nvb
  generalize hbe_def : heptaBeta al / 2 = hb2
  have ⟨hda_pos, hdb_pos, hnua', hnva', hnvb'⟩ :
      0 < da ∧ 0 < db ∧ 0 < nua ∧ 0 < nva ∧ 0 < nvb :=
    ⟨hda_def ▸ hepta_r_pos hal1 hal2 hmu1 hmu2, hdb_def ▸ hepta_r_pos hal1 hal2 hmu1 hmu2,
     hnua_def ▸ hepta_r_pos hal1 hal2 hmu1 hmu2, hnva_def ▸ hepta_r_pos hal1 hal2 hmu1 hmu2,
     hnvb_def ▸ hepta_r_pos hal1 hal2 hmu1 hmu2⟩
  have hcos_pi7_eq : Real.cos (Real.pi / 7) = hb2 := by
    rw [← hbe_def]
    have hb1 := h.sideB_eq_two_mul_cos_mul_sideC
    have hb2' := h.sideB_div_sideC_eq
    rw [heptaBeta_def, ← hb2']
    field_simp [hc_pos.ne']
    linarith
  have hα_rw : α = ∠ (bpt T (0, 0, 1)) (bpt T (heptaX1 al)) (bpt T (heptaY2 al mu)) := by
    dsimp [α]
    rw [h.incenter_eq_heptaX1, h.secondYff_eq_heptaY2, (hepta_vertex_eq T).2.2]
  have hβ_rw : β = ∠ (bpt T (heptaX1 al)) (bpt T (0, 0, 1)) (bpt T (heptaY1 al mu)) := by
    dsimp [β]
    rw [h.incenter_eq_heptaX1, h.firstYff_eq_heptaY1, (hepta_vertex_eq T).2.2]
  have hcosα_sq : Real.cos α ^ 2 = da ^ 2 / (nua * nva) :=
    hα_rw ▸ cos_bpt_angle_sq h hsC hsX1 hsY2
      (hda_def ▸ hda.1) (hnua_def ▸ hda.2.1) (hnva_def ▸ hda.2.2.1) hnua' hnva'
  have hcosα_pos : 0 < Real.cos α :=
    hα_rw ▸ cos_bpt_angle_pos h hsC hsX1 hsY2
      (hda_def ▸ hda.1) (hnua_def ▸ hda.2.1) (hnva_def ▸ hda.2.2.1) hda_pos hnua' hnva'
  have hcosβ_sq : Real.cos β ^ 2 = db ^ 2 / (nua * nvb) :=
    hβ_rw ▸ cos_bpt_angle_sq h hsX1 hsC hsY1
      (hdb_def ▸ hda.2.2.2.1) ((heptaDot_sdisp_neg al _ _ _ _).trans (hnua_def ▸ hda.2.1))
      (hnvb_def ▸ hda.2.2.2.2.1) hnua' hnvb'
  have hcosβ_pos : 0 < Real.cos β :=
    hβ_rw ▸ cos_bpt_angle_pos h hsX1 hsC hsY1
      (hdb_def ▸ hda.2.2.2.1) ((heptaDot_sdisp_neg al _ _ _ _).trans (hnua_def ▸ hda.2.1))
      (hnvb_def ▸ hda.2.2.2.2.1) hdb_pos hnua' hnvb'
  have hcos_pi7_pos : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hltα : Real.cos (Real.pi / 7) < Real.cos α := by
    have hsq : Real.cos (Real.pi / 7) ^ 2 < Real.cos α ^ 2 := by
      rw [hcosα_sq, hcos_pi7_eq, lt_div_iff₀ (mul_pos hnua' hnva'), ← sub_pos, ← hda_def,
        ← hnua_def, ← hnva_def, ← hbe_def, hdb.2.2.2.2.2.2.2.2.1]
      exact hepta_r_pos hal1 hal2 hmu1 hmu2
    nlinarith only [hsq, hcos_pi7_pos, hcosα_pos]
  have hltβ : Real.cos (Real.pi / 7) < Real.cos β := by
    have hsq : Real.cos (Real.pi / 7) ^ 2 < Real.cos β ^ 2 := by
      rw [hcosβ_sq, hcos_pi7_eq, lt_div_iff₀ (mul_pos hnua' hnvb'), ← sub_pos, ← hdb_def,
        ← hnua_def, ← hnvb_def, ← hbe_def, hdb.2.2.2.2.2.2.2.2.2]
      exact hepta_r_pos hal1 hal2 hmu1 hmu2
    nlinarith only [hsq, hcos_pi7_pos, hcosβ_pos]
  refine ⟨hltα, hltβ, ?_⟩
  have htrig :
      (Real.cos (α + β) - Real.cos (Real.pi / 7)) *
        (Real.cos (α - β) - Real.cos (Real.pi / 7)) =
      Real.cos α ^ 2 + Real.cos β ^ 2 + Real.cos (Real.pi / 7) ^ 2 -
        2 * Real.cos α * Real.cos β * Real.cos (Real.pi / 7) - 1 := by
    rw [Real.cos_add, Real.cos_sub]
    ring_nf
    rw [Real.sin_sq α, Real.sin_sq β]
    ring
  rw [htrig]
  generalize hna_def : nua * nva = na
  generalize hnb_def : nvb * nua = nb
  have hnb_eq : nua * nvb = nb := by rw [mul_comm, hnb_def]
  have hna_pos : 0 < na := hna_def ▸ mul_pos hnua' hnva'
  have hnb_pos : 0 < nb := hnb_def ▸ mul_pos hnvb' hnua'
  set Q := da ^ 2 * nb + db ^ 2 * na + hb2 ^ 2 * na * nb - na * nb
  set R := 2 * hb2 * da * db * Real.sqrt (na * nb)
  have hquad : Q ^ 2 = 4 * hb2 ^ 2 * da ^ 2 * db ^ 2 * na * nb := by
    have hq0 := thm44_quad_eq hAlg
    dsimp only at hq0
    rw [hda_def, hdb_def, hnua_def, hnva_def, hnvb_def, hbe_def, hna_def, mul_comm nua nvb,
      hnb_def] at hq0
    exact hq0
  have hsq : Real.sqrt (na * nb) ^ 2 = na * nb :=
    Real.sq_sqrt (mul_nonneg hna_pos.le hnb_pos.le)
  have hlin0 : Q - R = 0 ∨ Q + R = 0 := mul_eq_zero.mp (by
    dsimp [Q, R]
    linear_combination hquad - 4 * hb2 ^ 2 * da ^ 2 * db ^ 2 * hsq)
  have hcos_prod : Real.cos α * Real.cos β = da * db / Real.sqrt (na * nb) := by
    have hsqp : (Real.cos α * Real.cos β) ^ 2 = (da * db / Real.sqrt (na * nb)) ^ 2 := by
      rw [mul_pow, hcosα_sq, hcosβ_sq, div_pow, hsq, hna_def, hnb_eq]
      ring
    have hdiff :
        (Real.cos α * Real.cos β - da * db / Real.sqrt (na * nb)) *
          (Real.cos α * Real.cos β + da * db / Real.sqrt (na * nb)) = 0 := by
      linear_combination hsqp
    have hsum_pos : 0 < Real.cos α * Real.cos β + da * db / Real.sqrt (na * nb) := by
      positivity
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  have hsqrt_ne : Real.sqrt (na * nb) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hna_pos hnb_pos)
  have hlin_comb :
      ∀ (s : ℝ), Q + s * R = 0 →
        Real.cos α ^ 2 + Real.cos β ^ 2 + Real.cos (Real.pi / 7) ^ 2 +
          s * (2 * Real.cos α * Real.cos β * Real.cos (Real.pi / 7)) - 1 = 0 := by
    intro s hs
    dsimp [Q, R] at hs
    rw [hcosα_sq, hcosβ_sq, hcos_pi7_eq, hna_def, hnb_eq,
      show 2 * Real.cos α * Real.cos β * hb2 = 2 * hb2 * (Real.cos α * Real.cos β) by ring,
      hcos_prod]
    have h0 :
        (da ^ 2 * nb + db ^ 2 * na + hb2 ^ 2 * na * nb - na * nb +
          s * (2 * hb2 * da * db * Real.sqrt (na * nb))) / (na * nb) = 0 := by
      rw [hs, zero_div]
    convert h0 using 1
    field_simp [hna_pos.ne', hnb_pos.ne', hsqrt_ne]
    linear_combination -s * (2 * da * db * hb2) * hsq
  rcases hlin0 with hminus | hplus
  · have h_m := hlin_comb (-1) (by linear_combination hminus)
    linear_combination h_m
  · exfalso
    have h_other := hlin_comb 1 (by linear_combination hplus)
    have hh := cos_pi_div_seven_gt_half
    have h12 : (1 / 4 : ℝ) < Real.cos α * Real.cos β := by
      nlinarith only [hltα, hltβ, hh, hcos_pi7_pos, hcosα_pos, hcosβ_pos]
    nlinarith only [h_other, h12, hltα, hltβ, hh, hcos_pi7_pos, hcosα_pos, hcosβ_pos]

/-- Theorem 4.4, cosine form:
$\cos(\angle C X_1 Y_2 + \angle X_1 C Y_1) = \cos(\pi/7)$. -/
theorem IsHeptagonalOrdered.cos_angle_C_incenter_secondYff_add_angle_incenter_C_firstYff
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    Real.cos (∠ (T.points 2) (incenterCenter T) (secondYffPoint T) +
      ∠ (incenterCenter T) (T.points 2) (firstYffPoint T)) = Real.cos (Real.pi / 7) := by
  have ⟨hltα, hltβ, hprod⟩ := h.cos_angle_bounds_theorem44
  set α := ∠ (T.points 2) (incenterCenter T) (secondYffPoint T)
  set β := ∠ (incenterCenter T) (T.points 2) (firstYffPoint T)
  have habs_lt : |α - β| < Real.pi / 7 := abs_lt.mpr
    ⟨by linarith [angle_nonneg (T.points 2) (incenterCenter T) (secondYffPoint T),
        angle_lt_pi_div_seven_of_cos_gt (angle_le_pi _ _ _) hltβ],
     by linarith [angle_nonneg (incenterCenter T) (T.points 2) (firstYffPoint T),
        angle_lt_pi_div_seven_of_cos_gt (angle_le_pi _ _ _) hltα]⟩
  have hdiff_gt : Real.cos (Real.pi / 7) < Real.cos (α - β) := by
    rw [← Real.cos_abs (α - β)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs_lt
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hdiff_gt.ne'))

/-- Theorem 4.4, angle sum form:
in an ordered heptagonal triangle $ABC$, $\angle C X_1 Y_2 + \angle X_1 C Y_1 = \pi/7$. -/
theorem IsHeptagonalOrdered.angle_C_incenter_secondYff_add_angle_incenter_C_firstYff
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 2) (incenterCenter T) (secondYffPoint T) +
      ∠ (incenterCenter T) (T.points 2) (firstYffPoint T) = Real.pi / 7 := by
  have ⟨hltα, hltβ, _⟩ := h.cos_angle_bounds_theorem44
  exact Real.injOn_cos ⟨add_nonneg (angle_nonneg _ _ _) (angle_nonneg _ _ _),
    by linarith [angle_lt_pi_div_seven_of_cos_gt (angle_le_pi _ _ _) hltα,
      angle_lt_pi_div_seven_of_cos_gt (angle_le_pi _ _ _) hltβ, Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    h.cos_angle_C_incenter_secondYff_add_angle_incenter_C_firstYff

end PositiveConeAndTheorem44

section Theorem45NineAngles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem affineIndependent_of_perm {f g : Fin 3 → P} (hf : AffineIndependent ℝ f)
    (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ) (hfg : g = f ∘ σ) :
    AffineIndependent ℝ g :=
  hfg ▸ hf.comp_embedding ⟨σ, hσ⟩

private theorem vsub_noncollinear_of_affineIndependent {X Y Z : P}
    (h : AffineIndependent ℝ ![X, Y, Z]) :
    ⟪X -ᵥ Z, Y -ᵥ Z⟫_ℝ ^ 2 < ‖X -ᵥ Z‖ ^ 2 * ‖Y -ᵥ Z‖ ^ 2 := by
  set u := X -ᵥ Z
  set v := Y -ᵥ Z
  have hli : LinearIndependent ℝ ![u, v] := by
    have h0 := affineIndependent_iff_linearIndependent_vsub ℝ ![X, Y, Z] 2 |>.mp h
    rw [show (![u, v] : Fin 2 → V) = (fun i : { x : Fin 3 // x ≠ 2 } ↦
        ![X, Y, Z] i.1 -ᵥ ![X, Y, Z] 2) ∘ ![⟨0, by decide⟩, ⟨1, by decide⟩] by
      ext i; fin_cases i <;> rfl]
    exact h0.comp _ (by decide)
  have hvsq : 0 < ‖v‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hli.ne_zero 1 (by simp [h0]))
  have hne : u ≠ (⟪u, v⟫_ℝ / ‖v‖ ^ 2) • v := by
    intro h0
    have hc : ∑ i : Fin 2, ![1, -(⟪u, v⟫_ℝ / ‖v‖ ^ 2)] i • ![u, v] i = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : ℝ) • u + (-(⟪u, v⟫_ℝ / ‖v‖ ^ 2)) • v = 0
      rw [one_smul, neg_smul]
      (conv_lhs => arg 1; rw [h0])
      rw [add_neg_cancel]
    have h0' := Fintype.linearIndependent_iff.mp hli _ hc (0 : Fin 2)
    simp at h0'
  have hpos : 0 < ‖u - (⟪u, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v] at hpos
  simp only [RCLike.conj_to_real] at hpos
  have hpos' : 0 < ‖u‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
    convert hpos using 1; field_simp [hvsq.ne']; ring
  rwa [sub_pos, div_lt_iff₀ hvsq] at hpos'

private theorem angle_add_of_vsub_pos_comb {A₀ B₀ C₀ X₀ : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : X₀ -ᵥ C₀ = a • (A₀ -ᵥ C₀) + b • (B₀ -ᵥ C₀))
    (hABC : AffineIndependent ℝ ![A₀, B₀, C₀]) :
    ∠ A₀ C₀ X₀ + ∠ X₀ C₀ B₀ = ∠ A₀ C₀ B₀ := by
  rw [angle, angle, angle]
  exact angle_add_of_mem_pos_cone ha hb hX (vsub_noncollinear_of_affineIndependent hABC)

private theorem incenter_vsub_vertices (T : Affine.Triangle ℝ P) :
    let s := sideA T + sideB T + sideC T
    incenterCenter T -ᵥ T.points 0 = (s⁻¹ * sideB T) • (T.points 1 -ᵥ T.points 0) +
      (s⁻¹ * sideC T) • (T.points 2 -ᵥ T.points 0) ∧
    incenterCenter T -ᵥ T.points 1 = (s⁻¹ * sideA T) • (T.points 0 -ᵥ T.points 1) +
      (s⁻¹ * sideC T) • (T.points 2 -ᵥ T.points 1) ∧
    incenterCenter T -ᵥ T.points 2 = (s⁻¹ * sideA T) • (T.points 0 -ᵥ T.points 2) +
      (s⁻¹ * sideB T) • (T.points 1 -ᵥ T.points 2) := by
  intro s
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hs : s ≠ 0 := by dsimp [s]; positivity
  rw [incenterCenter_eq_baryPoint]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => arg 2; rw [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [baryPoint_vsub_baryPoint _ _ _ hs (by norm_num),
      ← vsub_sub_vsub_cancel_right (T.points 1) (T.points 0) (T.points 2),
      ← neg_vsub_eq_vsub_rev (T.points 0) (T.points 2),
      show s⁻¹ * sideA T - (1 + 0 + 0)⁻¹ * 1 = -(s⁻¹ * sideB T) - (s⁻¹ * sideC T) by
        dsimp [s] at hs ⊢; field_simp [hs]; ring]
    module
  · conv_lhs => arg 2; rw [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
    rw [baryPoint_vsub_baryPoint _ _ _ hs (by norm_num),
      ← vsub_sub_vsub_cancel_right (T.points 0) (T.points 1) (T.points 2),
      ← neg_vsub_eq_vsub_rev (T.points 1) (T.points 2),
      show s⁻¹ * sideB T - (0 + 1 + 0)⁻¹ * 1 = -(s⁻¹ * sideA T) - (s⁻¹ * sideC T) by
        dsimp [s] at hs ⊢; field_simp [hs]; ring]
    module
  · conv_lhs => arg 2; rw [← baryPoint_zero_zero_one (T.points 0) (T.points 1) (T.points 2)]
    rw [baryPoint_vsub_baryPoint _ _ _ hs (by norm_num)]
    dsimp [s]
    simp only [zero_add, inv_one, mul_zero, sub_zero]

private theorem affineIndependent_of_vsub_C_comb {A₀ B₀ C₀ X₀ : P} {a b : ℝ}
    (hABC : AffineIndependent ℝ ![A₀, B₀, C₀])
    (hX : X₀ -ᵥ C₀ = a • (A₀ -ᵥ C₀) + b • (B₀ -ᵥ C₀)) (ha : a ≠ 0) :
    AffineIndependent ℝ ![B₀, X₀, C₀] := by
  rw [affineIndependent_iff_of_fintype] at hABC ⊢
  intro g hg hsum
  have hv : g 0 • (B₀ -ᵥ C₀) + g 1 • (X₀ -ᵥ C₀) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ g ![B₀, X₀, C₀]
      (by simpa using hg) C₀] at hsum
    simpa [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] using hsum
  rw [hX] at hv
  have hsum0 :
      ∑ i : Fin 3, ![g 1 * a, g 0 + g 1 * b, -(g 1 * a + (g 0 + g 1 * b))] i = 0 := by
    simp [Fin.sum_univ_three, Fin.isValue]; ring
  have hw : (Finset.univ.weightedVSub ![A₀, B₀, C₀])
      ![g 1 * a, g 0 + g 1 * b, -(g 1 * a + (g 0 + g 1 * b))] = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ _ _
      (by simpa using hsum0) C₀, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change (g 1 * a) • (A₀ -ᵥ C₀) + (g 0 + g 1 * b) • (B₀ -ᵥ C₀) +
      -(g 1 * a + (g 0 + g 1 * b)) • (C₀ -ᵥ C₀) = 0
    rw [vsub_self, smul_zero, add_zero, ← hv]
    module
  have hres := hABC _ hsum0 hw
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by simpa using hres 0)).resolve_right ha
  have hg0 : g 0 = 0 := by have h1 := hres 1; simpa [hg1] using h1
  have hg2 : g 2 = 0 := by simp [Fin.sum_univ_three] at hg; linarith
  intro i
  fin_cases i <;> assumption

private theorem affineIndependent_BX1C (T : Affine.Triangle ℝ P) :
    AffineIndependent ℝ ![T.points 1, incenterCenter T, T.points 2] := by
  have := sideA_pos T; have := sideB_pos T; have := sideC_pos T
  exact affineIndependent_of_vsub_C_comb (triangle_affineIndependent T)
    (incenter_vsub_vertices T).2.2 (by positivity)

private theorem affineIndependent_CX1A (T : Affine.Triangle ℝ P) :
    AffineIndependent ℝ ![T.points 2, incenterCenter T, T.points 0] := by
  have := sideA_pos T; have := sideB_pos T; have := sideC_pos T
  exact affineIndependent_of_perm (affineIndependent_of_vsub_C_comb
    (affineIndependent_of_perm T.independent ![1, 0, 2] (by decide)
      (by ext i; fin_cases i <;> rfl))
    ((incenter_vsub_vertices T).2.2.trans (add_comm _ _)) (by positivity))
    ![2, 1, 0] (by decide) (by ext i; fin_cases i <;> rfl)

private theorem bisector_angle_eq {A₀ B₀ C₀ X₀ : P} {k b c : ℝ} (hk : k ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hnB : ‖B₀ -ᵥ A₀‖ = c) (hnC : ‖C₀ -ᵥ A₀‖ = b)
    (hX : X₀ -ᵥ A₀ = (k * b) • (B₀ -ᵥ A₀) + (k * c) • (C₀ -ᵥ A₀)) :
    ∠ B₀ A₀ X₀ = ∠ X₀ A₀ C₀ := by
  apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  rw [angle, angle, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, hX,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left,
    inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (C₀ -ᵥ A₀) (B₀ -ᵥ A₀), hnB, hnC]
  simp only [RCLike.conj_to_real]
  field_simp [hb, hc, hk]
  ring

private theorem incenter_bisects_angles {T : Affine.Triangle ℝ P} :
    ∠ (T.points 1) (T.points 0) (incenterCenter T) =
      ∠ (incenterCenter T) (T.points 0) (T.points 2) ∧
    ∠ (T.points 0) (T.points 1) (incenterCenter T) =
      ∠ (incenterCenter T) (T.points 1) (T.points 2) ∧
    ∠ (T.points 0) (T.points 2) (incenterCenter T) =
      ∠ (incenterCenter T) (T.points 2) (T.points 1) := by
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hk : (sideA T + sideB T + sideC T)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have ⟨hvA, hvB, hvC⟩ := incenter_vsub_vertices T
  exact ⟨bisector_angle_eq hk hb.ne' hc.ne'
      (by rw [← dist_eq_norm_vsub V, dist_comm, sideC_def])
      (by rw [← dist_eq_norm_vsub V, sideB_def]) hvA,
    bisector_angle_eq hk ha.ne' hc.ne'
      (by rw [← dist_eq_norm_vsub V, sideC_def])
      (by rw [← dist_eq_norm_vsub V, dist_comm, sideA_def]) hvB,
    bisector_angle_eq hk ha.ne' hb.ne'
      (by rw [← dist_eq_norm_vsub V, dist_comm, sideB_def])
      (by rw [← dist_eq_norm_vsub V, sideA_def]) hvC⟩

/-- Theorem 4.5: in an ordered heptagonal triangle $ABC$ with
$\theta = \angle Y_2 X_1 A$, the nine angles $\angle 1, \dots, \angle 9$ satisfy
$\angle 1 = \angle 9 = 2\pi/7$, $\angle 2 = 9\pi/14 - \theta$, $\angle 3 = \pi/14$,
$\angle 4 = \theta - \pi/2$, $\angle 5 = 11\pi/14$, $\angle 6 = 4\pi/7 - \theta$, and
$\angle 7 = \angle 8 = \pi/7$. -/
theorem IsHeptagonalOrdered.heptagonal_yff_nine_angles {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    let θ := ∠ (secondYffPoint T) (incenterCenter T) (T.points 0)
    ∠ (incenterCenter T) (T.points 0) (T.points 2) = 2 * Real.pi / 7 ∧
      ∠ (secondYffPoint T) (incenterCenter T) (T.points 2) = 9 * Real.pi / 14 - θ ∧
      ∠ (T.points 0) (T.points 2) (incenterCenter T) = Real.pi / 14 ∧
      ∠ (incenterCenter T) (T.points 2) (firstYffPoint T) = θ - Real.pi / 2 ∧
      ∠ (T.points 1) (incenterCenter T) (T.points 2) = 11 * Real.pi / 14 ∧
      ∠ (firstYffPoint T) (T.points 2) (T.points 1) = 4 * Real.pi / 7 - θ ∧
      ∠ (incenterCenter T) (T.points 1) (T.points 2) = Real.pi / 7 ∧
      ∠ (T.points 0) (T.points 1) (incenterCenter T) = Real.pi / 7 ∧
      ∠ (T.points 1) (T.points 0) (incenterCenter T) = 2 * Real.pi / 7 := by
  intro θ
  have := sideA_pos T
  have := sideB_pos T
  have := sideC_pos T
  have ⟨hbisA, hbisB, hbisC⟩ := incenter_bisects_angles (T := T)
  have ⟨hvA, hvB, hvC⟩ := incenter_vsub_vertices T
  have hsumA : ∠ (T.points 1) (T.points 0) (incenterCenter T) +
      ∠ (incenterCenter T) (T.points 0) (T.points 2) = 4 * Real.pi / 7 := h.angle_A ▸
    angle_add_of_vsub_pos_comb (by positivity) (by positivity) hvA (affineIndependent_of_perm
      T.independent ![1, 2, 0] (by decide) (by ext i; fin_cases i <;> rfl))
  have hsumB : ∠ (T.points 0) (T.points 1) (incenterCenter T) +
      ∠ (incenterCenter T) (T.points 1) (T.points 2) = 2 * Real.pi / 7 := h.angle_B ▸
    angle_add_of_vsub_pos_comb (by positivity) (by positivity) hvB (affineIndependent_of_perm
      T.independent ![0, 2, 1] (by decide) (by ext i; fin_cases i <;> rfl))
  have hsumC : ∠ (T.points 0) (T.points 2) (incenterCenter T) +
      ∠ (incenterCenter T) (T.points 2) (T.points 1) = Real.pi / 7 := h.angle_C ▸
    angle_add_of_vsub_pos_comb (by positivity) (by positivity) hvC (triangle_affineIndependent T)
  have hang1 : ∠ (incenterCenter T) (T.points 0) (T.points 2) = 2 * Real.pi / 7 := by linarith
  have hang7 : ∠ (incenterCenter T) (T.points 1) (T.points 2) = Real.pi / 7 := by linarith
  have hang3 : ∠ (T.points 0) (T.points 2) (incenterCenter T) = Real.pi / 14 := by linarith
  have hangX1CB : ∠ (incenterCenter T) (T.points 2) (T.points 1) = Real.pi / 14 := by linarith
  have hang5 : ∠ (T.points 1) (incenterCenter T) (T.points 2) = 11 * Real.pi / 14 := by
    have hpi := angle_add_angle_add_angle_eq_pi (incenterCenter T)
      (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1))
    rw [angle_comm (T.points 1) (T.points 2) (incenterCenter T), hangX1CB, hang7,
      angle_comm (T.points 2) (incenterCenter T) (T.points 1)] at hpi
    linarith
  have hangCX1A : ∠ (T.points 2) (incenterCenter T) (T.points 0) = 9 * Real.pi / 14 := by
    have hpi := angle_add_angle_add_angle_eq_pi (incenterCenter T)
      (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    rw [angle_comm (T.points 2) (T.points 0) (incenterCenter T), hang1,
      angle_comm (incenterCenter T) (T.points 2) (T.points 0), hang3, angle_comm] at hpi
    linarith
  have ⟨hal1, hal2, hmu1, hmu2, hAlg⟩ := h.alg_data
  set al := sideA T / sideC T
  set mu := yffParam T / sideC T
  have hsX1 := heptaX1_sum_pos hal1
  have hsY2 := heptaY2_sum_pos hal1 hmu1 hmu2
  have hsY1 := heptaY1_sum_pos hal1 hmu1 hmu2
  have hsC := wsum_unit_ne.2.2
  have hsA := wsum_unit_ne.1
  have hsB := wsum_unit_ne.2.1
  have hbe_pos : 0 < heptaBeta al := by rw [heptaBeta_def]; nlinarith only [hal1]
  have hal_pos : 0 < al := by linarith only [hal1]
  have hmu_pos : 0 < mu := by linarith only [hmu1]
  have hbe_ne' : al ^ 2 - al - 1 ≠ 0 := hbe_pos.ne'
  have hsX1_ne' : 1 + (al ^ 2 - al - 1) + al ≠ 0 := by
    dsimp only [wsum] at hsX1; simp only [heptaX1_def, heptaBeta_def] at hsX1; linarith
  have hsY1_ne' : mu ^ 2 + (al - mu) * (al ^ 2 - al - 1 - mu) +
      mu * (al ^ 2 - al - 1 - mu) ≠ 0 := by
    dsimp only [wsum] at hsY1; simp only [heptaY1_def, heptaBeta_def] at hsY1; linarith
  have hsY2_ne' : (al - mu) * (al ^ 2 - al - 1 - mu) + mu ^ 2 + mu * (al - mu) ≠ 0 := by
    dsimp only [wsum] at hsY2; simp only [heptaY2_def, heptaBeta_def] at hsY2; linarith
  let s1 := (heptaBeta al * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).1 -
    al * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).2) /
      (heptaBeta al * wsum (heptaX1 al) * wsum (heptaY2 al mu))
  let s2 := (-heptaBeta al * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).1 -
    (heptaBeta al + 1) * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).2) /
      (heptaBeta al * wsum (heptaX1 al) * wsum (heptaY2 al mu))
  have hs1_pos : 0 < s1 := div_pos ((show heptaBeta al *
      (heptaSDisp (heptaY2 al mu) (heptaX1 al)).1 -
      al * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).2 =
      heptaPoly9 al mu (-3) 2 7 3 (-2) (-7) 0 (-1) 0 by
    simp only [heptaSDisp_def, heptaX1_def, heptaY2_def, heptaBeta_def, heptaPoly9_def]
    linear_combination
      (al ^ 4 - al ^ 3 * mu - al ^ 2 * mu + al * mu ^ 2 - al * mu + al - 3 * mu + 3) * hAlg.1) ▸
    hepta_r_pos hal1 hal2 hmu1 hmu2) (mul_pos (mul_pos hbe_pos hsX1) hsY2)
  have hs2_pos : 0 < s2 := div_pos ((show -heptaBeta al *
      (heptaSDisp (heptaY2 al mu) (heptaX1 al)).1 -
      (heptaBeta al + 1) * (heptaSDisp (heptaY2 al mu) (heptaX1 al)).2 =
      heptaPoly9 al mu 0 0 0 (-2) 1 4 1 0 (-3) by
    simp only [heptaSDisp_def, heptaX1_def, heptaY2_def, heptaBeta_def, heptaPoly9_def]
    linear_combination (al ^ 2 * mu - al * mu ^ 2 + al * mu - mu ^ 2 + 2 * mu) * hAlg.1) ▸
    hepta_r_pos hal1 hal2 hmu1 hmu2) (mul_pos (mul_pos hbe_pos hsX1) hsY2)
  have hcone_Y2 : secondYffPoint T -ᵥ incenterCenter T =
      s1 • (T.points 0 -ᵥ incenterCenter T) + s2 • (T.points 2 -ᵥ incenterCenter T) := by
    rw [h.secondYff_eq_heptaY2, h.incenter_eq_heptaX1, (hepta_vertex_eq T).1,
      (hepta_vertex_eq T).2.2, vsub_bpt_eq hsY2.ne' hsX1.ne', vsub_bpt_eq hsA hsX1.ne',
      vsub_bpt_eq hsC hsX1.ne', bdispS, bdispS, bdispS, baryDisp_smul, baryDisp_smul,
      baryDisp_smul, baryDisp_smul, baryDisp_smul, ← baryDisp_add]
    congr 1 <;>
      (dsimp only [s1, s2]
       field_simp [hbe_pos.ne', hsX1.ne', hsY2.ne', hsA, hsC]
       dsimp only [wsum]
       simp only [heptaSDisp_def, heptaX1_def, heptaY2_def, heptaBeta_def]
       ring)
  have hang2 : ∠ (secondYffPoint T) (incenterCenter T) (T.points 2) = 9 * Real.pi / 14 - θ := by
    linarith [show θ + ∠ (secondYffPoint T) (incenterCenter T) (T.points 2) = 9 * Real.pi / 14 by
      rw [← hangCX1A, angle_comm (T.points 2) (incenterCenter T) (T.points 0)]
      dsimp [θ]
      rw [angle_comm (secondYffPoint T) (incenterCenter T) (T.points 0)]
      exact angle_add_of_vsub_pos_comb hs1_pos hs2_pos hcone_Y2 (affineIndependent_of_perm
        (affineIndependent_CX1A T) ![2, 0, 1] (by decide) (by ext i; fin_cases i <;> rfl))]
  have hang4 : ∠ (incenterCenter T) (T.points 2) (firstYffPoint T) = θ - Real.pi / 2 := by
    have h44 := h.angle_C_incenter_secondYff_add_angle_incenter_C_firstYff
    rw [angle_comm (T.points 2) (incenterCenter T) (secondYffPoint T)] at h44
    linarith
  let t1 := mu ^ 2 * wsum (heptaX1 al) / (al * wsum (heptaY1 al mu))
  let t2 := ((al - mu) * (heptaBeta al - mu) * al - mu ^ 2 * heptaBeta al) /
    (al * wsum (heptaY1 al mu))
  have hcone_Y1 : firstYffPoint T -ᵥ T.points 2 =
      t1 • (incenterCenter T -ᵥ T.points 2) + t2 • (T.points 1 -ᵥ T.points 2) := by
    rw [h.firstYff_eq_heptaY1, h.incenter_eq_heptaX1, (hepta_vertex_eq T).2.1,
      (hepta_vertex_eq T).2.2, vsub_bpt_eq hsY1.ne' hsC, vsub_bpt_eq hsX1.ne' hsC,
      vsub_bpt_eq hsB hsC, bdispS, bdispS, bdispS, baryDisp_smul, baryDisp_smul,
      baryDisp_smul, baryDisp_smul, baryDisp_smul, ← baryDisp_add]
    congr 1 <;>
      (dsimp only [t1, t2]
       field_simp [hal_pos.ne', hsY1.ne', hsX1.ne', hsB, hsC]
       dsimp only [wsum]
       simp only [heptaSDisp_def, heptaX1_def, heptaY1_def, heptaBeta_def]
       ring)
  have hang6 : ∠ (firstYffPoint T) (T.points 2) (T.points 1) = 4 * Real.pi / 7 - θ := by
    linarith [show ∠ (incenterCenter T) (T.points 2) (firstYffPoint T) +
        ∠ (firstYffPoint T) (T.points 2) (T.points 1) = Real.pi / 14 from hangX1CB ▸
      angle_add_of_vsub_pos_comb
        (div_pos (mul_pos (pow_pos hmu_pos 2) hsX1) (mul_pos hal_pos hsY1))
        (div_pos (cone1_t2_pos hAlg.1 hal1 hal2 hmu1 hmu2) (mul_pos hal_pos hsY1))
        hcone_Y1 (affineIndependent_of_perm (affineIndependent_BX1C T) ![1, 0, 2] (by decide)
          (by ext i; fin_cases i <;> rfl))]
  exact ⟨hang1, hang2, hang3, hang4, hang5, hang6, hang7, by linarith, by linarith⟩

end Theorem45NineAngles

section Theorems46To49

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem angle_eq_of_bpt_cos_data {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) (P₁ Q₁ R₁ P₂ Q₂ R₂ : ℝ × ℝ × ℝ)
    (hs : 0 < wsum P₁ ∧ 0 < wsum Q₁ ∧ 0 < wsum R₁ ∧ 0 < wsum P₂ ∧ 0 < wsum Q₂ ∧ 0 < wsum R₂)
    {d1 nu1 nv1 d2 nu2 nv2 : ℝ}
    (heq : heptaDotPair (sideA T / sideC T) P₁ Q₁ R₁ = d1 ∧
      heptaDotPair (sideA T / sideC T) P₁ Q₁ P₁ = nu1 ∧
      heptaDotPair (sideA T / sideC T) R₁ Q₁ R₁ = nv1 ∧
      heptaDotPair (sideA T / sideC T) P₂ Q₂ R₂ = d2 ∧
      heptaDotPair (sideA T / sideC T) P₂ Q₂ P₂ = nu2 ∧
      heptaDotPair (sideA T / sideC T) R₂ Q₂ R₂ = nv2)
    (hp : 0 < d1 ∧ 0 < d2 ∧ 0 < nu1 ∧ 0 < nv1 ∧ 0 < nu2 ∧ 0 < nv2)
    (hsq_eq : d1 ^ 2 * (nu2 * nv2) = d2 ^ 2 * (nu1 * nv1)) :
    ∠ (bpt T P₁) (bpt T Q₁) (bpt T R₁) = ∠ (bpt T P₂) (bpt T Q₂) (bpt T R₂) := by
  have h1p := cos_bpt_angle_pos h hs.1 hs.2.1 hs.2.2.1 heq.1 heq.2.1 heq.2.2.1 hp.1 hp.2.2.1
    hp.2.2.2.1
  have h2p := cos_bpt_angle_pos h hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 heq.2.2.2.1 heq.2.2.2.2.1
    heq.2.2.2.2.2 hp.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  have h1s := cos_bpt_angle_sq h hs.1 hs.2.1 hs.2.2.1 heq.1 heq.2.1 heq.2.2.1 hp.2.2.1 hp.2.2.2.1
  have h2s := cos_bpt_angle_sq h hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 heq.2.2.2.1 heq.2.2.2.2.1
    heq.2.2.2.2.2 hp.2.2.2.2.1 hp.2.2.2.2.2
  have hsq : Real.cos (∠ (bpt T P₁) (bpt T Q₁) (bpt T R₁)) ^ 2 =
      Real.cos (∠ (bpt T P₂) (bpt T Q₂) (bpt T R₂)) ^ 2 := by
    rw [h1s, h2s, div_eq_div_iff (mul_ne_zero hp.2.2.1.ne' hp.2.2.2.1.ne')
      (mul_ne_zero hp.2.2.2.2.1.ne' hp.2.2.2.2.2.ne')]
    exact hsq_eq
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ (by nlinarith)

private theorem alg_r_pos {al mu : ℝ}
    (hA : 56 / 25 < al ∧ al < 9 / 4 ∧ 37 / 50 < mu ∧ mu < 3 / 4 ∧ HeptaAlg al mu)
    {c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ}
    (hm : heptaPoly9Margin c00 c10 c20 c01 c11 c21 c02 c12 c22 := by
      dsimp [heptaPoly9Margin]; norm_num) :
    0 < heptaPoly9 al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 :=
  hepta_r_pos hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hm

private theorem IsHeptagonalOrdered.angle_eq_of_hepta_alg {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T)
    (P₁ Q₁ R₁ P₂ Q₂ R₂ : ℝ × ℝ × ℝ) {d1 nu1 nv1 d2 nu2 nv2 : ℝ}
    (hs : 56 / 25 < sideA T / sideC T ∧ sideA T / sideC T < 9 / 4 ∧
        37 / 50 < yffParam T / sideC T ∧ yffParam T / sideC T < 3 / 4 ∧
        HeptaAlg (sideA T / sideC T) (yffParam T / sideC T) →
      0 < wsum P₁ ∧ 0 < wsum Q₁ ∧ 0 < wsum R₁ ∧
        0 < wsum P₂ ∧ 0 < wsum Q₂ ∧ 0 < wsum R₂)
    (heq : HeptaAlg (sideA T / sideC T) (yffParam T / sideC T) →
      heptaDotPair (sideA T / sideC T) P₁ Q₁ R₁ = d1 ∧
        heptaDotPair (sideA T / sideC T) P₁ Q₁ P₁ = nu1 ∧
        heptaDotPair (sideA T / sideC T) R₁ Q₁ R₁ = nv1 ∧
        heptaDotPair (sideA T / sideC T) P₂ Q₂ R₂ = d2 ∧
        heptaDotPair (sideA T / sideC T) P₂ Q₂ P₂ = nu2 ∧
        heptaDotPair (sideA T / sideC T) R₂ Q₂ R₂ = nv2)
    (hp : 56 / 25 < sideA T / sideC T ∧ sideA T / sideC T < 9 / 4 ∧
        37 / 50 < yffParam T / sideC T ∧ yffParam T / sideC T < 3 / 4 ∧
        HeptaAlg (sideA T / sideC T) (yffParam T / sideC T) →
      0 < d1 ∧ 0 < d2 ∧ 0 < nu1 ∧ 0 < nv1 ∧ 0 < nu2 ∧ 0 < nv2)
    (hsq_eq : HeptaAlg (sideA T / sideC T) (yffParam T / sideC T) →
      d1 ^ 2 * (nu2 * nv2) = d2 ^ 2 * (nu1 * nv1)) :
    ∠ (bpt T P₁) (bpt T Q₁) (bpt T R₁) = ∠ (bpt T P₂) (bpt T Q₂) (bpt T R₂) :=
  let hA := h.alg_data
  angle_eq_of_bpt_cos_data h P₁ Q₁ R₁ P₂ Q₂ R₂
    (hs hA) (heq hA.2.2.2.2) (hp hA) (hsq_eq hA.2.2.2.2)

/-- Theorem 4.6: in an ordered heptagonal triangle $ABC$,
$\angle C X_1 Y_2 = \angle Y_1 C X_3$. -/
theorem IsHeptagonalOrdered.angle_C_incenter_secondYff_eq_angle_firstYff_C_circumcenter
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 2) (incenterCenter T) (secondYffPoint T) =
      ∠ (firstYffPoint T) (T.points 2) (circumcenterCenter T) := by
  rw [h.incenter_eq_heptaX1, h.secondYff_eq_heptaY2, h.firstYff_eq_heptaY1,
    h.circumcenter_eq_heptaX3, (hepta_vertex_eq T).2.2]
  exact h.angle_eq_of_hepta_alg _ _ _ _ _ _
    (fun hA ↦ ⟨wsum_unit_pos.2.2, heptaX1_sum_pos hA.1,
      heptaY2_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1, heptaY1_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1,
      wsum_unit_pos.2.2, heptaX3_sum_pos hA.2.2.2.2.1 hA.1⟩)
    (fun hAlg ↦
      ⟨(hepta_small_dots_a hAlg).1, (hepta_small_dots_a hAlg).2.1,
        (hepta_small_dots_a hAlg).2.2.1, (hepta_small_dots_a hAlg).2.2.2.2.2.1,
        (hepta_small_dots_a hAlg).2.2.2.2.1, (hepta_small_dots_a hAlg).2.2.2.2.2.2.1⟩)
    (fun hA ↦ ⟨alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA,
      alg_r_pos hA⟩)
    (fun hAlg ↦ (hepta_thm46_47_polys hAlg).1)

/-- Foot $P$ of the perpendicular dropped from the first Yff point $Y_1$ to side line $AC$. -/
noncomputable def footPerpFirstYffAC (T : Affine.Triangle ℝ P) : P :=
  ((⟪firstYffPoint T -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫_ℝ / sideB T ^ 2) •
    (T.points 2 -ᵥ T.points 0)) +ᵥ T.points 0

/-- Definitional unfolding of `footPerpFirstYffAC`. -/
theorem footPerpFirstYffAC_def (T : Affine.Triangle ℝ P) :
    footPerpFirstYffAC T = ((⟪firstYffPoint T -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫_ℝ /
      sideB T ^ 2) • (T.points 2 -ᵥ T.points 0)) +ᵥ T.points 0 := by rfl

/-- The foot $P$ lies on the side line $AC$. -/
theorem footPerpFirstYffAC_mem_line (T : Affine.Triangle ℝ P) :
    footPerpFirstYffAC T ∈ line[ℝ, T.points 0, T.points 2] :=
  AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _
    (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ _ _)
      (left_mem_affineSpan_pair ℝ _ _))) (left_mem_affineSpan_pair ℝ _ _)

/-- The segment $Y_1 P$ is perpendicular to $AC$. -/
theorem footPerpFirstYffAC_perp (T : Affine.Triangle ℝ P) :
    ⟪firstYffPoint T -ᵥ footPerpFirstYffAC T, T.points 2 -ᵥ T.points 0⟫_ℝ = 0 := by
  rw [footPerpFirstYffAC_def, vsub_vadd_eq_vsub_sub, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, ← sideB_def]
  field_simp [(sideB_pos T).ne']
  ring

/-- Characterization of `footPerpFirstYffAC T` via `Submodule.starProjection` onto the direction of
side line $AC$. -/
theorem footPerpFirstYffAC_eq_starProjection (T : Affine.Triangle ℝ P) :
    footPerpFirstYffAC T =
      (line[ℝ, T.points 0, T.points 2]).direction.starProjection
        (firstYffPoint T -ᵥ T.points 0) +ᵥ T.points 0 := by
  have hmem :
      footPerpFirstYffAC T -ᵥ T.points 0 ∈ (line[ℝ, T.points 0, T.points 2]).direction := by
    rw [footPerpFirstYffAC_def, vadd_vsub, direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have horth :
      ∀ w ∈ (line[ℝ, T.points 0, T.points 2]).direction,
        ⟪firstYffPoint T -ᵥ T.points 0 - (footPerpFirstYffAC T -ᵥ T.points 0), w⟫_ℝ = 0 := by
    intro w hw
    rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨t, rfl⟩
    rw [vsub_sub_vsub_cancel_right, inner_smul_right, footPerpFirstYffAC_perp T, mul_zero]
  rw [(line[ℝ, T.points 0, T.points 2]).direction.eq_starProjection_of_mem_of_inner_eq_zero
      hmem horth, vsub_vadd]

private theorem IsHeptagonalOrdered.footPerpFirstYffAC_eq_heptaPFoot {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    footPerpFirstYffAC T = bpt T (heptaPFoot (sideA T / sideC T) (yffParam T / sideC T)) := by
  have ⟨hal1, hal2, hmu1, hmu2, _⟩ := h.alg_data
  have hc := (sideC_pos T).ne'
  have ⟨_, hb_eq, _, _, _⟩ := h.sides_and_inner_eq
  set al := sideA T / sideC T
  set mu := yffParam T / sideC T
  have hsY1 := (heptaY1_sum_pos hal1 hmu1 hmu2).ne'
  have hsP := (heptaPFoot_sum_pos hal1 hmu1 hmu2).ne'
  have hsA := wsum_unit_ne.1
  have hCA :
      T.points 2 -ᵥ T.points 0 = baryDisp (T.points 0) (T.points 1) (T.points 2) (-1) 0 := by
    rw [baryDisp_def, neg_one_smul, zero_smul, add_zero, neg_vsub_eq_vsub_rev]
  have hbe_ne : heptaBeta al ≠ 0 := by rw [heptaBeta_def]; nlinarith
  have ht_val :
      ⟪firstYffPoint T -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫_ℝ / sideB T ^ 2 =
        (heptaDot al (heptaSDisp (heptaY1 al mu) (1, 0, 0)).1
          (heptaSDisp (heptaY1 al mu) (1, 0, 0)).2 (-1) 0) /
          (heptaBeta al ^ 2 * wsum (heptaY1 al mu)) := by
    rw [div_eq_mul_inv, h.firstYff_eq_heptaY1, hCA, (hepta_vertex_eq T).1,
      vsub_bpt_eq hsY1 hsA, bdispS, inner_smul_left, RCLike.conj_to_real, hb_eq, wsum_unit_eq.1,
      ← (hepta_vertex_eq T).1, inner_baryDisp_eq_sideC_sq_mul_heptaDot h,
      show sideA T / sideC T = al from rfl]
    field_simp [hc, hsY1, hbe_ne]
  have hsP_eq : wsum (heptaPFoot al mu) = heptaBeta al ^ 2 * wsum (heptaY1 al mu) := by
    dsimp only [wsum]; simp only [heptaPFoot_def]; ring
  have hd1 : (heptaSDisp (heptaPFoot al mu) (1, 0, 0)).1 =
      -heptaDot al (heptaSDisp (heptaY1 al mu) (1, 0, 0)).1
        (heptaSDisp (heptaY1 al mu) (1, 0, 0)).2 (-1) 0 := by
    simp only [heptaSDisp_def, heptaPFoot_def]; ring
  have hd2 : (heptaSDisp (heptaPFoot al mu) (1, 0, 0)).2 = 0 := by
    simp only [heptaSDisp_def, heptaPFoot_def]; ring
  have hrhs : bpt T (heptaPFoot al mu) -ᵥ T.points 0 =
      (wsum (heptaPFoot al mu) * wsum (1, 0, 0))⁻¹ •
        bdispS T (heptaPFoot al mu) (1, 0, 0) := by
    rw [(hepta_vertex_eq T).1]
    exact vsub_bpt_eq hsP hsA
  apply vsub_left_cancel (p := T.points 0)
  rw [footPerpFirstYffAC_def, vadd_vsub, ht_val, hCA, hrhs, bdispS, baryDisp_smul, baryDisp_smul]
  congr 1
  · rw [hsP_eq, hd1, wsum_unit_eq.1]
    field_simp [hsY1, hbe_ne]
  · rw [hd2]
    ring

/-- Theorem 4.7: in an ordered heptagonal triangle $ABC$, if $P$ is the
foot of the perpendicular from $Y_1$ to $AC$, then $\angle C B X_5 = \angle Y_2 Y_1 P$. -/
theorem IsHeptagonalOrdered.angle_C_B_ninePointCenter_eq_angle_secondYff_firstYff_foot
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 2) (T.points 1) (ninePointCenter T) =
      ∠ (secondYffPoint T) (firstYffPoint T) (footPerpFirstYffAC T) := by
  rw [h.ninePoint_eq_heptaX5, h.secondYff_eq_heptaY2, h.firstYff_eq_heptaY1,
    h.footPerpFirstYffAC_eq_heptaPFoot, (hepta_vertex_eq T).2.2, (hepta_vertex_eq T).2.1]
  exact h.angle_eq_of_hepta_alg _ _ _ _ _ _
    (fun hA ↦ ⟨wsum_unit_pos.2.2, wsum_unit_pos.2.1, heptaX5_sum_pos hA.2.2.2.2.1 hA.1,
      heptaY2_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1, heptaY1_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1,
      heptaPFoot_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1⟩)
    (fun hAlg ↦
      ⟨(hepta_small_dots_a hAlg).2.2.2.2.2.2.2.1, (hepta_small_dots_a hAlg).2.2.2.2.2.2.2.2.1,
        (hepta_small_dots_a hAlg).2.2.2.2.2.2.2.2.2.1,
        (hepta_small_dots_a hAlg).2.2.2.2.2.2.2.2.2.2,
        (hepta_small_dots_b hAlg).1, (hepta_small_dots_b hAlg).2.1⟩)
    (fun hA ↦ ⟨alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA,
      alg_r_pos hA⟩)
    (fun hAlg ↦ (hepta_thm46_47_polys hAlg).2)

/-- Theorem 4.8: in an ordered heptagonal triangle $ABC$,
$\angle X_{21} X_1 Y_2 = \angle C Y_1 Y_2$, where $X_{21}$ is the Schiffler point
`schifflerCenter T`. -/
theorem IsHeptagonalOrdered.angle_schiffler_incenter_secondYff_eq_angle_C_firstYff_secondYff
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (schifflerCenter T) (incenterCenter T) (secondYffPoint T) =
      ∠ (T.points 2) (firstYffPoint T) (secondYffPoint T) := by
  rw [h.schiffler_eq_heptaX21, h.incenter_eq_heptaX1, h.secondYff_eq_heptaY2,
    h.firstYff_eq_heptaY1, (hepta_vertex_eq T).2.2]
  exact h.angle_eq_of_hepta_alg _ _ _ _ _ _
    (fun hA ↦ ⟨heptaX21_sum_pos hA.1 hA.2.1, heptaX1_sum_pos hA.1,
      heptaY2_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1, wsum_unit_pos.2.2,
      heptaY1_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1, heptaY2_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1⟩)
    (fun hAlg ↦
      ⟨(hepta_small_dots_b hAlg).2.2.1, (hepta_small_dots_b hAlg).2.2.2.1,
        (hepta_small_dots_a hAlg).2.2.1, (hepta_small_dots_b hAlg).2.2.2.2.1,
        (heptaDot_sdisp_neg (sideA T / sideC T) _ _ _ _).trans
          (hepta_small_dots_a hAlg).2.2.2.2.1,
        (hepta_small_dots_b hAlg).1⟩)
    (fun hA ↦ ⟨alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA,
      alg_r_pos hA⟩)
    (fun hAlg ↦ (hepta_thm48_49_polys hAlg).1)

/-- Theorem 4.9: in an ordered heptagonal triangle $ABC$,
$\angle X_1 Y_2 Y_1 = \angle X_{28} C Y_1$. -/
theorem IsHeptagonalOrdered.angle_incenter_secondYff_firstYff_eq_angle_etc28_C_firstYff
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (incenterCenter T) (secondYffPoint T) (firstYffPoint T) =
      ∠ (etc28Center T) (T.points 2) (firstYffPoint T) := by
  rw [h.incenter_eq_heptaX1, h.secondYff_eq_heptaY2, h.firstYff_eq_heptaY1,
    h.etc28_eq_heptaX28, (hepta_vertex_eq T).2.2]
  exact h.angle_eq_of_hepta_alg _ _ _ _ _ _
    (fun hA ↦ ⟨heptaX1_sum_pos hA.1, heptaY2_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1,
      heptaY1_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1, heptaX28_sum_pos hA.2.2.2.2.1 hA.1,
      wsum_unit_pos.2.2, heptaY1_sum_pos hA.1 hA.2.2.1 hA.2.2.2.1⟩)
    (fun hAlg ↦
      ⟨(heptaDot_sdisp_neg (sideA T / sideC T) _ _ _ _).trans
          (hepta_small_dots_b hAlg).2.2.2.2.2.1,
        (heptaDot_sdisp_neg (sideA T / sideC T) _ _ _ _).trans
          (hepta_small_dots_a hAlg).2.2.1,
        (heptaDot_sdisp_neg (sideA T / sideC T) _ _ _ _).trans
          (hepta_small_dots_b hAlg).1,
        (hepta_small_dots_b hAlg).2.2.2.2.2.2.1,
        (hepta_small_dots_b hAlg).2.2.2.2.2.2.2.1,
        (hepta_small_dots_a hAlg).2.2.2.2.1⟩)
    (fun hA ↦ ⟨alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA, alg_r_pos hA,
      alg_r_pos hA⟩)
    (fun hAlg ↦ (hepta_thm48_49_polys hAlg).2)

end Theorems46To49

end Papers.arxiv_2601_17881
