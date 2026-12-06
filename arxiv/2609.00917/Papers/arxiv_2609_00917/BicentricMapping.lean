module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00917.SpecialCases

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mapping Cyclic Quadrilaterals to Bicentric Isosceles Trapezoids

Formalization of Appendix A of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`):

* Normalization `normalizeLambda` mapping a cross ratio `λ ∈ (1, ∞)` to `[2, ∞)` via
  `λ ↦ λ / (λ - 1)` when `λ < 2`.
* Unit-circle contact points `appContactPoint` and tangent-intersection bicentric corners
  `appBicentricCorner` forming a bicentric isosceles trapezoid (`appBicentricCorner_cospherical`,
  `appBicentricCCW_isTangential`, `appBicentricCCW_isStrictlyPosConvex`), whose discrete harmonic
  center is the incenter `0`.
* Exact cross-ratio match `paperCrossRatio_appBicentricCorner` and unique Möbius transport
  `exists_psl_map_to_appBicentricCorner` in `PSL(2, ℂ)`.

## Main declarations

* `Papers.arxiv_2609_00917.normalizeLambda`, `Papers.arxiv_2609_00917.appParamA`,
  `Papers.arxiv_2609_00917.appParamB`, `Papers.arxiv_2609_00917.appContactPoint`,
  `Papers.arxiv_2609_00917.appBicentricCorner`, `Papers.arxiv_2609_00917.appBicentricCCW`.
* `Papers.arxiv_2609_00917.appBicentricCorner_cospherical`,
  `Papers.arxiv_2609_00917.appBicentricCCW_isStrictlyPosConvex`,
  `Papers.arxiv_2609_00917.appBicentricCCW_isTangential`,
  `Papers.arxiv_2609_00917.appBicentricCCW_min_at_zero`.
* `Papers.arxiv_2609_00917.paperCrossRatio_appBicentricCorner`,
  `Papers.arxiv_2609_00917.exists_psl_map_to_appBicentricCorner`,
  `Papers.arxiv_2609_00917.exists_crossRatio_gt_one_of_cyclic`,
  `Papers.arxiv_2609_00917.exists_psl_map_to_appBicentricCorner_of_cyclic`.

## Source correspondence

* `rippa_insertion.tex` (Appendix A, compiled lines `893–920`, and Section 8 cyclic cross-ratio
  setup): `normalizeLambda`, `appParamA`, `appParamB`, `appContactPoint`, `appBicentricCorner`,
  `appBicentricCorner_cospherical`, `appBicentricCCW_isTangential`,
  `paperCrossRatio_appBicentricCorner`, `exists_psl_map_to_appBicentricCorner`,
  `exists_crossRatio_gt_one_of_cyclic`, and `exists_psl_map_to_appBicentricCorner_of_cyclic`.

## Formalization Notes

None.
-/

public section

open Complex EuclideanGeometry Matrix
open scoped ComplexConjugate EuclideanGeometry MatrixGroups OnePoint

namespace Papers.arxiv_2609_00917

private lemma complexToPlane_apply_re (z : ℂ) : complexToPlane z 0 = z.re := by simp
private lemma complexToPlane_apply_im (z : ℂ) : complexToPlane z 1 = z.im := by simp

/-- Cross-ratio normalization `λ ↦ if λ < 2 then λ / (λ - 1) else λ` satisfying `≥ 2`
whenever `1 < λ`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizeLambda (lam : ℝ) : ℝ :=
  if lam < 2 then lam / (lam - 1) else lam

theorem normalizeLambda_ge_two {lam : ℝ} (hlam : 1 < lam) : 2 ≤ normalizeLambda lam := by
  dsimp [normalizeLambda]
  split_ifs with h
  · rw [le_div_iff₀ (by linarith)]; linarith
  · exact not_lt.mp h

/-- Parameter `a = 1 / √(λ - 1) ∈ (0, 1]` for `λ ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def appParamA (lam : ℝ) : ℝ := 1 / Real.sqrt (lam - 1)

/-- Parameter `b = √(1 - a^2) ∈ [0, 1)` for `λ ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def appParamB (lam : ℝ) : ℝ := Real.sqrt (1 - appParamA lam ^ 2)

theorem appParamA_pos {lam : ℝ} (hlam : 1 < lam) : 0 < appParamA lam :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem appParamA_le_one {lam : ℝ} (hlam : 2 ≤ lam) : appParamA lam ≤ 1 := by
  rw [appParamA, div_le_one (Real.sqrt_pos.mpr (by linarith))]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem appParamA_sq_add_appParamB_sq {lam : ℝ} (hlam : 2 ≤ lam) :
    appParamA lam ^ 2 + appParamB lam ^ 2 = 1 := by
  have hA_le := appParamA_le_one hlam
  have hA_nn := (appParamA_pos (by linarith : 1 < lam)).le
  have hsq_le : appParamA lam ^ 2 ≤ 1 := by nlinarith
  rw [appParamB, Real.sq_sqrt (by linarith)]
  ring

theorem one_add_inv_appParamA_sq {lam : ℝ} (hlam : 1 < lam) :
    1 + 1 / appParamA lam ^ 2 = lam := by
  rw [appParamA, div_pow, one_pow, one_div, one_div, inv_inv, Real.sq_sqrt (by linarith)]
  ring

/-- Unit-circle contact points `p_0 = -a + i b`, `p_1 = i`, `p_2 = a + i b`, `p_3 = -i`. -/
@[nolint defsWithUnderscore]
noncomputable def appContactPoint (lam : ℝ) (k : Fin 4) : ℂ :=
  match k with
  | 0 => ((-appParamA lam : ℝ) : ℂ) + (appParamB lam : ℂ) * Complex.I
  | 1 => Complex.I
  | 2 => ((appParamA lam : ℝ) : ℂ) + (appParamB lam : ℂ) * Complex.I
  | 3 => -Complex.I

theorem norm_appContactPoint {lam : ℝ} (hlam : 2 ≤ lam) (k : Fin 4) :
    ‖appContactPoint lam k‖ = 1 := by
  have hAB := appParamA_sq_add_appParamB_sq hlam
  fin_cases k
  · rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : (appContactPoint lam 0).re * (appContactPoint lam 0).re +
        (appContactPoint lam 0).im * (appContactPoint lam 0).im = 1 := by
      simp only [appContactPoint, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_add, mul_one, add_zero]
      linarith [show (-appParamA lam) * (-appParamA lam) + appParamB lam * appParamB lam =
        appParamA lam ^ 2 + appParamB lam ^ 2 by ring]
    dsimp; rw [h1, Real.sqrt_one]
  · simp [appContactPoint]
  · rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : (appContactPoint lam 2).re * (appContactPoint lam 2).re +
        (appContactPoint lam 2).im * (appContactPoint lam 2).im = 1 := by
      simp only [appContactPoint, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_add, mul_one, add_zero]
      linarith [show appParamA lam * appParamA lam + appParamB lam * appParamB lam =
        appParamA lam ^ 2 + appParamB lam ^ 2 by ring]
    dsimp; rw [h1, Real.sqrt_one]
  · simp [appContactPoint]

theorem appContactPoint_add_prev_ne_zero {lam : ℝ} (hlam : 2 ≤ lam) (k : Fin 4) :
    appContactPoint lam (k - 1) + appContactPoint lam k ≠ 0 := by
  have hA := appParamA_pos (by linarith : 1 < lam)
  have hB_lt : appParamB lam < 1 := by
    have hAB := appParamA_sq_add_appParamB_sq hlam
    have hB_nn : 0 ≤ appParamB lam := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos hA]
  fin_cases k <;> dsimp <;> intro h0 <;>
  · have hre := congrArg Complex.re h0; simp [appContactPoint] at hre; linarith

/-- Bicentric corner `b_k = 2 p_{k-1} p_k / (p_{k-1} + p_k)` constructed from the four
unit-circle contact points `p_k`. -/
@[nolint defsWithUnderscore]
noncomputable def appBicentricCorner (lam : ℝ) : Polygon ℂ 4 :=
  ⟨fun k ↦ 2 * appContactPoint lam (k - 1) * appContactPoint lam k /
    (appContactPoint lam (k - 1) + appContactPoint lam k)⟩

private lemma appBicentricCorner_explicit {lam : ℝ} (hlam : 2 ≤ lam) :
    appBicentricCorner lam 0 = -(((1 + appParamB lam) / appParamA lam : ℝ) : ℂ) - Complex.I ∧
    appBicentricCorner lam 1 = -(((1 - appParamB lam) / appParamA lam : ℝ) : ℂ) + Complex.I ∧
    appBicentricCorner lam 2 = (((1 - appParamB lam) / appParamA lam : ℝ) : ℂ) + Complex.I ∧
    appBicentricCorner lam 3 = (((1 + appParamB lam) / appParamA lam : ℝ) : ℂ) - Complex.I := by
  have ha : appParamA lam ≠ 0 := (appParamA_pos (by linarith : 1 < lam)).ne'
  have hab : appParamA lam ^ 2 + appParamB lam ^ 2 = 1 := appParamA_sq_add_appParamB_sq hlam
  have hne : ∀ k : Fin 4, appContactPoint lam (k - 1) + appContactPoint lam k ≠ 0 :=
    appContactPoint_add_prev_ne_zero hlam
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [appBicentricCorner, div_eq_iff (hne 0), show (0 : Fin 4) - 1 = 3 by rfl]
    apply Complex.ext
    · simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, mul_im, add_zero,
        ofReal_div, ofReal_add, ofReal_one, sub_re, neg_re, div_ofReal_re, add_re, one_re,
        ofReal_re, I_re, neg_mul, sub_im, neg_im, div_ofReal_im, add_im, one_im, ofReal_im,
        zero_div, neg_zero, I_im, zero_sub, one_mul, neg_add_rev, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
    · simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero,
        ofReal_div, ofReal_add, ofReal_one, sub_re, neg_re, div_ofReal_re, add_re, one_re,
        ofReal_re, I_re, add_im, neg_mul, sub_im, neg_im, div_ofReal_im, one_im, ofReal_im,
        zero_div, neg_zero, I_im, zero_sub, one_mul, neg_add_rev, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
  · rw [appBicentricCorner, div_eq_iff (hne 1), show (1 : Fin 4) - 1 = 0 by rfl]
    apply Complex.ext
    · simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, mul_im, add_zero,
        ofReal_div, ofReal_sub, ofReal_one, add_re, neg_re, div_ofReal_re, sub_re, one_re,
        ofReal_re, I_re, neg_mul, add_im, neg_im, div_ofReal_im, sub_im, one_im, ofReal_im,
        sub_self, zero_div, neg_zero, I_im, zero_add, one_mul, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
    · simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero,
        ofReal_div, ofReal_sub, ofReal_one, add_re, neg_re, div_ofReal_re, sub_re, one_re,
        ofReal_re, I_re, add_im, neg_mul, neg_im, div_ofReal_im, sub_im, one_im, ofReal_im,
        sub_self, zero_div, neg_zero, I_im, zero_add, one_mul, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
  · rw [appBicentricCorner, div_eq_iff (hne 2), show (2 : Fin 4) - 1 = 1 by rfl]
    apply Complex.ext
    · simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, mul_im, add_zero,
        ofReal_div, ofReal_sub, ofReal_one, add_re, div_ofReal_re, sub_re, one_re, ofReal_re,
        I_re, add_im, div_ofReal_im, sub_im, one_im, ofReal_im, sub_self, zero_div, I_im,
        zero_add, one_mul, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
    · simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero,
        ofReal_div, ofReal_sub, ofReal_one, add_re, div_ofReal_re, sub_re, one_re, ofReal_re,
        I_re, add_im, div_ofReal_im, sub_im, one_im, ofReal_im, sub_self, zero_div, I_im,
        zero_add, one_mul, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
  · rw [appBicentricCorner, div_eq_iff (hne 3), show (3 : Fin 4) - 1 = 2 by rfl]
    apply Complex.ext
    · simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, mul_im, add_zero,
        ofReal_div, ofReal_add, ofReal_one, sub_re, div_ofReal_re, add_re, one_re, ofReal_re,
        I_re, neg_re, sub_im, div_ofReal_im, add_im, one_im, ofReal_im, zero_div, I_im,
        neg_im, zero_sub, neg_mul, one_mul, neg_add_rev, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]
    · simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero,
        ofReal_div, ofReal_add, ofReal_one, sub_re, div_ofReal_re, add_re, one_re, ofReal_re,
        I_re, neg_re, add_im, sub_im, div_ofReal_im, one_im, ofReal_im, zero_div, I_im,
        neg_im, zero_sub, neg_mul, one_mul, neg_add_rev, appContactPoint]
      rw [← sub_eq_zero]; field_simp [ha]; linarith [hab]

/-- The corners of `appBicentricCorner lam` (`λ ≥ 2`) all lie on the circle centered at
`-i * (b / a^2)` of radius `√(λ * (λ - 1))`. -/
theorem appBicentricCorner_cospherical {lam : ℝ} (hlam : 2 ≤ lam) :
    let O : ℂ := -((appParamB lam / appParamA lam ^ 2 : ℝ) : ℂ) * Complex.I
    let R : ℝ := Real.sqrt (lam * (lam - 1))
    0 < R ∧ ∀ k : Fin 4, dist (appBicentricCorner lam k) O = R := by
  intro O R
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hR_sq : R ^ 2 = lam * (lam - 1) := Real.sq_sqrt (by nlinarith)
  set a := appParamA lam; set b := appParamB lam
  have ha : a ≠ 0 := (appParamA_pos (by linarith : 1 < lam)).ne'
  have ha2_eq : 1 / a ^ 2 = lam - 1 := by
    have := one_add_inv_appParamA_sq (by linarith : 1 < lam); linarith
  have hab : a ^ 2 + b ^ 2 = 1 := appParamA_sq_add_appParamB_sq hlam
  have hb_sq : b ^ 2 = 1 - a ^ 2 := by linarith
  obtain ⟨h0, h1, h2, h3⟩ := appBicentricCorner_explicit hlam
  have hcalc : (1 + b) ^ 2 / a ^ 2 + (1 - b / a ^ 2) ^ 2 = (1 + a ^ 2) / a ^ 4 ∧
      (1 - b) ^ 2 / a ^ 2 + (1 + b / a ^ 2) ^ 2 = (1 + a ^ 2) / a ^ 4 := by
    constructor <;> field_simp [ha]
    · rw [show (1 + b) ^ 2 * a ^ 2 + (a ^ 2 - b) ^ 2 =
        (1 + a ^ 2) * a ^ 2 + b ^ 2 * (1 + a ^ 2) by ring, hb_sq]; ring
    · rw [show (1 - b) ^ 2 * a ^ 2 + (a ^ 2 + b) ^ 2 =
        (1 + a ^ 2) * a ^ 2 + b ^ 2 * (1 + a ^ 2) by ring, hb_sq]; ring
  have hlam_eq : (1 + a ^ 2) / a ^ 4 = lam * (lam - 1) := by
    have ha4 : a ^ 2 = (lam - 1)⁻¹ := by
      rw [← one_div, eq_div_iff (show lam - 1 ≠ 0 by linarith)]
      have h2 := congrArg (· * a ^ 2) ha2_eq
      rw [one_div_mul_cancel (pow_ne_zero 2 ha)] at h2
      linarith
    have hlam_ne : lam - 1 ≠ 0 := by linarith
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha4]
    field_simp [hlam_ne]; ring
  refine ⟨hR_pos, fun k ↦ ?_⟩
  rw [Complex.dist_eq]
  apply (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp
  rw [hR_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases k <;> dsimp
  · rw [h0]
    calc (-(((1 + b) / a : ℝ) : ℂ) - Complex.I - O).re *
            (-(((1 + b) / a : ℝ) : ℂ) - Complex.I - O).re +
          (-(((1 + b) / a : ℝ) : ℂ) - Complex.I - O).im *
            (-(((1 + b) / a : ℝ) : ℂ) - Complex.I - O).im
        = (1 + b) ^ 2 / a ^ 2 + (1 - b / a ^ 2) ^ 2 := by
            simp only [O, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one]; ring
      _ = (1 + a ^ 2) / a ^ 4 := hcalc.1
      _ = lam * (lam - 1) := hlam_eq
  · rw [h1]
    calc (-(((1 - b) / a : ℝ) : ℂ) + Complex.I - O).re *
            (-(((1 - b) / a : ℝ) : ℂ) + Complex.I - O).re +
          (-(((1 - b) / a : ℝ) : ℂ) + Complex.I - O).im *
            (-(((1 - b) / a : ℝ) : ℂ) + Complex.I - O).im
        = (1 - b) ^ 2 / a ^ 2 + (1 + b / a ^ 2) ^ 2 := by
            simp only [O, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]; ring
      _ = (1 + a ^ 2) / a ^ 4 := hcalc.2
      _ = lam * (lam - 1) := hlam_eq
  · rw [h2]
    calc ((((1 - b) / a : ℝ) : ℂ) + Complex.I - O).re *
            ((((1 - b) / a : ℝ) : ℂ) + Complex.I - O).re +
          ((((1 - b) / a : ℝ) : ℂ) + Complex.I - O).im *
            ((((1 - b) / a : ℝ) : ℂ) + Complex.I - O).im
        = (1 - b) ^ 2 / a ^ 2 + (1 + b / a ^ 2) ^ 2 := by
            simp only [O, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]; ring
      _ = (1 + a ^ 2) / a ^ 4 := hcalc.2
      _ = lam * (lam - 1) := hlam_eq
  · rw [h3]
    calc ((((1 + b) / a : ℝ) : ℂ) - Complex.I - O).re *
            ((((1 + b) / a : ℝ) : ℂ) - Complex.I - O).re +
          ((((1 + b) / a : ℝ) : ℂ) - Complex.I - O).im *
            ((((1 + b) / a : ℝ) : ℂ) - Complex.I - O).im
        = (1 + b) ^ 2 / a ^ 2 + (1 - b / a ^ 2) ^ 2 := by
            simp only [O, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one]; ring
      _ = (1 + a ^ 2) / a ^ 4 := hcalc.1
      _ = lam * (lam - 1) := hlam_eq

/-- Counterclockwise reversal of `appBicentricCorner lam` (`(b_3, b_2, b_1, b_0)`), which is
strictly positively convex and tangential to the unit circle (`c = 0, r = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def appBicentricCCW (lam : ℝ) : Polygon ℂ 4 :=
  ⟨![appBicentricCorner lam 3, appBicentricCorner lam 2,
     appBicentricCorner lam 1, appBicentricCorner lam 0]⟩

theorem appBicentricCCW_isStrictlyPosConvex {lam : ℝ} (hlam : 2 ≤ lam) :
    (appBicentricCCW lam |>.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  set a := appParamA lam; set b := appParamB lam
  have ha : 0 < a := appParamA_pos (by linarith : 1 < lam)
  have hab : a ^ 2 + b ^ 2 = 1 := appParamA_sq_add_appParamB_sq hlam
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hb_lt : b < 1 := by nlinarith [sq_pos_of_pos ha]
  obtain ⟨h0, h1, h2, h3⟩ := appBicentricCorner_explicit hlam
  have hre : ∀ k : Fin 4, (appBicentricCCW lam k).re =
      ![(1 + b) / a, (1 - b) / a, -((1 - b) / a), -((1 + b) / a)] k := fun k ↦ by
    fin_cases k <;> simp [appBicentricCCW, h0, h1, h2, h3] <;> rfl
  have him : ∀ k : Fin 4, (appBicentricCCW lam k).im = ![-1, 1, 1, -1] k := fun k ↦ by
    fin_cases k <;> simp [appBicentricCCW, h0, h1, h2, h3]
  have hx0_pos : 0 < (1 + b) / a := div_pos (by linarith) ha
  have hx1_pos : 0 < (1 - b) / a := div_pos (by linarith) ha
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  refine ⟨by norm_num, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply_re, complexToPlane_apply_im]
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin k with rfl | rfl | rfl | rfl
  · exact absurd rfl hki
  · exact absurd rfl hkr
  · rw [show ((0 : Fin 4) + 1) = 1 by rfl, hre 1, hre 0, hre 2, him 1, him 0, him 2]
    dsimp; linarith
  · rw [show ((0 : Fin 4) + 1) = 1 by rfl, hre 1, hre 0, hre 3, him 1, him 0, him 3]
    dsimp; linarith
  · rw [show ((1 : Fin 4) + 1) = 2 by rfl, hre 2, hre 1, hre 0, him 2, him 1, him 0]
    dsimp; linarith
  · exact absurd rfl hki
  · exact absurd rfl hkr
  · rw [show ((1 : Fin 4) + 1) = 2 by rfl, hre 2, hre 1, hre 3, him 2, him 1, him 3]
    dsimp; linarith
  · rw [show ((2 : Fin 4) + 1) = 3 by rfl, hre 3, hre 2, hre 0, him 3, him 2, him 0]
    dsimp; linarith
  · rw [show ((2 : Fin 4) + 1) = 3 by rfl, hre 3, hre 2, hre 1, him 3, him 2, him 1]
    dsimp; linarith
  · exact absurd rfl hki
  · exact absurd rfl hkr
  · exact absurd rfl hkr
  · rw [show ((3 : Fin 4) + 1) = 0 by rfl, hre 0, hre 3, hre 1, him 0, him 3, him 1]
    dsimp; linarith
  · rw [show ((3 : Fin 4) + 1) = 0 by rfl, hre 0, hre 3, hre 2, him 0, him 3, him 2]
    dsimp; linarith
  · exact absurd rfl hki

theorem appBicentricCCW_isTangential {lam : ℝ} (hlam : 2 ≤ lam) :
    IsTangential (appBicentricCCW lam) 0 1 := by
  set a := appParamA lam; set b := appParamB lam
  have ha : 0 < a := appParamA_pos (by linarith : 1 < lam)
  have hab : a ^ 2 + b ^ 2 = 1 := appParamA_sq_add_appParamB_sq hlam
  have ha' : appParamA lam ≠ 0 := ha.ne'
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hb_lt : b < 1 := by nlinarith [sq_pos_of_pos ha]
  obtain ⟨h0, h1, h2, h3⟩ := appBicentricCorner_explicit hlam
  have he_val : ∀ k : Fin 4, edgeVec (appBicentricCCW lam) k =
      ![((-2 * b / a : ℝ) : ℂ) + (2 : ℂ) * Complex.I,
        ((-2 * (1 - b) / a : ℝ) : ℂ),
        ((-2 * b / a : ℝ) : ℂ) - (2 : ℂ) * Complex.I,
        ((2 * (1 + b) / a : ℝ) : ℂ)] k := fun k ↦ by
    fin_cases k <;> dsimp <;>
    · simp only [edgeVec_def, appBicentricCCW, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      rw [h0, h1, h2, h3]
      apply Complex.ext <;> simp <;> ring
  have hn_val : ∀ k : Fin 4, ‖edgeVec (appBicentricCCW lam) k‖ =
      ![2 / a, 2 * (1 - b) / a, 2 / a, 2 * (1 + b) / a] k := fun k ↦ by
    rw [he_val]
    fin_cases k <;> dsimp
    · rw [Complex.norm_def, Complex.normSq_apply]
      have hre2 : (((-2 * b / a : ℝ) : ℂ) + (2 : ℂ) * Complex.I).re = -2 * b / a := by simp
      have him2 : (((-2 * b / a : ℝ) : ℂ) + (2 : ℂ) * Complex.I).im = 2 := by simp
      have hsq : (-2 * b / a) * (-2 * b / a) + 2 * 2 = (2 / a) ^ 2 := by
        rw [← sub_eq_zero]; field_simp [ha.ne']; ring_nf; linarith [hab]
      rw [hre2, him2, hsq, Real.sqrt_sq (by positivity)]
    · rw [Complex.norm_real, Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)) ha.le)]
      ring
    · rw [Complex.norm_def, Complex.normSq_apply]
      have hre2 : (((-2 * b / a : ℝ) : ℂ) - (2 : ℂ) * Complex.I).re = -2 * b / a := by simp
      have him2 : (((-2 * b / a : ℝ) : ℂ) - (2 : ℂ) * Complex.I).im = -2 := by simp
      have hsq : (-2 * b / a) * (-2 * b / a) + (-2) * (-2) = (2 / a) ^ 2 := by
        rw [← sub_eq_zero]; field_simp [ha.ne']; ring_nf; linarith [hab]
      rw [hre2, him2, hsq, Real.sqrt_sq (by positivity)]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have he_ne : ∀ k : Fin 4, edgeVec (appBicentricCCW lam) k ≠ 0 := fun k hk ↦ by
    have hn := hn_val k; rw [hk, norm_zero] at hn
    fin_cases k <;> dsimp at hn
    · linarith [show 0 < 2 / a by positivity]
    · linarith [show 0 < 2 * (1 - b) / a by exact div_pos (by linarith) ha]
    · linarith [show 0 < 2 / a by positivity]
    · linarith [show 0 < 2 * (1 + b) / a by positivity]
  have hdir : ∀ k : Fin 4, unitEdgeDir (appBicentricCCW lam) k =
      ![((-b : ℝ) : ℂ) + (a : ℂ) * Complex.I, -1,
        ((-b : ℝ) : ℂ) - (a : ℂ) * Complex.I, 1] k := fun k ↦ by
    rw [unitEdgeDir_def, hn_val k, he_val k]
    fin_cases k <;> dsimp
    · rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, Complex.ofReal_im, mul_one]
        field_simp [ha.ne']; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add, mul_one,
          Complex.ofReal_re, add_zero]
        field_simp [ha.ne']
    · rw [div_eq_iff (Complex.ofReal_ne_zero.mpr
          (div_pos (mul_pos zero_lt_two (by linarith)) ha).ne')]
      have h1_eq : (((-2 * (1 - b) / a : ℝ) : ℂ)) =
          (-1 : ℂ) * ((2 * (1 - b) / a : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1_eq]
    · rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, Complex.ofReal_im, mul_one]
        ring
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add, mul_one,
          Complex.ofReal_re, zero_sub]
        field_simp [ha.ne']; ring
    · rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
      apply Complex.ext
      · simp only [Complex.ofReal_re, one_mul]
      · simp only [Complex.ofReal_im, one_mul]
  refine ⟨by norm_num, he_ne, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
  · rw [hdir]
    fin_cases k <;> dsimp <;>
    · simp only [appBicentricCCW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, sub_zero]
      try rw [h3]
      try rw [h2]
      try rw [h1]
      try rw [h0]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, mul_zero, sub_zero, zero_add, mul_one]
      rw [← sub_eq_zero]; field_simp [ha']; ring

/-- The incenter `0` minimizes `optEnergy (appBicentricCCW lam) · f` over `kernel` for every
boundary data `f : Fin 4 → ℝ` (`λ ≥ 2`). -/
theorem appBicentricCCW_min_at_zero {lam : ℝ} (hlam : 2 ≤ lam) (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy (appBicentricCCW lam) z f) (kernel (appBicentricCCW lam)) 0 :=
  (appBicentricCCW_isTangential hlam).optEnergy_min_of_isStrictlyPosConvex
    (appBicentricCCW_isStrictlyPosConvex hlam) f

/-- The cross ratio of `appBicentricCorner lam` (`λ ≥ 2`) equals `λ`. -/
theorem paperCrossRatio_appBicentricCorner {lam : ℝ} (hlam : 2 ≤ lam) :
    paperCrossRatio (appBicentricCorner lam 0 : OnePoint ℂ) (appBicentricCorner lam 1)
      (appBicentricCorner lam 2) (appBicentricCorner lam 3) = ((lam : ℂ) : OnePoint ℂ) := by
  set a := appParamA lam; set b := appParamB lam
  have ha_pos : 0 < a := appParamA_pos (by linarith : 1 < lam)
  have ha : a ≠ 0 := ha_pos.ne'
  have hlam_eq : 1 + 1 / a ^ 2 = lam := one_add_inv_appParamA_sq (by linarith : 1 < lam)
  have hab : a ^ 2 + b ^ 2 = 1 := appParamA_sq_add_appParamB_sq hlam
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hB_lt : b < 1 := by nlinarith [sq_pos_of_pos ha_pos]
  have hp1 : 0 < (1 - b) / a := div_pos (by linarith) ha_pos
  have hp2 : 0 < (1 + b) / a := div_pos (by linarith) ha_pos
  obtain ⟨h0, h1, h2, h3⟩ := appBicentricCorner_explicit hlam
  have h01 : appBicentricCorner lam 0 ≠ appBicentricCorner lam 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [h0, h1] at this; simp at this; norm_num at this
  have h12 : appBicentricCorner lam 1 ≠ appBicentricCorner lam 2 := fun h ↦ by
    have := congrArg Complex.re h; rw [h1, h2] at this; simp at this; linarith
  have h03 : appBicentricCorner lam 0 ≠ appBicentricCorner lam 3 := fun h ↦ by
    have := congrArg Complex.re h; rw [h0, h3] at this; simp at this; linarith
  have h13 : appBicentricCorner lam 1 ≠ appBicentricCorner lam 3 := fun h ↦ by
    have := congrArg Complex.im h; rw [h1, h3] at this; simp at this; norm_num at this
  rw [paperCrossRatio_def, OnePoint.crossRatio_coe h03 h01 h13.symm h12.symm]
  congr 1
  have hden : (appBicentricCorner lam 2 - appBicentricCorner lam 1) *
      (appBicentricCorner lam 3 - appBicentricCorner lam 0) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h03.symm)
  rw [div_eq_iff hden, h0, h1, h2, h3]
  have hlam' : lam * a ^ 2 = a ^ 2 + 1 := by
    rw [← hlam_eq, ← sub_eq_zero]; field_simp [ha]; ring
  dsimp [a, b] at ha hab hlam'
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sub_zero, zero_add]
    rw [← sub_eq_zero]; field_simp [ha]; linear_combination 4 * lam * hab - 4 * hlam'
  · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sub_zero, zero_add]
    rw [← sub_eq_zero]; field_simp [ha]; ring

/-- Möbius transport theorem: any four distinct points `Q 0, Q 1, Q 2, Q 3 : ℂ` whose
`paperCrossRatio` equals a real number `λ > 1` are mapped by a unique `g : PSL(2, ℂ)` onto
the bicentric isosceles trapezoid `appBicentricCorner (normalizeLambda λ)` (cyclically shifted
by `1` when `λ < 2`). -/
theorem exists_psl_map_to_appBicentricCorner {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {lam : ℝ} (hlam : 1 < lam)
    (hcr : paperCrossRatio (Q 0 : OnePoint ℂ) (Q 1) (Q 2) (Q 3) = ((lam : ℂ) : OnePoint ℂ)) :
    (2 ≤ lam → ∃! g : PSL(2, ℂ),
      ∀ k : Fin 4, g • (Q k : OnePoint ℂ) = (appBicentricCorner lam k : OnePoint ℂ)) ∧
    (lam < 2 → ∃! g : PSL(2, ℂ),
      ∀ k : Fin 4, g • (Q (k + 1) : OnePoint ℂ) =
        (appBicentricCorner (normalizeLambda lam) k : OnePoint ℂ)) := by
  have hB_inj : ∀ μ : ℝ, 2 ≤ μ → Function.Injective (appBicentricCorner μ) := fun μ hμ ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := appBicentricCorner_explicit hμ
    have ha : 0 < appParamA μ := appParamA_pos (by linarith)
    have hb_nn : 0 ≤ appParamB μ := Real.sqrt_nonneg _
    have hb_lt : appParamB μ < 1 := by
      have := appParamA_sq_add_appParamB_sq hμ; nlinarith [sq_pos_of_pos ha]
    have hp1 : 0 < (1 + appParamB μ) / appParamA μ := div_pos (by linarith) ha
    have hp2 : 0 < (1 - appParamB μ) / appParamA μ := div_pos (by linarith) ha
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hij <;> try rfl
    all_goals
      (have him := congrArg Complex.im hij
       have hre := congrArg Complex.re hij
       simp only [h0, h1, h2, h3, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
         Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.I_re, Complex.I_im, sub_zero, zero_sub, add_zero, zero_add] at him hre
       linarith)
  have hmap : ∀ (P : Fin 4 → ℂ) (μ : ℝ), Function.Injective P → 2 ≤ μ →
      paperCrossRatio (P 0 : OnePoint ℂ) (P 1) (P 2) (P 3) = ((μ : ℂ) : OnePoint ℂ) →
      ∃! g : PSL(2, ℂ), ∀ k : Fin 4,
        g • (P k : OnePoint ℂ) = (appBicentricCorner μ k : OnePoint ℂ) := by
    intro P μ hP hμ hcrP
    let x : Fin 4 ↪ OnePoint ℂ := ⟨![(P 0 : OnePoint ℂ), P 3, P 1, P 2], fun i j h ↦ by
      have hp : ∀ a b : Fin 4, (P a : OnePoint ℂ) = P b → a = b :=
        fun a b hab ↦ hP (OnePoint.coe_injective hab)
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at h <;>
        first | rfl | exact absurd (hp _ _ h) (by decide)⟩
    let y : Fin 4 ↪ OnePoint ℂ :=
      ⟨![(appBicentricCorner μ 0 : OnePoint ℂ), appBicentricCorner μ 3,
         appBicentricCorner μ 1, appBicentricCorner μ 2], fun i j h ↦ by
      have hp : ∀ a b : Fin 4,
          (appBicentricCorner μ a : OnePoint ℂ) = appBicentricCorner μ b → a = b :=
        fun a b hab ↦ hB_inj μ hμ (OnePoint.coe_injective hab)
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at h <;>
        first | rfl | exact absurd (hp _ _ h) (by decide)⟩
    have hcr_xy : OnePoint.crossRatio (x 0) (x 1) (x 2) (x 3) =
        OnePoint.crossRatio (y 0) (y 1) (y 2) (y 3) := by
      change paperCrossRatio (P 0 : OnePoint ℂ) (P 1) (P 2) (P 3) =
        paperCrossRatio (appBicentricCorner μ 0 : OnePoint ℂ) (appBicentricCorner μ 1)
          (appBicentricCorner μ 2) (appBicentricCorner μ 3)
      rw [hcrP, paperCrossRatio_appBicentricCorner hμ]
    obtain ⟨g, hg⟩ := (OnePoint.crossRatio_eq_crossRatio_iff_psl x y).mp hcr_xy
    have hgx : ∀ k : Fin 4, g • (P k : OnePoint ℂ) = (appBicentricCorner μ k : OnePoint ℂ) := by
      intro k
      fin_cases k
      · exact congrFun (congrArg DFunLike.coe hg) 0
      · exact congrFun (congrArg DFunLike.coe hg) 2
      · exact congrFun (congrArg DFunLike.coe hg) 3
      · exact congrFun (congrArg DFunLike.coe hg) 1
    refine ⟨g, hgx, fun g' hg' ↦ ?_⟩
    obtain ⟨_, _, huniq⟩ := OnePoint.existsUnique_psl_smul_eq_of_injective
      (b := fun i : Fin 3 ↦ (P i.castSucc : OnePoint ℂ))
      (p := fun i : Fin 3 ↦ (appBicentricCorner μ i.castSucc : OnePoint ℂ))
      (fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (hP (OnePoint.coe_injective h)); simpa using this))
      (fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (hB_inj μ hμ (OnePoint.coe_injective h)); simpa using this))
    exact (huniq g' (funext fun i : Fin 3 ↦ hg' i.castSucc)).trans
      (huniq g (funext fun i : Fin 3 ↦ hgx i.castSucc)).symm
  constructor
  · intro h2; exact hmap Q lam hQ h2 hcr
  · intro hlt
    have hnorm : normalizeLambda lam = lam / (lam - 1) := by simp [normalizeLambda, hlt]
    have hlam_c0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hlam_c1 : (lam : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hshift : paperCrossRatio (Q 1 : OnePoint ℂ) (Q 2) (Q 3) (Q 0) =
        ((normalizeLambda lam : ℂ) : OnePoint ℂ) := by
      rw [paperCrossRatio_def] at hcr ⊢
      have h1 := OnePoint.crossRatio_swap_first_third hcr hlam_c0
      have h2 := OnePoint.crossRatio_swap_second_fourth h1 (inv_ne_zero hlam_c0)
      rw [inv_inv] at h2
      have h3 := OnePoint.crossRatio_swap_second_third h2 hlam_c1
      rw [h3, hnorm]
      congr 1; push_cast; rfl
    exact hmap (fun k ↦ Q (k + 1)) (normalizeLambda lam) (fun i j h ↦ by
      have := hQ h; exact add_right_cancel this) (normalizeLambda_ge_two hlam) hshift

/-- Every strictly positively convex cyclic quadrilateral `Q` inscribed in a circle of positive
radius `R > 0` centered at `O` has a real cross ratio `λ > 1`. -/
theorem exists_crossRatio_gt_one_of_cyclic {Q : Polygon ℂ 4} {O : ℂ} {R : ℝ} (hR : 0 < R)
    (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ lam : ℝ, 1 < lam ∧
      paperCrossRatio (Q 0 : OnePoint ℂ) (Q 1) (Q 2) (Q 3) = ((lam : ℂ) : OnePoint ℂ) := by
  have hQ : Function.Injective Q := fun i j hij ↦
    hConv.injective (by simp only [Polygon.map_apply, hij])
  have h03 : Q 0 ≠ Q 3 := hQ.ne (by decide)
  have h01 : Q 0 ≠ Q 1 := hQ.ne (by decide)
  have h31 : Q 3 ≠ Q 1 := hQ.ne (by decide)
  have h21 : Q 2 ≠ Q 1 := hQ.ne (by decide)
  have h23 : Q 2 ≠ Q 3 := hQ.ne (by decide)
  set cr : ℂ := (Q 0 - Q 2) * (Q 1 - Q 3) / ((Q 1 - Q 2) * (Q 0 - Q 3))
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let u : Fin 4 → ℂ := fun k ↦ (Q k - O) / (R : ℂ)
  have hu_norm : ∀ k : Fin 4, star (u k) * u k = 1 := fun k ↦ by
    have hd : ‖Q k - O‖ = R := by rw [← Complex.dist_eq, hcyc k]
    have h1 : ‖u k‖ = 1 := by
      simp only [u, norm_div, hd, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    rw [Complex.star_def, Complex.conj_mul', h1]
    norm_num
  have hu_ne : ∀ k : Fin 4, u k ≠ 0 := fun k hk ↦ by
    have := hu_norm k; rw [hk, mul_zero] at this; exact zero_ne_one this
  have hQ_sub : ∀ i j : Fin 4, Q i - Q j = (R : ℂ) * (u i - u j) := fun i j ↦ by
    dsimp [u]; field_simp [hRc]; ring
  have hu_ne_sub : ∀ i j : Fin 4, i ≠ j → u i - u j ≠ 0 := fun i j hij h0 ↦ by
    apply hQ.ne hij
    have := hQ_sub i j; rw [h0, mul_zero] at this; exact sub_eq_zero.mp this
  have hcr_u : cr = (u 0 - u 2) * (u 1 - u 3) / ((u 1 - u 2) * (u 0 - u 3)) := by
    dsimp [cr]
    rw [hQ_sub 0 2, hQ_sub 1 3, hQ_sub 1 2, hQ_sub 0 3]
    field_simp [hRc, hu_ne_sub 1 2 (by decide), hu_ne_sub 0 3 (by decide)]
  have hstar_sub : ∀ i j : Fin 4, star (u i - u j) = -(u i - u j) / (u i * u j) := fun i j ↦ by
    have hi := hu_norm i; have hj := hu_norm j
    rw [star_sub, eq_div_iff (mul_ne_zero (hu_ne i) (hu_ne j))]
    linear_combination (u j) * hi - (u i) * hj
  have hstar_cr : star cr = cr := by
    rw [hcr_u, star_div₀, star_mul, star_mul, hstar_sub 0 2, hstar_sub 1 3,
      hstar_sub 1 2, hstar_sub 0 3]
    field_simp [hu_ne 0, hu_ne 1, hu_ne 2, hu_ne 3, hu_ne_sub 1 2 (by decide),
      hu_ne_sub 0 3 (by decide)]
  have hcr_im : cr.im = 0 := by
    have him := congrArg Complex.im hstar_cr
    rw [Complex.star_def, Complex.conj_im] at him; linarith
  set w₁ : ℂ := (Q 1 - Q 0) / (Q 2 - Q 1)
  set w₂ : ℂ := (Q 3 - Q 2) / (Q 0 - Q 3)
  have hcr_sub : cr - 1 = -(w₁ * w₂) := by
    dsimp [cr, w₁, w₂]
    field_simp [sub_ne_zero.mpr h21, sub_ne_zero.mpr h21.symm, sub_ne_zero.mpr h03]
    ring
  have hw_im_prod : (w₁ * w₂).im = 0 := by
    have := congrArg Complex.im hcr_sub
    rw [Complex.sub_im, hcr_im, Complex.one_im, sub_zero, Complex.neg_im] at this
    linarith
  have hw1_im_neg : w₁.im < 0 := by
    have hc := hConv.2 0 2 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
      Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply] at hc
    simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply_re,
      complexToPlane_apply_im, show (0 : Fin 4) + 1 = 1 by rfl] at hc
    dsimp [w₁]
    rw [Complex.div_im]
    have hns : 0 < Complex.normSq (Q 2 - Q 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h21)
    have hnum : (Q 1 - Q 0).im * (Q 2 - Q 1).re / Complex.normSq (Q 2 - Q 1) -
        (Q 1 - Q 0).re * (Q 2 - Q 1).im / Complex.normSq (Q 2 - Q 1) =
        -((Q 1 - Q 0).re * (Q 2 - Q 0).im - (Q 1 - Q 0).im * (Q 2 - Q 0).re) /
          Complex.normSq (Q 2 - Q 1) := by
      rw [← sub_div]; congr 1
      simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by simp only [Complex.sub_re, Complex.sub_im]; linarith) hns
  have hw2_im_neg : w₂.im < 0 := by
    have hc := hConv.2 2 0 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
      Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply] at hc
    simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply_re,
      complexToPlane_apply_im, show (2 : Fin 4) + 1 = 3 by rfl] at hc
    dsimp [w₂]
    rw [Complex.div_im]
    have hns : 0 < Complex.normSq (Q 0 - Q 3) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h03)
    have hnum : (Q 3 - Q 2).im * (Q 0 - Q 3).re / Complex.normSq (Q 0 - Q 3) -
        (Q 3 - Q 2).re * (Q 0 - Q 3).im / Complex.normSq (Q 0 - Q 3) =
        -((Q 3 - Q 2).re * (Q 0 - Q 2).im - (Q 3 - Q 2).im * (Q 0 - Q 2).re) /
          Complex.normSq (Q 0 - Q 3) := by
      rw [← sub_div]; congr 1
      simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by simp only [Complex.sub_re, Complex.sub_im]; linarith) hns
  have hgt : 1 < cr.re := by
    have hre_sub : cr.re - 1 = -(w₁.re * w₂.re - w₁.im * w₂.im) := by
      have := congrArg Complex.re hcr_sub
      simpa only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.mul_re] using this
    have him_rel : w₁.re * w₂.im + w₁.im * w₂.re = 0 := by
      simpa only [Complex.mul_im] using hw_im_prod
    have hprod_neg : w₁.im * (cr.re - 1) < 0 := by
      have hid : w₁.im * (cr.re - 1) = w₂.im * (w₁.re ^ 2 + w₁.im ^ 2) := by
        linear_combination w₁.im * hre_sub - w₁.re * him_rel
      rw [hid]
      exact mul_neg_of_neg_of_pos hw2_im_neg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hw1_im_neg.ne))
    nlinarith
  refine ⟨cr.re, hgt, ?_⟩
  rw [paperCrossRatio_coe h03 h01 h31 h21]
  congr 1
  exact Complex.ext rfl hcr_im

/-- Direct cyclic-to-bicentric Möbius transport: every strictly positively convex cyclic
quadrilateral `Q` inscribed in a circle of positive radius `R > 0` admits a real cross ratio
`λ > 1` and a unique `g : PSL(2, ℂ)` mapping `Q` (or its cyclic shift by `1` when `λ < 2`) onto
the bicentric isosceles trapezoid `appBicentricCorner (normalizeLambda λ)`. -/
theorem exists_psl_map_to_appBicentricCorner_of_cyclic {Q : Polygon ℂ 4} {O : ℂ} {R : ℝ}
    (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ lam : ℝ, 1 < lam ∧
      paperCrossRatio (Q 0 : OnePoint ℂ) (Q 1) (Q 2) (Q 3) = ((lam : ℂ) : OnePoint ℂ) ∧
      ((2 ≤ lam → ∃! g : PSL(2, ℂ),
        ∀ k : Fin 4, g • (Q k : OnePoint ℂ) = (appBicentricCorner lam k : OnePoint ℂ)) ∧
       (lam < 2 → ∃! g : PSL(2, ℂ),
        ∀ k : Fin 4, g • (Q (k + 1) : OnePoint ℂ) =
          (appBicentricCorner (normalizeLambda lam) k : OnePoint ℂ))) := by
  obtain ⟨lam, hlam, hcr⟩ := exists_crossRatio_gt_one_of_cyclic hR hcyc hConv
  have hQ : Function.Injective Q := fun i j hij ↦
    hConv.injective (by simp only [Polygon.map_apply, hij])
  exact ⟨lam, hlam, hcr, exists_psl_map_to_appBicentricCorner hQ hlam hcr⟩

end Papers.arxiv_2609_00917
