module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander G. Huisman, "The moment of inertia
   tensor of an oloid", arXiv:2603.15145, https://arxiv.org/abs/2603.15145. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_15145.SolidParametrization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Jacobian Determinant and Fubini Reduction of the Unit Oloid Integrals

This module differentiates the 3D solid parametrization `oloidSolidVec` on `oloidSolidOpenBox`,
computes its positive Jacobian determinant, applies `integral_image_eq_integral_abs_det_fderiv_smul`
and Fubini's theorem to reduce any continuous 3D integral over `unitOloid` to a 3-fold iterated
interval integral, and evaluates the inner $s$- and $m$-integrals for `unitOloidVolume`,
`unitOloidInertia 0 0`, and `unitOloidInertia 1 1` to obtain the exact 1D $t$-integrals evaluated
in `EllipticIntegrals.lean`.

## Main declarations

* `Papers.arxiv_2603_15145.oloidSolidFDeriv`, `Papers.arxiv_2603_15145.oloidSolidJac`:
  explicit Fréchet derivative and Jacobian determinant weight of the 3D solid parametrization.
* `Papers.arxiv_2603_15145.hasFDerivAt_oloidSolidVec`,
  `Papers.arxiv_2603_15145.det_oloidSolidFDeriv`: differentiability and determinant formula
  $z_0(m, t) \frac{(2 - 3m)\cos t + 1}{\cos t + 1}$ on `oloidSolidOpenBox`.
* `Papers.arxiv_2603_15145.setIntegral_unitOloid_eq_iterated`: general change-of-variables and
  Fubini reduction of $\iiint_{\mathrm{unitOloid}} \varphi$ to an iterated interval integral over
  $t \in [-2\pi/3, 2\pi/3]$, $m \in [0, 1]$, and $s \in [-1, 1]$.
* `Papers.arxiv_2603_15145.unitOloidVolume_eq_t_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_t_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_t_integral`: exact 1D $t$-integral
  representations for $V$, $I_{xx}$, and $I_{yy}$.

## Source correspondence

* `paper.tex`:
  - Section 1 (lines 49--52, 76--80, 118--129): reduction of $V$, $I_{xx}$, and $I_{yy}$ from 3D
    solid integrals over `unitOloid` to 1D trigonometric integrals over $[-2\pi/3, 2\pi/3]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open MeasureTheory Set
open scoped Matrix

/-! ### Trigonometric bounds and Jacobian matrix -/

private lemma cos_two_pi_div_three_red : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma neg_half_le_cos_red {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 := by
  refine ⟨?_, Real.cos_le_one t⟩
  have habs : |t| ≤ 2 * Real.pi / 3 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hle : Real.cos (2 * Real.pi / 3) ≤ Real.cos |t| := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ habs
    · exact ⟨abs_nonneg t, le_trans habs (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_abs, cos_two_pi_div_three_red] at hle
  exact hle

private lemma neg_half_lt_cos_red {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 < Real.cos t ∧ Real.cos t ≤ 1 := by
  refine ⟨?_, Real.cos_le_one t⟩
  have habs : |t| < 2 * Real.pi / 3 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hlt : Real.cos (2 * Real.pi / 3) < Real.cos |t| := by
    refine Real.strictAntiOn_cos ?_ ?_ habs
    · exact ⟨abs_nonneg t, le_trans habs.le (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_abs, cos_two_pi_div_three_red] at hlt
  exact hlt

private lemma cos_add_one_pos_red {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos t + 1 := by
  linarith [(neg_half_le_cos_red ht).1]

private lemma two_cos_add_one_nonneg_red {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 ≤ 2 * Real.cos t + 1 := by
  linarith [(neg_half_le_cos_red ht).1]

private lemma two_cos_add_one_pos_red {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < 2 * Real.cos t + 1 := by
  linarith [(neg_half_lt_cos_red ht).1]

/-- Scalar Jacobian matrix entries of `oloidSolidVec` at `(s, m, t)`. -/
private noncomputable def oloidSolidMatrix (s m t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => Real.cos t + 1 / (Real.cos t + 1)
    | 0, 2 => m * Real.sin t / (Real.cos t + 1) ^ 2 + (1 - m) * Real.sin t
    | 1, 0 => 0
    | 1, 1 => -Real.sin t
    | 1, 2 => (1 - m) * Real.cos t
    | 2, 0 => oloidZRadius m t
    | 2, 1 => s * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)
    | 2, 2 => s * m * Real.sin t * Real.cos t /
        ((Real.cos t + 1) ^ 2 * Real.sqrt (2 * Real.cos t + 1))

private lemma oloidSolidMatrix_00 (s m t : ℝ) : oloidSolidMatrix s m t 0 0 = 0 := rfl
private lemma oloidSolidMatrix_01 (s m t : ℝ) :
    oloidSolidMatrix s m t 0 1 = Real.cos t + 1 / (Real.cos t + 1) := rfl
private lemma oloidSolidMatrix_02 (s m t : ℝ) :
    oloidSolidMatrix s m t 0 2 = m * Real.sin t / (Real.cos t + 1) ^ 2 + (1 - m) * Real.sin t :=
  rfl
private lemma oloidSolidMatrix_10 (s m t : ℝ) : oloidSolidMatrix s m t 1 0 = 0 := rfl
private lemma oloidSolidMatrix_11 (s m t : ℝ) : oloidSolidMatrix s m t 1 1 = -Real.sin t := rfl
private lemma oloidSolidMatrix_12 (s m t : ℝ) :
    oloidSolidMatrix s m t 1 2 = (1 - m) * Real.cos t := rfl
private lemma oloidSolidMatrix_20 (s m t : ℝ) :
    oloidSolidMatrix s m t 2 0 = oloidZRadius m t := rfl
private lemma oloidSolidMatrix_21 (s m t : ℝ) :
    oloidSolidMatrix s m t 2 1 = s * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) := rfl
private lemma oloidSolidMatrix_22 (s m t : ℝ) :
    oloidSolidMatrix s m t 2 2 =
      s * m * Real.sin t * Real.cos t /
        ((Real.cos t + 1) ^ 2 * Real.sqrt (2 * Real.cos t + 1)) := rfl

/-- Fréchet derivative of `oloidSolidVec` at parameters `(s, m, t)`. -/
noncomputable def oloidSolidFDeriv (s m t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  e.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (Matrix.toLin' (oloidSolidMatrix s m t))).comp
      e.toContinuousLinearMap)

/-- Simplified 3D Jacobian determinant weight
$J(m, t) = \frac{m \sqrt{2\cos t + 1}((2 - 3m)\cos t + 1)}{(\cos t + 1)^2}$. -/
noncomputable def oloidSolidJac (m t : ℝ) : ℝ :=
  m * Real.sqrt (2 * Real.cos t + 1) * ((2 - 3 * m) * Real.cos t + 1) / (Real.cos t + 1) ^ 2

theorem oloidSolidJac_def (m t : ℝ) :
    oloidSolidJac m t =
      m * Real.sqrt (2 * Real.cos t + 1) * ((2 - 3 * m) * Real.cos t + 1) /
        (Real.cos t + 1) ^ 2 := by
  unfold oloidSolidJac; rfl

private lemma oloidSolidFDeriv_apply_coord (s m t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    oloidSolidFDeriv s m t v i =
      ∑ j : Fin 3, oloidSolidMatrix s m t i j * v j := by
  simp only [oloidSolidFDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  rfl

theorem hasFDerivAt_oloidSolidVec {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ oloidSolidOpenBox) :
    HasFDerivAt oloidSolidVec (oloidSolidFDeriv (u 0) (u 1) (u 2)) u := by
  rw [mem_oloidSolidOpenBox_iff] at hu
  have hc1 : Real.cos (u 2) + 1 ≠ 0 :=
    (cos_add_one_pos_red (Set.Ioo_subset_Icc_self hu.2.2)).ne'
  have h2c : 2 * Real.cos (u 2) + 1 ≠ 0 := (two_cos_add_one_pos_red hu.2.2).ne'
  have hsq : Real.sqrt (2 * Real.cos (u 2) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_red hu.2.2)
  have hrt : Real.sqrt (2 * Real.cos (u 2) + 1) ^ 2 = 2 * Real.cos (u 2) + 1 :=
    Real.sq_sqrt (two_cos_add_one_pos_red hu.2.2).le
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp_apply : ∀ (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.proj k v = v k :=
    fun _ _ ↦ rfl
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) proj0 u := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) proj1 u := proj1.hasFDerivAt
  have hp2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) proj2 u := proj2.hasFDerivAt
  have hcos2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (v 2))
      ((-Real.sin (u 2)) • proj2) u := by
    change HasFDerivAt (Real.cos ∘ fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) _ u
    exact HasDerivAt.comp_hasFDerivAt u (Real.hasDerivAt_cos (u 2)) hp2
  have hsin2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (v 2))
      ((Real.cos (u 2)) • proj2) u := by
    change HasFDerivAt (Real.sin ∘ fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) _ u
    exact HasDerivAt.comp_hasFDerivAt u (Real.hasDerivAt_sin (u 2)) hp2
  have hc1_fd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (v 2) + 1)
      ((-Real.sin (u 2)) • proj2) u :=
    hcos2.add_const 1
  have hinv_fd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (Real.cos (v 2) + 1)⁻¹)
      (-((Real.cos (u 2) + 1) ^ 2)⁻¹ • ((-Real.sin (u 2)) • proj2)) u :=
    HasDerivAt.comp_hasFDerivAt u (hasDerivAt_inv hc1) hc1_fd
  have hsqrt_fd :
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (2 * Real.cos (v 2) + 1))
        ((1 / (2 * Real.sqrt (2 * Real.cos (u 2) + 1))) •
          ((2 : ℝ) • ((-Real.sin (u 2)) • proj2))) u :=
    ((hcos2.const_mul 2).add_const 1).sqrt h2c
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (oloidSolidMatrix (u 0) (u 1) (u 2) 0 1) • proj1 +
      (oloidSolidMatrix (u 0) (u 1) (u 2) 0 2) • proj2
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (oloidSolidMatrix (u 0) (u 1) (u 2) 1 1) • proj1 +
      (oloidSolidMatrix (u 0) (u 1) (u 2) 1 2) • proj2
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (oloidSolidMatrix (u 0) (u 1) (u 2) 2 0) • proj0 +
      (oloidSolidMatrix (u 0) (u 1) (u 2) 2 1) • proj1 +
      (oloidSolidMatrix (u 0) (u 1) (u 2) 2 2) • proj2
  have hf₀ : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        -1 / 2 + v 1 * (Real.cos (v 2) + 1)⁻¹ + (v 1 - 1) * Real.cos (v 2)) L₀ u := by
    have hA : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 * (Real.cos (v 2) + 1)⁻¹)
        (u 1 • (-((Real.cos (u 2) + 1) ^ 2)⁻¹ • ((-Real.sin (u 2)) • proj2)) +
          (Real.cos (u 2) + 1)⁻¹ • proj1) u :=
      hp1.mul hinv_fd
    have hB : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 1 - 1) * Real.cos (v 2))
        ((u 1 - 1) • ((-Real.sin (u 2)) • proj2) + Real.cos (u 2) • proj1) u :=
      (hp1.sub_const 1).mul hcos2
    refine ((hA.const_add (-1 / 2)).add hB).congr_fderiv ?_
    ext v
    simp only [L₀, oloidSolidMatrix_01, oloidSolidMatrix_02, add_apply, smul_apply, smul_eq_mul,
      hp_apply, proj1, proj2]
    ring
  have hf₁ : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 - v 1) * Real.sin (v 2)) L₁ u := by
    have hA : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 - v 1) (-proj1) u :=
      hp1.const_sub 1
    refine (hA.mul hsin2).congr_fderiv ?_
    ext v
    simp only [L₁, oloidSolidMatrix_11, oloidSolidMatrix_12, add_apply, smul_apply, neg_apply,
      smul_eq_mul, hp_apply, proj1, proj2]
    ring
  have hf₂ : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        v 0 * (v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)) L₂ u := by
    have hnum : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 * Real.sqrt (2 * Real.cos (v 2) + 1))
        (u 1 • ((1 / (2 * Real.sqrt (2 * Real.cos (u 2) + 1))) •
            ((2 : ℝ) • ((-Real.sin (u 2)) • proj2))) +
          Real.sqrt (2 * Real.cos (u 2) + 1) • proj1) u :=
      hp1.mul hsqrt_fd
    have hrad : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 3) ↦
          v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)
        ((u 1 * Real.sqrt (2 * Real.cos (u 2) + 1)) •
            (-((Real.cos (u 2) + 1) ^ 2)⁻¹ • ((-Real.sin (u 2)) • proj2)) +
          (Real.cos (u 2) + 1)⁻¹ •
            (u 1 • ((1 / (2 * Real.sqrt (2 * Real.cos (u 2) + 1))) •
              ((2 : ℝ) • ((-Real.sin (u 2)) • proj2))) +
            Real.sqrt (2 * Real.cos (u 2) + 1) • proj1)) u :=
      hnum.mul hinv_fd
    refine (hp0.mul hrad).congr_fderiv ?_
    ext v
    simp only [L₂, oloidSolidMatrix_20, oloidSolidMatrix_21, oloidSolidMatrix_22,
      oloidZRadius_apply, add_apply, smul_apply, smul_eq_mul, hp_apply, proj0, proj1, proj2]
    field_simp
    simp only [hrt]
    ring
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hvec : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ![-1 / 2 + v 1 * (Real.cos (v 2) + 1)⁻¹ + (v 1 - 1) * Real.cos (v 2),
          (1 - v 1) * Real.sin (v 2),
          v 0 * (v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)])
      (ContinuousLinearMap.pi ![L₀, L₁, L₂]) u := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i <;> dsimp
    · exact hf₀
    · exact hf₁
    · exact hf₂
  have heq : oloidSolidVec = fun v : EuclideanSpace ℝ (Fin 3) ↦
      e.symm ![-1 / 2 + v 1 * (Real.cos (v 2) + 1)⁻¹ + (v 1 - 1) * Real.cos (v 2),
        (1 - v 1) * Real.sin (v 2),
        v 0 * (v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)] := by
    ext v i
    fin_cases i <;>
      simp [e, oloidSolidVec_apply, oloidSolidParam_apply, oloidZRadius_apply, div_eq_mul_inv]
  rw [heq]
  refine (e.symm.toContinuousLinearMap.hasFDerivAt.comp u hvec).congr_fderiv ?_
  ext v i
  rw [oloidSolidFDeriv_apply_coord, Fin.sum_univ_three]
  fin_cases i <;> dsimp
  · change L₀ v = _
    simp only [L₀, oloidSolidMatrix_00, oloidSolidMatrix_01, oloidSolidMatrix_02, add_apply,
      smul_apply, smul_eq_mul, hp_apply, proj1, proj2]
    ring
  · change L₁ v = _
    simp only [L₁, oloidSolidMatrix_10, oloidSolidMatrix_11, oloidSolidMatrix_12, add_apply,
      smul_apply, smul_eq_mul, hp_apply, proj1, proj2]
    ring
  · change L₂ v = _
    simp only [L₂, oloidSolidMatrix_20, oloidSolidMatrix_21, oloidSolidMatrix_22, add_apply,
      smul_apply, smul_eq_mul, hp_apply, proj0, proj1, proj2]

private lemma det_oloidSolidMatrix (s m : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    (oloidSolidMatrix s m t).det = oloidSolidJac m t := by
  rw [Matrix.det_fin_three]
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_red (Set.Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_red ht
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
  have hsin2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  simp only [oloidSolidMatrix_00, oloidSolidMatrix_01, oloidSolidMatrix_02, oloidSolidMatrix_10,
    oloidSolidMatrix_11, oloidSolidMatrix_12, oloidSolidMatrix_20, oloidSolidMatrix_21,
    oloidSolidMatrix_22, oloidSolidJac_def, oloidZRadius_apply]
  set s2 := Real.sqrt (2 * Real.cos t + 1)
  have hs2_ne : s2 ≠ 0 := hsq
  have hs2_sq : s2 ^ 2 = 2 * Real.cos t + 1 := hrt
  field_simp
  rw [hs2_sq, hsin2]
  ring

theorem det_oloidSolidFDeriv (s m : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    (oloidSolidFDeriv s m t).det = oloidSolidJac m t := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Pi.basisFun ℝ (Fin 3)).map e.symm.toLinearEquiv
  have hmat : LinearMap.toMatrix b b (oloidSolidFDeriv s m t).toLinearMap =
      oloidSolidMatrix s m t := by
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    change b.repr (oloidSolidFDeriv s m t (b j)) i = oloidSolidMatrix s m t i j
    have hbj : ∀ k : Fin 3, b j k = (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k := by
      intro k
      dsimp [b, e]
      rw [Pi.basisFun_apply]
      rfl
    rw [show b.repr (oloidSolidFDeriv s m t (b j)) i = oloidSolidFDeriv s m t (b j) i from rfl,
      oloidSolidFDeriv_apply_coord]
    simp only [hbj, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat, det_oloidSolidMatrix s m ht]

theorem oloidSolidJac_pos {m t : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < oloidSolidJac m t := by
  have hc1 : 0 < Real.cos t + 1 := cos_add_one_pos_red (Set.Ioo_subset_Icc_self ht)
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_red ht
  have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) := Real.sqrt_pos.mpr h2c
  have hfac : 0 < (2 - 3 * m) * Real.cos t + 1 := by
    have hcle : Real.cos t ≤ 1 := Real.cos_le_one t
    have h1m : 0 < 1 - m := sub_pos.mpr hm.2
    rcases le_total 0 (Real.cos t) with h0 | h0
    · have hid : (2 - 3 * m) * Real.cos t + 1 = (1 - Real.cos t) + 3 * (1 - m) * Real.cos t := by
        ring
      rw [hid]
      rcases eq_or_lt_of_le h0 with hc0 | hc0
      · rw [← hc0]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hcle) (by positivity)
    · have hid : (2 - 3 * m) * Real.cos t + 1 = (2 * Real.cos t + 1) + 3 * m * (-Real.cos t) := by
        ring
      rw [hid]
      have hnonneg : 0 ≤ 3 * m * (-Real.cos t) := by nlinarith [hm.1]
      linarith
  have hm0 : 0 < m := hm.1
  rw [oloidSolidJac_def]
  positivity

/-! ### Change-of-variables and Fubini reduction -/

private noncomputable def toTripleMeasurableEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private lemma volume_preserving_toTriple :
    MeasurePreserving toTripleMeasurableEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)))

private lemma toTripleMeasurableEquiv_apply (u : EuclideanSpace ℝ (Fin 3)) :
    toTripleMeasurableEquiv u = (u 0, (u 1, u 2)) := rfl

private lemma toTripleMeasurableEquiv_symm_apply (p : ℝ × ℝ × ℝ) :
    toTripleMeasurableEquiv.symm p = mkVec3 p.1 p.2.1 p.2.2 := by
  ext i
  fin_cases i <;> rfl

theorem ae_eq_image_oloidSolidOpenBox :
    unitOloid =ᵐ[volume] oloidSolidVec '' oloidSolidOpenBox := by
  rw [MeasureTheory.ae_eq_set]
  exact ⟨volume_unitOloid_diff_image_oloidSolidVec_eq_zero,
    by rw [Set.sdiff_eq_empty.mpr oloidSolidVec_image_openBox_subset_unitOloid, measure_empty]⟩

/-- General reduction of a continuous 3D integral over `unitOloid` to a 3-fold iterated
interval integral over $t \in [-2\pi/3, 2\pi/3]$, $m \in [0, 1]$, and $s \in [-1, 1]$. -/
theorem setIntegral_unitOloid_eq_iterated {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : Continuous φ) :
    ∫ p in unitOloid, φ p =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        ∫ m in (0 : ℝ)..1,
          ∫ s in (-1 : ℝ)..1, oloidSolidJac m t * φ (oloidSolidParam s m t) := by
  rw [setIntegral_congr_set ae_eq_image_oloidSolidOpenBox]
  have hf' : ∀ u ∈ oloidSolidOpenBox,
      HasFDerivWithinAt oloidSolidVec (oloidSolidFDeriv (u 0) (u 1) (u 2)) oloidSolidOpenBox u :=
    fun u hu ↦ (hasFDerivAt_oloidSolidVec hu).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_oloidSolidOpenBox hf'
    injOn_oloidSolidVec]
  have hcongr : Set.EqOn
      (fun u ↦ |(oloidSolidFDeriv (u 0) (u 1) (u 2)).det| • φ (oloidSolidVec u))
      (fun u ↦ oloidSolidJac (u 1) (u 2) * φ (oloidSolidParam (u 0) (u 1) (u 2)))
      oloidSolidOpenBox := by
    intro u hu
    dsimp only
    rw [mem_oloidSolidOpenBox_iff] at hu
    rw [det_oloidSolidFDeriv (u 0) (u 1) hu.2.2,
      abs_of_pos (oloidSolidJac_pos hu.2.1 hu.2.2), smul_eq_mul, oloidSolidVec_apply]
  rw [setIntegral_congr_fun measurableSet_oloidSolidOpenBox hcongr]
  let S : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let M : Set ℝ := Set.Ioo (0 : ℝ) 1
  let T : Set ℝ := Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ oloidSolidJac p.2.1 p.2.2 * φ (oloidSolidParam p.1 p.2.1 p.2.2)
  have hpre : toTripleMeasurableEquiv ⁻¹' (S ×ˢ (M ×ˢ T)) = oloidSolidOpenBox := by
    ext u
    simp [S, M, T, toTripleMeasurableEquiv_apply]
  have htri : ∫ u in oloidSolidOpenBox,
        oloidSolidJac (u 1) (u 2) * φ (oloidSolidParam (u 0) (u 1) (u 2)) =
      ∫ p in S ×ˢ (M ×ˢ T), F p := by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin 3) ↦
        oloidSolidJac (u 1) (u 2) * φ (oloidSolidParam (u 0) (u 1) (u 2))) =
        F ∘ toTripleMeasurableEquiv := by
      ext u
      simp [F, toTripleMeasurableEquiv_apply]
    rw [hcomp, ← hpre]
    exact volume_preserving_toTriple.setIntegral_preimage_emb
      toTripleMeasurableEquiv.measurableEmbedding F (S ×ˢ (M ×ˢ T))
  rw [htri]
  let Kc : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3))
  have hKc_compact : IsCompact Kc :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF_cont : ContinuousOn F Kc := by
    have hjac_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ oloidSolidJac p.2.1 p.2.2) Kc := by
      have hc_add : ∀ p ∈ Kc, Real.cos p.2.2 + 1 ≠ 0 := fun p hp ↦
        (cos_add_one_pos_red hp.2.2).ne'
      have hnum : ContinuousOn
          (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * Real.sqrt (2 * Real.cos p.2.2 + 1) *
            ((2 - 3 * p.2.1) * Real.cos p.2.2 + 1)) Kc := by
        have hp_m : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
        have hp_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.2) :=
          Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
        have hp_sq : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2.2 + 1)) :=
          Real.continuous_sqrt.comp ((continuous_const.mul hp_c).add continuous_const)
        exact ((hp_m.mul hp_sq).mul
          (((continuous_const.sub (continuous_const.mul hp_m)).mul hp_c).add
            continuous_const)).continuousOn
      have hden : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (Real.cos p.2.2 + 1) ^ 2) Kc :=
        (((Real.continuous_cos.comp
          (continuous_snd.comp continuous_snd)).add continuous_const).pow 2).continuousOn
      exact hnum.div hden fun p hp ↦ pow_ne_zero 2 (hc_add p hp)
    have hparam_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ oloidSolidParam p.1 p.2.1 p.2.2) Kc := by
      have hc_add : ∀ p ∈ Kc, Real.cos p.2.2 + 1 ≠ 0 := fun p hp ↦
        (cos_add_one_pos_red hp.2.2).ne'
      let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      have heq : (fun p : ℝ × ℝ × ℝ ↦ oloidSolidParam p.1 p.2.1 p.2.2) =
          fun p ↦ e ![-1 / 2 + p.2.1 / (Real.cos p.2.2 + 1) + (p.2.1 - 1) * Real.cos p.2.2,
            (1 - p.2.1) * Real.sin p.2.2,
            p.1 * (p.2.1 * Real.sqrt (2 * Real.cos p.2.2 + 1) / (Real.cos p.2.2 + 1))] := by
        ext p i
        fin_cases i <;> simp [e, oloidSolidParam_apply, oloidZRadius_apply]
      rw [heq]
      refine e.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]
      intro i
      have hs : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
      have hm : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
      have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.2) :=
        Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
      have hsin : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin p.2.2) :=
        Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
      have hsq : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2.2 + 1)) :=
        Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
      fin_cases i <;> dsimp
      · exact (continuousOn_const.add
          (hm.continuousOn.div (hc.add continuous_const).continuousOn hc_add)).add
          ((hm.sub continuous_const).mul hc).continuousOn
      · exact ((continuous_const.sub hm).mul hsin).continuousOn
      · exact hs.continuousOn.mul
          ((hm.mul hsq).continuousOn.div (hc.add continuous_const).continuousOn hc_add)
    exact hjac_cont.mul (hφ.comp_continuousOn hparam_cont)
  have hF_int : Integrable F
      ((volume.restrict S).prod ((volume.restrict M).prod (volume.restrict T))) := by
    have hint : IntegrableOn F Kc (volume : Measure (ℝ × ℝ × ℝ)) :=
      hF_cont.integrableOn_compact hKc_compact
    have hsub := hint.mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hsub
  have h1 : Integrable (fun q : ℝ × ℝ ↦ ∫ s, F (s, q) ∂volume.restrict S)
      ((volume.restrict M).prod (volume.restrict T)) :=
    hF_int.integral_prod_right
  have hfub1 : ∫ p in S ×ˢ (M ×ˢ T), F p =
      ∫ q in M ×ˢ T, ∫ s in S, F (s, q) := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using integral_prod_symm F hF_int
  have hfub2 : ∫ q in M ×ˢ T, ∫ s in S, F (s, q) =
      ∫ t in T, ∫ m in M, ∫ s in S, F (s, (m, t)) := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integral_prod_symm (fun q : ℝ × ℝ ↦ ∫ s, F (s, q) ∂volume.restrict S) h1
  rw [hfub1, hfub2]
  have hle_t : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hle_m : (0 : ℝ) ≤ 1 := zero_le_one
  have hle_s : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [intervalIntegral.integral_of_le hle_m, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
  rw [intervalIntegral.integral_of_le hle_s, integral_Ioc_eq_integral_Ioo]

/-! ### Inner $s$- and $m$-integrations for $V$, $I_{xx}$, and $I_{yy}$ -/

private lemma integral_poly4_unit_red (a₁ a₂ a₃ a₄ : ℝ) :
    ∫ m in (0 : ℝ)..1, (a₁ * m + a₂ * m ^ 2 + a₃ * m ^ 3 + a₄ * m ^ 4) =
      a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  have hi1 : IntervalIntegrable (fun m : ℝ ↦ a₁ * m) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun m : ℝ ↦ a₂ * m ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun m : ℝ ↦ a₃ * m ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun m : ℝ ↦ a₄ * m ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp1 : ∫ m : ℝ in (0 : ℝ)..1, m = 1 / 2 := by rw [integral_id]; norm_num
  have hp2 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 2 = 1 / 3 := by rw [integral_pow 2]; norm_num
  have hp3 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 3 = 1 / 4 := by rw [integral_pow 3]; norm_num
  have hp4 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 4 = 1 / 5 := by rw [integral_pow 4]; norm_num
  rw [hp1, hp2, hp3, hp4]
  ring

private lemma integral_even_s_poly (A B : ℝ) :
    ∫ s in (-1 : ℝ)..1, (A + B * s ^ 2) = 2 * A + (2 / 3) * B := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ A) volume (-1) 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ B * s ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add hi0 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow 2]
  norm_num
  ring

/-- Reduction of `unitOloidVolume` to the 1D integral evaluated in `EllipticIntegrals.lean`. -/
theorem unitOloidVolume_eq_t_integral :
    unitOloidVolume =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 := by
  rw [unitOloidVolume_def, setIntegral_unitOloid_eq_iterated (continuous_const)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_red ht).ne'
  have hm_eq : ∀ m : ℝ, (∫ _s in (-1 : ℝ)..1, oloidSolidJac m t * 1) =
      (2 * Real.sqrt (2 * Real.cos t + 1) * (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2) * m +
        (-6 * Real.sqrt (2 * Real.cos t + 1) * Real.cos t / (Real.cos t + 1) ^ 2) * m ^ 2 +
        0 * m ^ 3 + 0 * m ^ 4 := by
    intro m
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [oloidSolidJac_def]
    ring
  simp_rw [hm_eq, integral_poly4_unit_red]
  ring

/-- Reduction of `unitOloidInertia 0 0` to the 1D volume-parameterized $t$-integral evaluated in
`EllipticIntegrals.lean`. -/
theorem unitOloidInertia_xx_eq_t_integral :
    unitOloidInertia 0 0 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        -(Real.sqrt (2 * Real.cos t + 1) *
          (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
            4 * Real.cos t ^ 2 - 22 * Real.cos t - 10)) / (30 * (Real.cos t + 1) ^ 4) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 ^ 2 + p 2 ^ 2) :=
    ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2)
  rw [unitOloidInertia_xx_eq_integral, setIntegral_unitOloid_eq_iterated hcont]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_red ht).ne'
  set c := Real.cos t
  set s := Real.sqrt (2 * c + 1)
  set d := 30 * (c + 1) ^ 4
  set b₁ := -60 * (c - 1) * (c + 1) ^ 3 * (2 * c + 1)
  set b₂ := 60 * (c - 1) * (c + 1) ^ 3 * (7 * c + 2)
  set b₃ := -20 * (24 * c ^ 5 + 51 * c ^ 4 + 6 * c ^ 3 - 52 * c ^ 2 - 34 * c - 4)
  set b₄ := 60 * c * (3 * c ^ 4 + 6 * c ^ 3 - 8 * c - 4)
  have hrt : s ^ 2 = 2 * c + 1 := Real.sq_sqrt (two_cos_add_one_nonneg_red ht)
  have hsin : Real.sin t ^ 2 = 1 - c ^ 2 := Real.sin_sq t
  have hm_eq : ∀ m : ℝ,
      (∫ s0 in (-1 : ℝ)..1, oloidSolidJac m t *
        (oloidSolidParam s0 m t 1 ^ 2 + oloidSolidParam s0 m t 2 ^ 2)) =
        (s * b₁ / d) * m + (s * b₂ / d) * m ^ 2 + (s * b₃ / d) * m ^ 3 +
          (s * b₄ / d) * m ^ 4 := by
    intro m
    have hs_eq : ∀ s0 : ℝ,
        oloidSolidJac m t * (oloidSolidParam s0 m t 1 ^ 2 + oloidSolidParam s0 m t 2 ^ 2) =
          oloidSolidJac m t * ((1 - m) * Real.sin t) ^ 2 +
            (oloidSolidJac m t * oloidZRadius m t ^ 2) * s0 ^ 2 := by
      intro s0
      simp only [oloidSolidParam_apply_one, oloidSolidParam_apply_two]
      ring
    simp_rw [hs_eq, integral_even_s_poly, oloidSolidJac_def, oloidZRadius_apply]
    change 2 * (m * s * ((2 - 3 * m) * c + 1) / (c + 1) ^ 2 * ((1 - m) * Real.sin t) ^ 2) +
        2 / 3 * (m * s * ((2 - 3 * m) * c + 1) / (c + 1) ^ 2 * (m * s / (c + 1)) ^ 2) =
      s * b₁ / d * m + s * b₂ / d * m ^ 2 + s * b₃ / d * m ^ 3 + s * b₄ / d * m ^ 4
    have hd_ne : d ≠ 0 := by dsimp [d]; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hc1)
    have hpow2 : (c + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
    have hpow4 : (c + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
    field_simp
    simp only [hsin, hrt]
    dsimp [b₁, b₂, b₃, b₄, d]
    ring
  simp_rw [hm_eq, integral_poly4_unit_red]
  have hid : b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5 =
      -(4 * c ^ 5 + 13 * c ^ 4 + 10 * c ^ 3 - 4 * c ^ 2 - 22 * c - 10) := by
    dsimp [b₁, b₂, b₃, b₄]
    ring
  calc
    s * b₁ / d / 2 + s * b₂ / d / 3 + s * b₃ / d / 4 + s * b₄ / d / 5
      = s * (b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5) / d := by ring
    _ = -(s * (4 * c ^ 5 + 13 * c ^ 4 + 10 * c ^ 3 - 4 * c ^ 2 - 22 * c - 10)) / d := by
        rw [hid]; ring

/-- Reduction of `unitOloidInertia 1 1` to the 1D volume-parameterized $t$-integral evaluated in
`EllipticIntegrals.lean`. -/
theorem unitOloidInertia_yy_eq_t_integral :
    unitOloidInertia 1 1 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        (Real.sqrt (2 * Real.cos t + 1) *
          (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
            53 * Real.cos t ^ 2 + 4 * Real.cos t + 15)) / (60 * (Real.cos t + 1) ^ 4) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 2 ^ 2) :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2)
  rw [unitOloidInertia_yy_eq_integral, setIntegral_unitOloid_eq_iterated hcont]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_red ht).ne'
  set c := Real.cos t
  set s := Real.sqrt (2 * c + 1)
  set d := 60 * (c + 1) ^ 4
  set b₁ := 30 * (c + 1) ^ 2 * (2 * c + 1) ^ 3
  set b₂ := -30 * (c + 1) * (2 * c + 1) ^ 2 * (7 * c ^ 2 + 7 * c + 4)
  set b₃ := 40 * (2 * c + 1) ^ 2 * (6 * c ^ 3 + 9 * c ^ 2 + 9 * c + 4)
  set b₄ := -120 * c * (3 * c ^ 4 + 6 * c ^ 3 + 9 * c ^ 2 + 8 * c + 4)
  have hrt : s ^ 2 = 2 * c + 1 := Real.sq_sqrt (two_cos_add_one_nonneg_red ht)
  have hm_eq : ∀ m : ℝ,
      (∫ s0 in (-1 : ℝ)..1, oloidSolidJac m t *
        (oloidSolidParam s0 m t 0 ^ 2 + oloidSolidParam s0 m t 2 ^ 2)) =
        (s * b₁ / d) * m + (s * b₂ / d) * m ^ 2 + (s * b₃ / d) * m ^ 3 +
          (s * b₄ / d) * m ^ 4 := by
    intro m
    have hs_eq : ∀ s0 : ℝ,
        oloidSolidJac m t * (oloidSolidParam s0 m t 0 ^ 2 + oloidSolidParam s0 m t 2 ^ 2) =
          oloidSolidJac m t * (-1 / 2 + m / (c + 1) + (m - 1) * c) ^ 2 +
            (oloidSolidJac m t * oloidZRadius m t ^ 2) * s0 ^ 2 := by
      intro s0
      simp only [oloidSolidParam_apply_zero, oloidSolidParam_apply_two, c]
      ring
    simp_rw [hs_eq, integral_even_s_poly, oloidSolidJac_def, oloidZRadius_apply]
    change 2 * (m * s * ((2 - 3 * m) * c + 1) / (c + 1) ^ 2 *
          (-1 / 2 + m / (c + 1) + (m - 1) * c) ^ 2) +
        2 / 3 * (m * s * ((2 - 3 * m) * c + 1) / (c + 1) ^ 2 * (m * s / (c + 1)) ^ 2) =
      s * b₁ / d * m + s * b₂ / d * m ^ 2 + s * b₃ / d * m ^ 3 + s * b₄ / d * m ^ 4
    have hd_ne : d ≠ 0 := by dsimp [d]; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hc1)
    have hpow2 : (c + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
    have hpow4 : (c + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
    field_simp
    simp only [hrt]
    dsimp [b₁, b₂, b₃, b₄, d]
    ring
  simp_rw [hm_eq, integral_poly4_unit_red]
  have hid : b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5 =
      8 * c ^ 5 + 36 * c ^ 4 + 64 * c ^ 3 + 53 * c ^ 2 + 4 * c + 15 := by
    dsimp [b₁, b₂, b₃, b₄]
    ring
  calc
    s * b₁ / d / 2 + s * b₂ / d / 3 + s * b₃ / d / 4 + s * b₄ / d / 5
      = s * (b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5) / d := by ring
    _ = s * (8 * c ^ 5 + 36 * c ^ 4 + 64 * c ^ 3 + 53 * c ^ 2 + 4 * c + 15) / d := by
        rw [hid]

/-! ### Open-box image inside `interior unitOloid` and 1D frontier remainder -/

private lemma contDiffAt_oloidSolidVec {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ oloidSolidOpenBox) :
    ContDiffAt ℝ 1 oloidSolidVec u := by
  rw [mem_oloidSolidOpenBox_iff] at hu
  have hc1 : Real.cos (u 2) + 1 ≠ 0 :=
    (cos_add_one_pos_red (Set.Ioo_subset_Icc_self hu.2.2)).ne'
  have h2c : 2 * Real.cos (u 2) + 1 ≠ 0 := (two_cos_add_one_pos_red hu.2.2).ne'
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have heq : oloidSolidVec = fun v : EuclideanSpace ℝ (Fin 3) ↦
      e.symm ![-1 / 2 + v 1 * (Real.cos (v 2) + 1)⁻¹ + (v 1 - 1) * Real.cos (v 2),
        (1 - v 1) * Real.sin (v 2),
        v 0 * (v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)] := by
    ext v i
    fin_cases i <;>
      simp [e, oloidSolidVec_apply, oloidSolidParam_apply, oloidZRadius_apply, div_eq_mul_inv]
  rw [heq]
  refine e.symm.toContinuousLinearMap.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i ↦ ?_)
  have hp0 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) u :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) u :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) u :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hcos2 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (v 2)) u :=
    hp2.cos
  have hsin2 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (v 2)) u :=
    hp2.sin
  have hinv : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ (Real.cos (v 2) + 1)⁻¹) u :=
    (hcos2.add contDiffAt_const).inv hc1
  have hsqrt : ContDiffAt ℝ 1
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (2 * Real.cos (v 2) + 1)) u :=
    ((contDiffAt_const.mul hcos2).add contDiffAt_const).sqrt h2c
  fin_cases i <;> dsimp
  · exact (contDiffAt_const.add (hp1.mul hinv)).add ((hp1.sub contDiffAt_const).mul hcos2)
  · exact (contDiffAt_const.sub hp1).mul hsin2
  · exact hp0.mul ((hp1.mul hsqrt).mul hinv)

private lemma range_oloidSolidFDeriv_eq_top {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ oloidSolidOpenBox) :
    (oloidSolidFDeriv (u 0) (u 1) (u 2)).range = ⊤ := by
  rw [mem_oloidSolidOpenBox_iff] at hu
  have hdet_ne : (oloidSolidMatrix (u 0) (u 1) (u 2)).det ≠ 0 := by
    rw [det_oloidSolidMatrix (u 0) (u 1) hu.2.2]
    exact (oloidSolidJac_pos hu.2.1 hu.2.2).ne'
  rw [Submodule.eq_top_iff']
  intro w
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let M := oloidSolidMatrix (u 0) (u 1) (u 2)
  refine ⟨e.symm (M⁻¹ *ᵥ e w), ?_⟩
  simp only [oloidSolidFDeriv, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  change e.symm (M *ᵥ e (e.symm (M⁻¹ *ᵥ e w))) = w
  rw [e.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet_ne.isUnit,
    Matrix.one_mulVec, e.symm_apply_apply]

private lemma isOpen_oloidSolidOpenBox : IsOpen oloidSolidOpenBox := by
  have h0 : IsOpen {u : EuclideanSpace ℝ (Fin 3) | u 0 ∈ Set.Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).continuous
  have h1 : IsOpen {u : EuclideanSpace ℝ (Fin 3) | u 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ).continuous
  have h2 : IsOpen
      {u : EuclideanSpace ℝ (Fin 3) | u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj 2 : _ →L[ℝ] ℝ).continuous
  have heq : oloidSolidOpenBox = {u : EuclideanSpace ℝ (Fin 3) |
      u 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)} := by
    ext u
    exact mem_oloidSolidOpenBox_iff u
  rw [heq]
  exact h0.inter (h1.inter h2)

/-- Every point in the open parameter box maps into the topological interior of `unitOloid` by
the inverse function theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`). -/
theorem oloidSolidVec_image_openBox_subset_interior_unitOloid :
    oloidSolidVec '' oloidSolidOpenBox ⊆ interior unitOloid := by
  rintro _ ⟨u, hu, rfl⟩
  have hstrict : HasStrictFDerivAt oloidSolidVec (oloidSolidFDeriv (u 0) (u 1) (u 2)) u :=
    (contDiffAt_oloidSolidVec hu).hasStrictFDerivAt (hasFDerivAt_oloidSolidVec hu) one_ne_zero
  have hmap := hstrict.map_nhds_eq_of_surj (range_oloidSolidFDeriv_eq_top hu)
  have himg_nhds : oloidSolidVec '' oloidSolidOpenBox ∈ nhds (oloidSolidVec u) := by
    rw [← hmap, Filter.mem_map]
    exact Filter.mem_of_superset (isOpen_oloidSolidOpenBox.mem_nhds hu)
      (Set.subset_preimage_image oloidSolidVec oloidSolidOpenBox)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset himg_nhds oloidSolidVec_image_openBox_subset_unitOloid)

private lemma unitOloid_y_eq_one_imp_z_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitOloid) (hy : p 1 = 1) : p 2 = 0 := by
  have ht : Real.pi / 2 ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhyp := unitOloid_supporting_hyperplane hp ht
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hy] at hhyp
  norm_num at hhyp
  exact hhyp

private lemma unitOloid_y_eq_neg_one_imp_z_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitOloid) (hy : p 1 = -1) : p 2 = 0 := by
  have ht : -Real.pi / 2 ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhyp := unitOloid_supporting_hyperplane hp ht
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  rw [hcos, hsin, hy] at hhyp
  norm_num at hhyp
  exact hhyp

private lemma unitOloid_line_pos_imp_z_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitOloid) (h : p 0 + Real.sqrt 3 * p 1 = 3 / 2) : p 2 = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {r | r 0 + Real.sqrt 3 * r 1 ≤ 3 / 2 ∧ (r 0 + Real.sqrt 3 * r 1 = 3 / 2 → r 2 = 0)}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change x 0 + Real.sqrt 3 * x 1 ≤ 3 / 2 ∧ (x 0 + Real.sqrt 3 * x 1 = 3 / 2 → x 2 = 0) at hx
    change y 0 + Real.sqrt 3 * y 1 ≤ 3 / 2 ∧ (y 0 + Real.sqrt 3 * y 1 = 3 / 2 → y 2 = 0) at hy
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1, hy.1]
    · intro heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq ⊢
      have hterm1 : 0 ≤ a * (3 / 2 - (x 0 + Real.sqrt 3 * x 1)) :=
        mul_nonneg ha (sub_nonneg.mpr hx.1)
      have hterm2 : 0 ≤ b * (3 / 2 - (y 0 + Real.sqrt 3 * y 1)) :=
        mul_nonneg hb (sub_nonneg.mpr hy.1)
      have hsum0 : a * (3 / 2 - (x 0 + Real.sqrt 3 * x 1)) +
          b * (3 / 2 - (y 0 + Real.sqrt 3 * y 1)) = 0 := by
        linear_combination (3 / 2 : ℝ) * hab - heq
      have h10 : a * (3 / 2 - (x 0 + Real.sqrt 3 * x 1)) = 0 := by linarith
      have h20 : b * (3 / 2 - (y 0 + Real.sqrt 3 * y 1)) = 0 := by linarith
      have hax : a * x 2 = 0 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · ring
        · have hx_eq : x 0 + Real.sqrt 3 * x 1 = 3 / 2 := by
            nlinarith [mul_eq_zero.mp h10]
          rw [hx.2 hx_eq, mul_zero]
      have hby : b * y 2 = 0 := by
        rcases eq_or_lt_of_le hb with rfl | hb'
        · ring
        · have hy_eq : y 0 + Real.sqrt 3 * y 1 = 3 / 2 := by
            nlinarith [mul_eq_zero.mp h20]
          rw [hy.2 hy_eq, mul_zero]
      linarith
  have hsub : circle₁ ∪ circle₂ ⊆ S := by
    rintro r (hr | hr)
    · rw [mem_circle₁_iff] at hr
      refine ⟨?_, fun _ ↦ hr.2⟩
      have hcs : (r 0 + 1 / 2 + Real.sqrt 3 * r 1) ^ 2 ≤ 2 ^ 2 := by
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [sq_nonneg (Real.sqrt 3 * (r 0 + 1 / 2) - r 1), hr.1]
      have hle2 : r 0 + 1 / 2 + Real.sqrt 3 * r 1 ≤ 2 :=
        (abs_le_of_sq_le_sq' hcs (by norm_num)).2
      linarith
    · rw [mem_circle₂_iff] at hr
      have hsq : (r 0 - 1 / 2) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (r 2), hr.1]
      have hle : r 0 ≤ 3 / 2 := by linarith [(abs_le_of_sq_le_sq' hsq zero_le_one).2]
      refine ⟨by rw [hr.2, mul_zero, add_zero]; exact hle, fun heq ↦ ?_⟩
      rw [hr.2, mul_zero, add_zero] at heq
      have hz2 : r 2 ^ 2 = 0 := by nlinarith [hr.1, heq]
      exact sq_eq_zero_iff.mp hz2
  rw [unitOloid_def] at hp
  exact (convexHull_min hsub hconv hp).2 h

private lemma unitOloid_line_neg_imp_z_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitOloid) (h : p 0 - Real.sqrt 3 * p 1 = 3 / 2) : p 2 = 0 := by
  have href : reflectY p ∈ unitOloid := by
    rw [← image_reflectY_unitOloid]
    exact Set.mem_image_of_mem _ hp
  have h' : (reflectY p) 0 + Real.sqrt 3 * (reflectY p) 1 = 3 / 2 := by
    simpa [reflectY_apply_zero, reflectY_apply_one, mul_neg, ← sub_eq_add_neg] using h
  simpa [reflectY_apply_two] using unitOloid_line_pos_imp_z_eq_zero href h'

private lemma mem_cone_of_disk2 {r : EuclideanSpace ℝ (Fin 3)}
    (hr : (r 0 - 1 / 2) ^ 2 + r 2 ^ 2 ≤ 1) :
    -3 / 2 ≤ r 0 ∧ Real.sqrt 3 * |r 2| ≤ r 0 + 3 / 2 := by
  have hsq : (r 0 - 1 / 2) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (r 2)]
  have hge : -1 / 2 ≤ r 0 := by linarith [(abs_le_of_sq_le_sq' hsq zero_le_one).1]
  have hr0_nonneg : 0 ≤ r 0 + 3 / 2 := by linarith
  have hsq_cone : (Real.sqrt 3 * |r 2|) ^ 2 ≤ (r 0 + 3 / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    nlinarith [sq_nonneg (r 0)]
  exact ⟨by linarith, (abs_le_of_sq_le_sq' hsq_cone hr0_nonneg).2⟩

private lemma unitOloid_subset_wedge_or_disk {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid) :
    (-3 / 2 ≤ p 0 ∧ p 0 ≤ 0 ∧ Real.sqrt 3 * |p 2| ≤ p 0 + 3 / 2) ∨
      ((p 0 - 1 / 2) ^ 2 + p 2 ^ 2 ≤ 1) := by
  let K₁ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {r | -3 / 2 ≤ r 0 ∧ r 0 ≤ 0 ∧ Real.sqrt 3 * |r 2| ≤ r 0 + 3 / 2}
  let K₂ : Set (EuclideanSpace ℝ (Fin 3)) := {r | (r 0 - 1 / 2) ^ 2 + r 2 ^ 2 ≤ 1}
  have hcone_mem : ∀ r ∈ K₁ ∪ K₂, -3 / 2 ≤ r 0 ∧ Real.sqrt 3 * |r 2| ≤ r 0 + 3 / 2 := by
    rintro r (hr | hr)
    · exact ⟨hr.1, hr.2.2⟩
    · exact mem_cone_of_disk2 hr
  have hK₂_conv : Convex ℝ K₂ := by
    intro x hx y hy a b ha hb hab
    change (x 0 - 1 / 2) ^ 2 + x 2 ^ 2 ≤ 1 at hx
    change (y 0 - 1 / 2) ^ 2 + y 2 ^ 2 ≤ 1 at hy
    change ((a • x + b • y) 0 - 1 / 2) ^ 2 + (a • x + b • y) 2 ^ 2 ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : a * x 0 + b * y 0 - 1 / 2 = a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) := by
      linear_combination (1 / 2 : ℝ) * hab
    rw [h0]
    have hq : (a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2)) ^ 2 + (a * x 2 + b * y 2) ^ 2 =
        a * ((x 0 - 1 / 2) ^ 2 + x 2 ^ 2) + b * ((y 0 - 1 / 2) ^ 2 + y 2 ^ 2) -
          a * b * (((x 0 - 1 / 2) - (y 0 - 1 / 2)) ^ 2 + (x 2 - y 2) ^ 2) := by
      have hb : b = 1 - a := by linarith
      rw [hb]
      ring
    have hsq_nonneg : 0 ≤ a * b * (((x 0 - 1 / 2) - (y 0 - 1 / 2)) ^ 2 + (x 2 - y 2) ^ 2) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hmix : ∀ x ∈ K₁, ∀ y ∈ K₂, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < (a • x + b • y) 0 → a • x + b • y ∈ K₂ := by
    intro x hx y hy a b ha hb hab hz0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz0
    have hy0_pos : 0 < y 0 := by
      by_contra hy0_le
      push Not at hy0_le
      nlinarith [hx.2.1]
    have hyx_pos : 0 < y 0 - x 0 := by linarith [hx.2.1]
    set α := y 0 / (y 0 - x 0)
    set β := (-x 0) / (y 0 - x 0)
    have hα_nonneg : 0 ≤ α := div_nonneg hy0_pos.le hyx_pos.le
    have hβ_nonneg : 0 ≤ β := div_nonneg (neg_nonneg.mpr hx.2.1) hyx_pos.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
    let w := α • x + β • y
    have hw0 : w 0 = 0 := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β]
      field_simp; ring
    have hwc := hcone_mem x (Or.inl hx)
    have hyc := hcone_mem y (Or.inr hy)
    have hw_cone : Real.sqrt 3 * |w 2| ≤ w 0 + 3 / 2 := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        Real.sqrt 3 * |α * x 2 + β * y 2|
          ≤ Real.sqrt 3 * (α * |x 2| + β * |y 2|) := by
            gcongr
            exact (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_nonneg hα_nonneg, abs_of_nonneg hβ_nonneg])
        _ = α * (Real.sqrt 3 * |x 2|) + β * (Real.sqrt 3 * |y 2|) := by ring
        _ ≤ α * (x 0 + 3 / 2) + β * (y 0 + 3 / 2) := by
            nlinarith [hwc.2, hyc.2]
        _ = α * x 0 + β * y 0 + 3 / 2 := by linear_combination (3 / 2 : ℝ) * hαβ
    rw [hw0, zero_add] at hw_cone
    have hw_K₂ : w ∈ K₂ := by
      change (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 ≤ 1
      have hw2_sq : w 2 ^ 2 ≤ 3 / 4 := by
        have hsq3 : (Real.sqrt 3 * |w 2|) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hw_cone 2
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq3
        linarith
      rw [hw0]
      linarith
    set t := (a * x 0 + b * y 0) / y 0
    have ht_nonneg : 0 ≤ t := div_nonneg hz0.le hy0_pos.le
    have ht_le_one : t ≤ 1 := by
      rw [div_le_one hy0_pos]
      have hax : a * x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx.2.1
      have hbx : b * y 0 ≤ 1 * y 0 := mul_le_mul_of_nonneg_right (by linarith) hy0_pos.le
      linarith
    have hz_eq : a • x + b • y = (1 - t) • w + t • y := by
      ext i
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, t]
      field_simp [hy0_pos.ne', hyx_pos.ne']
      have : a = 1 - b := by linarith
      rw [this]
      ring
    rw [hz_eq]
    exact hK₂_conv hw_K₂ hy (sub_nonneg.mpr ht_le_one) ht_nonneg (sub_add_cancel 1 t)
  have hconv : Convex ℝ (K₁ ∪ K₂) := by
    intro x hx y hy a b ha hb hab
    rcases le_or_gt ((a • x + b • y) 0) 0 with hz0 | hz0
    · refine Or.inl ⟨?_, hz0, ?_⟩
      · have hxc := (hcone_mem x hx).1
        have hyc := (hcone_mem y hy).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have ha3 : -(3 / 2) * a ≤ a * x 0 := by nlinarith
        have hb3 : -(3 / 2) * b ≤ b * y 0 := by nlinarith
        have hab3 : -(3 / 2) * a + -(3 / 2) * b = -3 / 2 := by
          linear_combination -(3 / 2 : ℝ) * hab
        linarith
      · have hxc := (hcone_mem x hx).2
        have hyc := (hcone_mem y hy).2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          Real.sqrt 3 * |a * x 2 + b * y 2|
            ≤ Real.sqrt 3 * (a * |x 2| + b * |y 2|) := by
              gcongr
              exact (abs_add_le _ _).trans_eq (by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
          _ = a * (Real.sqrt 3 * |x 2|) + b * (Real.sqrt 3 * |y 2|) := by ring
          _ ≤ a * (x 0 + 3 / 2) + b * (y 0 + 3 / 2) := by nlinarith
          _ = a * x 0 + b * y 0 + 3 / 2 := by linear_combination (3 / 2 : ℝ) * hab
    · rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
      · exfalso
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz0
        nlinarith [hx₁.2.1, hy₁.2.1]
      · exact Or.inr (hmix x hx₁ y hy₂ a b ha hb hab hz0)
      · have hcomm : a • x + b • y = b • y + a • x := add_comm _ _
        rw [hcomm]
        exact Or.inr (hmix y hy₁ x hx₂ b a hb ha (add_comm a b ▸ hab) (by rwa [← hcomm]))
      · exact Or.inr (hK₂_conv hx₂ hy₂ ha hb hab)
  have hsub : circle₁ ∪ circle₂ ⊆ K₁ ∪ K₂ := by
    rintro r (hr | hr)
    · rw [mem_circle₁_iff] at hr
      have hsq : (r 0 + 1 / 2) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (r 1), hr.1]
      rcases abs_le_of_sq_le_sq' hsq zero_le_one with ⟨hlo, hhi⟩
      rcases le_or_gt (r 0) 0 with hr0 | hr0
      · exact Or.inl ⟨by linarith, hr0, by rw [hr.2, abs_zero, mul_zero]; linarith⟩
      · exact Or.inr (show (r 0 - 1 / 2) ^ 2 + r 2 ^ 2 ≤ 1 by rw [hr.2]; nlinarith)
    · rw [mem_circle₂_iff] at hr
      exact Or.inr hr.1.le
  rw [unitOloid_def] at hp
  exact convexHull_min hsub hconv hp

private lemma mem_unitOloid_of_mem_disk2 {w : EuclideanSpace ℝ (Fin 3)}
    (hw1 : w 1 = 0) (hw2 : (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 ≤ 1) : w ∈ unitOloid := by
  set d := Real.sqrt ((w 0 - 1 / 2) ^ 2 + w 2 ^ 2)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_le : d ≤ 1 := Real.sqrt_le_one.mpr hw2
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hsq0 : (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 = 0 := by
      have : d ^ 2 = (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hd0] at this; linarith
    have hw0 : w 0 = 1 / 2 := by nlinarith [sq_nonneg (w 2)]
    have hw2' : w 2 = 0 := by nlinarith [sq_nonneg (w 0 - 1 / 2)]
    have hw_eq : w = (1 / 2 : ℝ) • mkVec3 (3 / 2) 0 0 + (1 / 2 : ℝ) • mkVec3 (-1 / 2) 0 0 := by
      ext i; fin_cases i <;> simp [hw0, hw1, hw2']; norm_num
    rw [hw_eq]
    refine convex_unitOloid (circle₂_subset_unitOloid ?_) (circle₂_subset_unitOloid ?_)
      (by norm_num) (by norm_num) (by norm_num)
    · rw [mem_circle₂_iff]; norm_num
    · rw [mem_circle₂_iff]; norm_num
  · let u := mkVec3 (1 / 2 + (w 0 - 1 / 2) / d) 0 (w 2 / d)
    let v := mkVec3 (1 / 2 - (w 0 - 1 / 2) / d) 0 (-w 2 / d)
    have hd_sq : d ^ 2 = (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hu : u ∈ circle₂ := by
      rw [mem_circle₂_iff]
      refine ⟨?_, rfl⟩
      simp only [u, mkVec3_apply_zero, mkVec3_apply_two]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp
      linarith
    have hv : v ∈ circle₂ := by
      rw [mem_circle₂_iff]
      refine ⟨?_, rfl⟩
      simp only [v, mkVec3_apply_zero, mkVec3_apply_two]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp
      linarith
    have hw_eq : w = ((1 + d) / 2) • u + ((1 - d) / 2) • v := by
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have h0 : w 0 = ((1 + d) / 2) * u 0 + ((1 - d) / 2) * v 0 := by
        simp only [u, v, mkVec3_apply_zero]; field_simp; ring
      have h1 : w 1 = ((1 + d) / 2) * u 1 + ((1 - d) / 2) * v 1 := by simp [u, v, hw1]
      have h2 : w 2 = ((1 + d) / 2) * u 2 + ((1 - d) / 2) * v 2 := by
        simp only [u, v, mkVec3_apply_two]; field_simp; ring
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [hw_eq]
    exact convex_unitOloid (circle₂_subset_unitOloid hu) (circle₂_subset_unitOloid hv)
      (by linarith) (by linarith) (by ring)

private lemma mem_unitOloid_of_mem_wedge1 {w : EuclideanSpace ℝ (Fin 3)}
    (hw1 : w 1 = 0) (hlo : -3 / 2 ≤ w 0) (hhi : w 0 ≤ 0)
    (hcone : Real.sqrt 3 * |w 2| ≤ w 0 + 3 / 2) : w ∈ unitOloid := by
  set θ := (w 0 + 3 / 2) / (3 / 2)
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ_le : θ ≤ 1 := by dsimp [θ]; linarith
  rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
  · have hw0 : w 0 = -3 / 2 := by dsimp [θ] at hθ0; linarith
    have hw2 : w 2 = 0 := by
      have : Real.sqrt 3 * |w 2| ≤ 0 := by linarith
      have hs3 : 0 < Real.sqrt 3 := by positivity
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right this hs3) (abs_nonneg _))
    refine circle₁_subset_unitOloid ?_
    rw [mem_circle₁_iff, hw0, hw1, hw2]
    norm_num
  · let a := mkVec3 (-3 / 2) 0 0
    let b := mkVec3 0 0 (w 2 / θ)
    have ha_mem : a ∈ unitOloid := by
      refine circle₁_subset_unitOloid ?_
      rw [mem_circle₁_iff]
      simp only [a, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
      norm_num
    have hb_mem : b ∈ unitOloid := by
      refine mem_unitOloid_of_mem_disk2 rfl ?_
      simp only [b, mkVec3_apply_zero, mkVec3_apply_two]
      have h1 : |w 2 / θ| ≤ Real.sqrt 3 / 2 := by
        rw [abs_div, abs_of_pos hθ_pos, div_le_iff₀ hθ_pos]
        have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have h3_mul : 3 * |w 2| ≤ 3 * (Real.sqrt 3 / 2 * θ) := by
          calc
            3 * |w 2| = Real.sqrt 3 * (Real.sqrt 3 * |w 2|) := by rw [← mul_assoc, hs3]
            _ ≤ Real.sqrt 3 * (w 0 + 3 / 2) := mul_le_mul_of_nonneg_left hcone (Real.sqrt_nonneg 3)
            _ = Real.sqrt 3 * ((3 / 2) * θ) := by dsimp [θ]; ring_nf
            _ = 3 * (Real.sqrt 3 / 2 * θ) := by ring
        linarith
      have h2 : (w 2 / θ) ^ 2 ≤ 3 / 4 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [sq_abs, h34] at hsq
        exact hsq
      linarith only [h2]
    have hw_eq : w = (1 - θ) • a + θ • b := by
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      have h0 : w 0 = (1 - θ) * a 0 + θ * b 0 := by
        simp only [a, b, mkVec3_apply_zero, θ]; ring
      have h1 : w 1 = (1 - θ) * a 1 + θ * b 1 := by simp [a, b, hw1]
      have h2 : w 2 = (1 - θ) * a 2 + θ * b 2 := by
        simp only [a, b, mkVec3_apply_two]; field_simp; ring
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [hw_eq]
    exact convex_unitOloid ha_mem hb_mem (sub_nonneg.mpr hθ_le) hθ_nonneg (sub_add_cancel 1 θ)

private lemma disk2_open_subset_interior_unitOloid {p : EuclideanSpace ℝ (Fin 3)}
    (hp1 : p 1 = 0) (hp2 : (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 < 1) :
    p ∈ interior unitOloid := by
  set d₀ := Real.sqrt ((p 0 - 1 / 2) ^ 2 + p 2 ^ 2)
  have hd₀_nonneg : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hd₀_lt : d₀ < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hp2)
  have hd₀_sq : d₀ ^ 2 = (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  set r := (1 - d₀) / 5
  have hr_def : r = (1 - d₀) / 5 := rfl
  have hr_pos : 0 < r := by linarith only [hd₀_lt, hr_def]
  have hr_le : r ≤ 1 / 5 := by linarith only [hd₀_nonneg, hr_def]
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun q hq ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have h0_lt : |q 0 - p 0| < r :=
    lt_of_le_of_lt
      (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) 0) hq
  have h1_lt : |q 1| < r := by
    have := PiLp.norm_apply_le (q - p) 1
    simpa [PiLp.sub_apply, hp1, Real.norm_eq_abs] using lt_of_le_of_lt this hq
  have h2_lt : |q 2 - p 2| < r :=
    lt_of_le_of_lt
      (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) 2) hq
  set lam := |q 1|
  have hlam_nonneg : 0 ≤ lam := abs_nonneg _
  have hlam_lt_r : lam < r := h1_lt
  have h1mlam_pos : 0 < 1 - lam := by linarith only [hlam_lt_r, hr_le]
  let sgn : ℝ := if 0 ≤ q 1 then 1 else -1
  let a := mkVec3 (-1 / 2) sgn 0
  have ha_mem : a ∈ unitOloid := by
    refine circle₁_subset_unitOloid ?_
    rw [mem_circle₁_iff]
    simp only [a, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, sgn]
    split_ifs <;> norm_num
  let w : EuclideanSpace ℝ (Fin 3) := (1 - lam)⁻¹ • (q - lam • a)
  have hw1 : w 1 = 0 := by
    simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_one, sgn, lam]
    split_ifs with hq1
    · rw [abs_of_nonneg hq1]; ring
    · rw [abs_of_neg (lt_of_not_ge hq1)]; ring
  have hw2 : (w 0 - 1 / 2) ^ 2 + w 2 ^ 2 ≤ 1 := by
    have hw0_eq : (1 - lam) * (w 0 - 1 / 2) = q 0 - 1 / 2 + lam := by
      simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_zero]
      field_simp [h1mlam_pos.ne']
      ring
    have hw2_eq : (1 - lam) * w 2 = q 2 := by
      simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_two]
      field_simp [h1mlam_pos.ne']
      ring
    set δa := q 0 - p 0 + lam
    set δb := q 2 - p 2
    have hδa_abs : |δa| < 2 * r := by
      have htri : |δa| ≤ |q 0 - p 0| + |lam| := abs_add_le (q 0 - p 0) lam
      rw [abs_of_nonneg hlam_nonneg] at htri
      linarith only [htri, h0_lt, hlam_lt_r]
    have hδ_sq : δa ^ 2 + δb ^ 2 ≤ (3 * r) ^ 2 := by
      have hδa2 : δa ^ 2 ≤ (2 * r) ^ 2 := by
        rw [← sq_abs δa]
        exact pow_le_pow_left₀ (abs_nonneg _) hδa_abs.le 2
      have hδb2 : δb ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs δb]
        exact pow_le_pow_left₀ (abs_nonneg _) h2_lt.le 2
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      linarith only [hδa2, hδb2, hr2]
    have hcs : ((p 0 - 1 / 2) * δa + p 2 * δb) ^ 2 ≤ (d₀ * (3 * r)) ^ 2 := by
      have hid : ((p 0 - 1 / 2) * δa + p 2 * δb) ^ 2 ≤
          ((p 0 - 1 / 2) ^ 2 + p 2 ^ 2) * (δa ^ 2 + δb ^ 2) := by
        have hs : 0 ≤ ((p 0 - 1 / 2) * δb - p 2 * δa) ^ 2 := sq_nonneg _
        linarith only [hs]
      rw [← hd₀_sq] at hid
      have hrhs : d₀ ^ 2 * (δa ^ 2 + δb ^ 2) ≤ d₀ ^ 2 * (3 * r) ^ 2 :=
        mul_le_mul_of_nonneg_left hδ_sq (sq_nonneg _)
      exact hid.trans (hrhs.trans_eq (by ring))
    have hdot : (p 0 - 1 / 2) * δa + p 2 * δb ≤ d₀ * (3 * r) :=
      (abs_le_of_sq_le_sq' hcs (by positivity)).2
    have hnum_sq : (q 0 - 1 / 2 + lam) ^ 2 + q 2 ^ 2 ≤ (1 - lam) ^ 2 := by
      have hq0_eq : q 0 - 1 / 2 + lam = (p 0 - 1 / 2) + δa := by dsimp [δa]; ring
      have hq2_eq : q 2 = p 2 + δb := by dsimp [δb]; ring
      rw [hq0_eq, hq2_eq]
      have hid : ((p 0 - 1 / 2) + δa) ^ 2 + (p 2 + δb) ^ 2 =
          ((p 0 - 1 / 2) ^ 2 + p 2 ^ 2) + 2 * ((p 0 - 1 / 2) * δa + p 2 * δb) +
            (δa ^ 2 + δb ^ 2) := by ring
      rw [hid, ← hd₀_sq]
      have hbd : d₀ ^ 2 + 2 * ((p 0 - 1 / 2) * δa + p 2 * δb) + (δa ^ 2 + δb ^ 2) ≤
          (d₀ + 3 * r) ^ 2 := by
        calc
          d₀ ^ 2 + 2 * ((p 0 - 1 / 2) * δa + p 2 * δb) + (δa ^ 2 + δb ^ 2)
            ≤ d₀ ^ 2 + 2 * (d₀ * (3 * r)) + (3 * r) ^ 2 := by linarith only [hdot, hδ_sq]
          _ = (d₀ + 3 * r) ^ 2 := by ring
      have hd_le : d₀ + 3 * r ≤ 1 - lam := by linarith only [hlam_lt_r, hr_def, hr_pos]
      have hsq_le : (d₀ + 3 * r) ^ 2 ≤ (1 - lam) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd_le 2
      exact hbd.trans hsq_le
    have hlhs : ((1 - lam) ^ 2) * ((w 0 - 1 / 2) ^ 2 + w 2 ^ 2) ≤ (1 - lam) ^ 2 * 1 := by
      have heq : ((1 - lam) ^ 2) * ((w 0 - 1 / 2) ^ 2 + w 2 ^ 2) =
          (q 0 - 1 / 2 + lam) ^ 2 + q 2 ^ 2 := by
        rw [← hw0_eq, ← hw2_eq]; ring
      linarith only [heq, hnum_sq]
    exact le_of_mul_le_mul_left hlhs (sq_pos_of_pos h1mlam_pos)
  have hq_eq : q = lam • a + (1 - lam) • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ h1mlam_pos.ne', one_smul]
    abel
  rw [hq_eq]
  exact convex_unitOloid ha_mem (mem_unitOloid_of_mem_disk2 hw1 hw2) hlam_nonneg h1mlam_pos.le
    (by ring)

private lemma wedge1_open_subset_interior_unitOloid {p : EuclideanSpace ℝ (Fin 3)}
    (hp1 : p 1 = 0) (hp0_lo : -3 / 2 < p 0) (hp0_hi : p 0 < 0)
    (hp_cone : Real.sqrt 3 * |p 2| < p 0 + 3 / 2) : p ∈ interior unitOloid := by
  set m₀ := min (p 0 + 3 / 2 - Real.sqrt 3 * |p 2|) (min (p 0 + 3 / 2) (-p 0))
  have hm₀_pos : 0 < m₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  set r := min (m₀ / 5) (1 / 2 : ℝ)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  have h5r : 5 * r ≤ m₀ := by linarith [min_le_left (m₀ / 5) (1 / 2 : ℝ)]
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun q hq ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have h0_lt : |q 0 - p 0| < r :=
    lt_of_le_of_lt
      (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) 0) hq
  have h1_lt : |q 1| < r := by
    have := PiLp.norm_apply_le (q - p) 1
    simpa [PiLp.sub_apply, hp1, Real.norm_eq_abs] using lt_of_le_of_lt this hq
  have h2_lt : |q 2 - p 2| < r :=
    lt_of_le_of_lt
      (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) 2) hq
  set lam := |q 1|
  have hlam_nonneg : 0 ≤ lam := abs_nonneg _
  have hlam_lt_r : lam < r := h1_lt
  have h1mlam_pos : 0 < 1 - lam := by linarith
  let sgn : ℝ := if 0 ≤ q 1 then 1 else -1
  let a := mkVec3 (-1 / 2) sgn 0
  have ha_mem : a ∈ unitOloid := by
    refine circle₁_subset_unitOloid ?_
    rw [mem_circle₁_iff]
    simp only [a, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, sgn]
    split_ifs <;> norm_num
  let w : EuclideanSpace ℝ (Fin 3) := (1 - lam)⁻¹ • (q - lam • a)
  have hw1 : w 1 = 0 := by
    simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_one, sgn, lam]
    split_ifs with hq1
    · rw [abs_of_nonneg hq1]; ring
    · rw [abs_of_neg (lt_of_not_ge hq1)]; ring
  have hw0_eq : (1 - lam) * w 0 = q 0 + lam / 2 := by
    simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_zero]
    field_simp [h1mlam_pos.ne']
    ring
  have hw2_eq : (1 - lam) * w 2 = q 2 := by
    simp only [w, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkVec3_apply_two]
    field_simp [h1mlam_pos.ne']
    ring
  have hw0_lo : -3 / 2 ≤ w 0 := by
    have hm_le : m₀ ≤ p 0 + 3 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hq0_lo : p 0 - r < q 0 := (abs_lt.mp h0_lt).1 |> fun h ↦ by linarith
    have hnum : 0 ≤ (1 - lam) * (w 0 + 3 / 2) := by linarith
    have hdiv : 0 ≤ w 0 + 3 / 2 := (mul_nonneg_iff_of_pos_left h1mlam_pos).mp hnum
    linarith
  have hw0_hi : w 0 ≤ 0 := by
    have hm_le : m₀ ≤ -p 0 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hq0_hi : q 0 < p 0 + r := (abs_lt.mp h0_lt).2 |> fun h ↦ by linarith
    have hnum : (1 - lam) * w 0 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hnum h1mlam_pos
  have hw_cone : Real.sqrt 3 * |w 2| ≤ w 0 + 3 / 2 := by
    have hm_le : m₀ ≤ p 0 + 3 / 2 - Real.sqrt 3 * |p 2| := min_le_left _ _
    have hs3_le : Real.sqrt 3 ≤ 2 := by
      have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hq2_bd : |q 2| ≤ |p 2| + r := by
      calc
        |q 2| = |p 2 + (q 2 - p 2)| := by ring_nf
        _ ≤ |p 2| + |q 2 - p 2| := abs_add_le _ _
        _ ≤ |p 2| + r := by linarith
    have hq0_lo : p 0 - r < q 0 := (abs_lt.mp h0_lt).1 |> fun h ↦ by linarith
    have hnum : Real.sqrt 3 * |q 2| ≤ q 0 + 3 / 2 - lam := by
      have hmul : Real.sqrt 3 * |q 2| ≤ Real.sqrt 3 * |p 2| + Real.sqrt 3 * r := by
        calc
          Real.sqrt 3 * |q 2| ≤ Real.sqrt 3 * (|p 2| + r) := by gcongr
          _ = Real.sqrt 3 * |p 2| + Real.sqrt 3 * r := by ring
      nlinarith
    have hscaled : (1 - lam) * (Real.sqrt 3 * |w 2|) ≤ (1 - lam) * (w 0 + 3 / 2) := by
      have hlhs : (1 - lam) * (Real.sqrt 3 * |w 2|) = Real.sqrt 3 * |q 2| := by
        have hmul : (1 - lam) * (Real.sqrt 3 * |w 2|) =
            Real.sqrt 3 * (|1 - lam| * |w 2|) := by
          rw [abs_of_pos h1mlam_pos]; ring
        rw [hmul, ← abs_mul, hw2_eq]
      have hrhs : (1 - lam) * (w 0 + 3 / 2) = q 0 + 3 / 2 - lam := by linarith [hw0_eq]
      rw [hlhs, hrhs]
      exact hnum
    exact le_of_mul_le_mul_left hscaled h1mlam_pos
  have hq_eq : q = lam • a + (1 - lam) • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ h1mlam_pos.ne', one_smul]
    abel
  rw [hq_eq]
  exact convex_unitOloid ha_mem (mem_unitOloid_of_mem_wedge1 hw1 hw0_lo hw0_hi hw_cone)
    hlam_nonneg h1mlam_pos.le (by ring)

/-- Every point of `frontier unitOloid` not hit by the open upper or lower parametric sheet
charts belongs to one of eight explicit 1-dimensional curves/segments (`circle₁`, `circle₂`, or
six affine line segments). -/
theorem unitOloid_frontier_decomp {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ frontier unitOloid)
    (hp_plus : ¬ ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam 1 m t = p)
    (hp_minus : ¬ ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam (-1) m t = p) :
    p ∈ circle₁ ∨ p ∈ circle₂ ∨
      (|p 0| ≤ 2 ∧ p 1 = 1 ∧ p 2 = 0) ∨
      (|p 0| ≤ 2 ∧ p 1 = -1 ∧ p 2 = 0) ∨
      (|p 1| ≤ 2 ∧ p 0 + Real.sqrt 3 * p 1 = 3 / 2 ∧ p 2 = 0) ∨
      (|p 1| ≤ 2 ∧ p 0 - Real.sqrt 3 * p 1 = 3 / 2 ∧ p 2 = 0) ∨
      (p 1 = 0 ∧ p 0 ∈ Set.Icc (-3 / 2 : ℝ) 0 ∧ Real.sqrt 3 * p 2 = p 0 + 3 / 2) ∨
      (p 1 = 0 ∧ p 0 ∈ Set.Icc (-3 / 2 : ℝ) 0 ∧ -Real.sqrt 3 * p 2 = p 0 + 3 / 2) := by
  rw [isCompact_unitOloid.isClosed.frontier_eq] at hp
  rcases hp with ⟨hp_mem, hp_nint⟩
  have hp_nopen : p ∉ oloidSolidVec '' oloidSolidOpenBox :=
    fun h ↦ hp_nint (oloidSolidVec_image_openBox_subset_interior_unitOloid h)
  have hnorm2 : ‖p‖ ≤ 2 := by
    have := unitOloid_subset_closedBall hp_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hcoord_le : ∀ i : Fin 3, |p i| ≤ 2 := fun i ↦ by
    have hi : |p i| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
    exact hi.trans hnorm2
  rcases unitOloid_frontier_case_split hp_mem hp_nopen hp_plus hp_minus with
      hc1 | hy0 | hy1 | hym1 | hpos | hneg
  · exact Or.inl hc1
  · rcases unitOloid_subset_wedge_or_disk hp_mem with ⟨hlo, hhi, hcone⟩ | hdisk
    · rcases eq_or_lt_of_le hlo with hlo_eq | hlo_lt
      · refine Or.inl ?_
        rw [mem_circle₁_iff]
        have hz0 : p 2 = 0 := by
          have hmul : Real.sqrt 3 * |p 2| ≤ 0 := by linarith
          have hs3 : 0 < Real.sqrt 3 := by positivity
          exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hmul hs3) (abs_nonneg _))
        rw [← hlo_eq, hy0, hz0]
        norm_num
      · rcases eq_or_lt_of_le hhi with hhi_eq | hhi_lt
        · have hdisk0 : (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 ≤ 1 := by
            have hsq : (Real.sqrt 3 * |p 2|) ^ 2 ≤ (3 / 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq
            rw [hhi_eq]
            linarith
          rcases eq_or_lt_of_le hdisk0 with hd_eq | hd_lt
          · exact Or.inr (Or.inl ((mem_circle₂_iff p).mpr ⟨hd_eq, hy0⟩))
          · exact absurd (disk2_open_subset_interior_unitOloid hy0 hd_lt) hp_nint
        · by_cases hcone_eq : Real.sqrt 3 * |p 2| = p 0 + 3 / 2
          · rcases le_total 0 (p 2) with hp2 | hp2
            · rw [abs_of_nonneg hp2] at hcone_eq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨hy0, ⟨hlo, hhi⟩, hcone_eq⟩))))))
            · rw [abs_of_nonpos hp2, mul_neg, ← neg_mul] at hcone_eq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr ⟨hy0, ⟨hlo, hhi⟩, hcone_eq⟩))))))
          · have hcone_lt : Real.sqrt 3 * |p 2| < p 0 + 3 / 2 :=
              lt_of_le_of_ne hcone hcone_eq
            exact absurd
              (wedge1_open_subset_interior_unitOloid hy0 hlo_lt hhi_lt hcone_lt) hp_nint
    · rcases eq_or_lt_of_le hdisk with hd_eq | hd_lt
      · exact Or.inr (Or.inl ((mem_circle₂_iff p).mpr ⟨hd_eq, hy0⟩))
      · exact absurd (disk2_open_subset_interior_unitOloid hy0 hd_lt) hp_nint
  · exact Or.inr (Or.inr (Or.inl ⟨hcoord_le 0, hy1, unitOloid_y_eq_one_imp_z_eq_zero hp_mem hy1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hcoord_le 0, hym1, unitOloid_y_eq_neg_one_imp_z_eq_zero hp_mem hym1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hcoord_le 1, hpos, unitOloid_line_pos_imp_z_eq_zero hp_mem hpos⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hcoord_le 1, hneg, unitOloid_line_neg_imp_z_eq_zero hp_mem hneg⟩)))))

end Papers.arxiv_2603_15145
