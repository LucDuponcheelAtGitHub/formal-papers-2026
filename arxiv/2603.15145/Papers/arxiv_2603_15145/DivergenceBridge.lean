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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_15145.BoundarySurface
public import Papers.arxiv_2603_15145.EllipticIntegrals
public import Papers.arxiv_2603_15145.SolidReduction
public import Papers.arxiv_2603_15145.SurfaceParametrization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Papers.arxiv_2603_15145.BoxDivergence

/-!
# Divergence Theorem Bridge for the Unit Oloid Moment of Inertia

This module formalizes the divergence-theorem reduction of the 3D principal moments of inertia
$I_{xx}$ and $I_{yy}$ to both the intrinsic 2D Hausdorff boundary surface integrals over
`frontier unitOloid` and the 2D parametric surface integrals over $(m, t) \in [0, 1] \times
[-2\pi/3, 2\pi/3]$, together with the Fubini swap between $\int_0^1 \int_{-2\pi/3}^{2\pi/3}
\mathrm{d}t\,\mathrm{d}m$ and $\int_{-2\pi/3}^{2\pi/3} \int_0^1 \mathrm{d}m\,\mathrm{d}t$.

## Main declarations

* `Papers.arxiv_2603_15145.oloidDivFieldXX`, `Papers.arxiv_2603_15145.oloidDivFieldYY`:
  the vector fields $(x(y^2 + z^2), 0, 0)$ and $(0, y(x^2 + z^2), 0)$ whose divergences are
  $y^2 + z^2$ and $x^2 + z^2$, plus `oloidDivFieldXX_reflectZ` and `oloidDivFieldYY_reflectZ`.
* `Papers.arxiv_2603_15145.boundary_integral_xx_eq_surface_double_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_boundary_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_surface_double_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_surface_double_integral_t_m`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_finaleqxx`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_trig_integral_via_divergence`:
  intrinsic boundary flux integrals, parametric surface double integrals,
  Eq. `\eqref{eq:finaleqxx}`, and Eq. (121) for $I_{xx}$.
* `Papers.arxiv_2603_15145.boundary_integral_yy_eq_surface_double_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_boundary_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_surface_double_integral`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_surface_double_integral_t_m`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_finaleqyy`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_trig_integral_via_divergence`:
  intrinsic boundary flux integrals, parametric surface double integrals,
  Eq. `\eqref{eq:finaleqyy}`, and Eq. (122) for $I_{yy}$.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\eqref{eq:intixx}`, `\eqref{eq:intiyy}`, `\eqref{eq:finaleqxx}`,
    `\eqref{eq:finaleqyy}`, lines 81--90, 111--124): `oloidDivFieldXX`, `oloidDivFieldYY`,
    `div_oloidDivFieldXX`, `div_oloidDivFieldYY`, `unitOloidInertia_xx_eq_boundary_integral`,
    `boundary_integral_xx_eq_surface_double_integral`,
    `unitOloidInertia_yy_eq_boundary_integral`, `boundary_integral_yy_eq_surface_double_integral`,
    and the substituted/reduced forms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory Set Topology

/-! ### Trigonometric bounds -/

private lemma cos_two_pi_div_three_div : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma cos_ge_neg_half_div {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : -1 / 2 ≤ Real.cos t := by
  rw [← cos_two_pi_div_three_div]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2
  · rw [← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma cos_add_one_pos_div {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < Real.cos t + 1 := by
  linarith [cos_ge_neg_half_div ht]

private lemma cos_gt_neg_half_div {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : -1 / 2 < Real.cos t := by
  rw [← cos_two_pi_div_three_div]
  have hpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi0 : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.strictAntiOn_cos ⟨ht0, ht.2.le.trans hpi⟩ ⟨hpi0, hpi⟩ ht.2
  · rw [← Real.cos_neg t]
    exact Real.strictAntiOn_cos ⟨neg_nonneg.mpr ht0, by linarith [ht.1, Real.pi_pos]⟩
      ⟨hpi0, hpi⟩ (by linarith [ht.1])

private lemma two_cos_add_one_pos_div {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < 2 * Real.cos t + 1 := by
  linarith [cos_gt_neg_half_div ht]

/-! ### Divergence vector fields for $I_{xx}$ and $I_{yy}$ -/

/-- The smooth vector field $F_{xx}(x, y, z) = (x(y^2 + z^2), 0, 0)$ used to transform $I_{xx}$
into a boundary integral via the divergence theorem. -/
noncomputable def oloidDivFieldXX (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (p 0 * (p 1 ^ 2 + p 2 ^ 2)) 0 0

/-- The smooth vector field $F_{yy}(x, y, z) = (0, y(x^2 + z^2), 0)$ used to transform $I_{yy}$
into a boundary integral via the divergence theorem. -/
noncomputable def oloidDivFieldYY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 0 (p 1 * (p 0 ^ 2 + p 2 ^ 2)) 0

theorem oloidDivFieldXX_def (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldXX p = mkVec3 (p 0 * (p 1 ^ 2 + p 2 ^ 2)) 0 0 := by
  unfold oloidDivFieldXX; rfl

theorem oloidDivFieldYY_def (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldYY p = mkVec3 0 (p 1 * (p 0 ^ 2 + p 2 ^ 2)) 0 := by
  unfold oloidDivFieldYY; rfl

@[simp]
theorem oloidDivFieldXX_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldXX p 0 = p 0 * (p 1 ^ 2 + p 2 ^ 2) := by
  simp [oloidDivFieldXX]

@[simp]
theorem oloidDivFieldXX_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldXX p 1 = 0 := by
  simp [oloidDivFieldXX]

@[simp]
theorem oloidDivFieldXX_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldXX p 2 = 0 := by
  simp [oloidDivFieldXX]

@[simp]
theorem oloidDivFieldYY_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldYY p 0 = 0 := by
  simp [oloidDivFieldYY]

@[simp]
theorem oloidDivFieldYY_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldYY p 1 = p 1 * (p 0 ^ 2 + p 2 ^ 2) := by
  simp [oloidDivFieldYY]

@[simp]
theorem oloidDivFieldYY_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldYY p 2 = 0 := by
  simp [oloidDivFieldYY]

private lemma symm_equiv_vec3 (a b c : ℝ) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ![a, b, c] = mkVec3 a b c := by
  ext i
  fin_cases i <;> rfl

/-- Divergence of `oloidDivFieldXX` equals $y^2 + z^2$. -/
theorem div_oloidDivFieldXX (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt oloidDivFieldXX f' p ∧
        (∑ i : Fin 3, f' (EuclideanSpace.single i (1 : ℝ)) i) = p 1 ^ 2 + p 2 ^ 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (p 1 ^ 2 + p 2 ^ 2) • proj0 + p 0 • ((2 * p 1) • proj1 + (2 * p 2) • proj2)
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 * (q 1 ^ 2 + q 2 ^ 2)) L0 p := by
    have hsq1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 ^ 2) ((2 * p 1) • proj1) p := by
      refine (proj1.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v; simp [proj1]
    have hsq2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 ^ 2) ((2 * p 2) • proj2) p := by
      refine (proj2.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v; simp [proj2]
    exact (proj0.hasFDerivAt.mul (hsq1.add hsq2)).congr_fderiv (by
      ext v
      simp [L0, proj0, proj1, proj2]
      ring)
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![L0, 0, 0])
  refine ⟨f', ?_, ?_⟩
  · have heq : oloidDivFieldXX = fun q ↦ e ![q 0 * (q 1 ^ 2 + q 2 ^ 2), 0, 0] := by
      ext q i
      rw [symm_equiv_vec3, oloidDivFieldXX_def]
    rw [heq]
    refine e.toContinuousLinearMap.hasFDerivAt.comp p (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i <;> dsimp
    · exact h0
    · exact hasFDerivAt_const 0 p
    · exact hasFDerivAt_const 0 p
  · rw [Fin.sum_univ_three]
    simp [f', e, L0, proj0, proj1, proj2, EuclideanSpace.single]

/-- Divergence of `oloidDivFieldYY` equals $x^2 + z^2$. -/
theorem div_oloidDivFieldYY (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt oloidDivFieldYY f' p ∧
        (∑ i : Fin 3, f' (EuclideanSpace.single i (1 : ℝ)) i) = p 0 ^ 2 + p 2 ^ 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (p 0 ^ 2 + p 2 ^ 2) • proj1 + p 1 • ((2 * p 0) • proj0 + (2 * p 2) • proj2)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 * (q 0 ^ 2 + q 2 ^ 2)) L1 p := by
    have hsq0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 ^ 2) ((2 * p 0) • proj0) p := by
      refine (proj0.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v; simp [proj0]
    have hsq2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 ^ 2) ((2 * p 2) • proj2) p := by
      refine (proj2.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v; simp [proj2]
    exact (proj1.hasFDerivAt.mul (hsq0.add hsq2)).congr_fderiv (by
      ext v
      simp [L1, proj0, proj1, proj2]
      ring)
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![0, L1, 0])
  refine ⟨f', ?_, ?_⟩
  · have heq : oloidDivFieldYY = fun q ↦ e ![0, q 1 * (q 0 ^ 2 + q 2 ^ 2), 0] := by
      ext q i
      rw [symm_equiv_vec3, oloidDivFieldYY_def]
    rw [heq]
    refine e.toContinuousLinearMap.hasFDerivAt.comp p (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i <;> dsimp
    · exact hasFDerivAt_const 0 p
    · exact h1
    · exact hasFDerivAt_const 0 p
  · rw [Fin.sum_univ_three]
    simp [f', e, L1, proj0, proj1, proj2, EuclideanSpace.single]

theorem inner_oloidDivFieldXX_oloidNormalPlus (m t : ℝ) :
    inner ℝ (oloidDivFieldXX (oloidParamPlus m t)) (oloidNormalPlus m t) =
      oloidParamX m t * (oloidParamY m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 0 := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

theorem inner_oloidDivFieldYY_oloidNormalPlus (m t : ℝ) :
    inner ℝ (oloidDivFieldYY (oloidParamPlus m t)) (oloidNormalPlus m t) =
      oloidParamY m t * (oloidParamX m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 1 := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

/-! ### Piola pullback calculus and box divergence theorem -/

private noncomputable def pX (m t : ℝ) : ℝ :=
  -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t

private noncomputable def pY (m t : ℝ) : ℝ :=
  (1 - m) * Real.sin t

private noncomputable def pZ (m t : ℝ) : ℝ :=
  m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)

private noncomputable def pXm (t : ℝ) : ℝ :=
  Real.cos t + 1 / (Real.cos t + 1)

private noncomputable def pXt (m t : ℝ) : ℝ :=
  m * Real.sin t / (Real.cos t + 1) ^ 2 + (1 - m) * Real.sin t

private noncomputable def pYm (t : ℝ) : ℝ :=
  -Real.sin t

private noncomputable def pYt (m t : ℝ) : ℝ :=
  (1 - m) * Real.cos t

private noncomputable def pZm (t : ℝ) : ℝ :=
  Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)

private noncomputable def pZt (m t : ℝ) : ℝ :=
  m * Real.sin t * Real.cos t / ((Real.cos t + 1) ^ 2 * Real.sqrt (2 * Real.cos t + 1))

private noncomputable def pXmt (t : ℝ) : ℝ :=
  -Real.sin t + Real.sin t / (Real.cos t + 1) ^ 2

private noncomputable def pYmt (t : ℝ) : ℝ :=
  -Real.cos t

private lemma hasDerivAt_pX_m (m t : ℝ) :
    HasDerivAt (fun m' ↦ pX m' t) (pXm t) m := by
  have h1 : HasDerivAt (fun m' ↦ -1 / 2 + m' * (1 / (Real.cos t + 1)))
      (1 * (1 / (Real.cos t + 1))) m :=
    (hasDerivAt_const_add_iff (-1 / 2)).mpr ((hasDerivAt_id m).mul_const _)
  have h2 : HasDerivAt (fun m' ↦ (m' - 1) * Real.cos t) (1 * Real.cos t) m :=
    ((hasDerivAt_id m).sub_const 1).mul_const _
  convert h1.add h2 using 1
  · ext m'; simp [pX, div_eq_mul_inv]
  · simp [pXm]; ring

private lemma hasDerivAt_pX_t (m : ℝ) {t : ℝ} (hc1 : Real.cos t + 1 ≠ 0) :
    HasDerivAt (fun t' ↦ pX m t') (pXt m t) t := by
  have hdcos : HasDerivAt (fun t' ↦ Real.cos t' + 1) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).add_const 1
  have h1 : HasDerivAt (fun t' ↦ -1 / 2 + m * (Real.cos t' + 1)⁻¹)
      (m * (-(-Real.sin t) / (Real.cos t + 1) ^ 2)) t :=
    (hasDerivAt_const_add_iff (-1 / 2)).mpr ((hdcos.inv hc1).const_mul m)
  have h2 : HasDerivAt (fun t' ↦ (m - 1) * Real.cos t') ((m - 1) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (m - 1)
  convert h1.add h2 using 1
  · ext t'; simp [pX, div_eq_mul_inv]
  · simp [pXt]; ring

private lemma hasDerivAt_pY_m (m t : ℝ) :
    HasDerivAt (fun m' ↦ pY m' t) (pYm t) m := by
  simpa [pY, pYm] using ((hasDerivAt_id m).const_sub 1).mul_const (Real.sin t)

private lemma hasDerivAt_pY_t (m t : ℝ) :
    HasDerivAt (fun t' ↦ pY m t') (pYt m t) t := by
  simpa [pY, pYt] using (Real.hasDerivAt_sin t).const_mul (1 - m)

private lemma hasDerivAt_pZ_m (m t : ℝ) :
    HasDerivAt (fun m' ↦ pZ m' t) (pZm t) m := by
  convert (hasDerivAt_id m).mul_const (pZm t) using 1
  · ext m'; simp [pZ, pZm]; ring
  · ring

private lemma hasDerivAt_pZ_t (m : ℝ) {t : ℝ} (hc1 : Real.cos t + 1 ≠ 0)
    (h2c : 0 < 2 * Real.cos t + 1) :
    HasDerivAt (fun t' ↦ pZ m t') (pZt m t) t := by
  have hdcos : HasDerivAt (fun t' ↦ Real.cos t' + 1) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).add_const 1
  have hdsq : HasDerivAt (fun t' ↦ Real.sqrt (2 * Real.cos t' + 1))
      ((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1))) t :=
    (((Real.hasDerivAt_cos t).const_mul 2).add_const 1).sqrt h2c.ne'
  have hdiv := hdsq.div hdcos hc1
  convert hdiv.const_mul m using 1
  · ext t'; simp [pZ]; ring
  · have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
    have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
    simp only [pZt]
    field_simp
    simp only [mul_comm (Real.cos t) 2, hrt]
    ring

private lemma hasDerivAt_pXm_t {t : ℝ} (hc1 : Real.cos t + 1 ≠ 0) :
    HasDerivAt pXm (pXmt t) t := by
  have hdcos : HasDerivAt (fun t' ↦ Real.cos t' + 1) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).add_const 1
  refine (((Real.hasDerivAt_cos t).add (hdcos.inv hc1)).congr_of_eventuallyEq
    (Eventually.of_forall fun t' ↦ by simp [pXm, div_eq_mul_inv])).congr_deriv ?_
  dsimp [pXmt]
  ring

private lemma hasDerivAt_pXt_m (m t : ℝ) :
    HasDerivAt (fun m' ↦ pXt m' t) (pXmt t) m := by
  have h1 : HasDerivAt (fun m' ↦ m' * (Real.sin t / (Real.cos t + 1) ^ 2))
      (1 * (Real.sin t / (Real.cos t + 1) ^ 2)) m :=
    (hasDerivAt_id m).mul_const _
  have h2 : HasDerivAt (fun m' ↦ (1 - m') * Real.sin t) ((-1) * Real.sin t) m :=
    ((hasDerivAt_id m).const_sub 1).mul_const _
  convert h1.add h2 using 1
  · ext m'; simp [pXt]; ring
  · simp [pXmt]; ring

private lemma hasDerivAt_pYm_t (t : ℝ) : HasDerivAt pYm (pYmt t) t := by
  change HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t
  exact (Real.hasDerivAt_sin t).neg

private lemma hasDerivAt_pYt_m (m t : ℝ) :
    HasDerivAt (fun m' ↦ pYt m' t) (pYmt t) m := by
  simpa [pYt, pYmt] using ((hasDerivAt_id m).const_sub 1).mul_const (Real.cos t)

private lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r ↦ f r ^ 2) (2 * f x * f') x := by
  refine (hf.pow 2).congr_deriv ?_
  norm_num


private lemma differentiableAt_proj_fin3 (i : Fin 3) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt

private lemma fderiv_single_eq_of_hasDerivAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    {i : Fin 3} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hpart : HasDerivAt (fun r ↦ f (Function.update x i r)) d (x i)) :
    fderiv ℝ f x (Pi.single i 1) = d := by
  let γ : ℝ → Fin 3 → ℝ := fun r ↦ x + (r - x i) • Pi.single i (1 : ℝ)
  have hγ_eq : ∀ r, γ r = Function.update x i r := by
    intro r
    ext j
    by_cases hj : j = i
    · subst hj; simp [γ]
    · simp [γ, Function.update, hj]
  have hγ_at : γ (x i) = x := by rw [hγ_eq, Function.update_eq_self]
  have hγ_der : HasDerivAt γ (Pi.single i 1) (x i) := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
    simpa [γ, one_smul] using (hsub.smul_const (Pi.single i (1 : ℝ))).const_add x
  have hcomp :
      HasDerivAt (fun r ↦ f (Function.update x i r)) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
    have hf' : DifferentiableAt ℝ f (γ (x i)) := hγ_at.symm ▸ hf
    have h0 := hf'.hasFDerivAt.comp_hasDerivAt (x i) hγ_der
    rw [hγ_at] at h0
    simpa only [Function.comp_def, hγ_eq] using h0
  exact hcomp.unique hpart

private lemma det_jac_identity (m : ℝ) {t : ℝ} (hc1 : Real.cos t + 1 ≠ 0) :
    pZ m t * (pXm t * pYt m t - pYm t * pXt m t) = oloidSolidJac m t := by
  have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  simp only [pZ, pXm, pYt, pYm, pXt, oloidSolidJac_def]
  field_simp
  rw [hsin]
  ring

private noncomputable def piolaXX : Fin 3 → (Fin 3 → ℝ) → ℝ
  | 0, x =>
      let g := pX (x 1) (x 2) * (pY (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      g * (x 0 * (pYm (x 2) * pZt (x 1) (x 2) - pZm (x 2) * pYt (x 1) (x 2)))
  | 1, x =>
      let g := pX (x 1) (x 2) * (pY (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      g * (pYt (x 1) (x 2) * pZ (x 1) (x 2))
  | 2, x =>
      let g := pX (x 1) (x 2) * (pY (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      g * (-pYm (x 2) * pZ (x 1) (x 2))

private noncomputable def piolaYY : Fin 3 → (Fin 3 → ℝ) → ℝ
  | 0, x =>
      let h := pY (x 1) (x 2) * (pX (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      h * (x 0 * (pZm (x 2) * pXt (x 1) (x 2) - pXm (x 2) * pZt (x 1) (x 2)))
  | 1, x =>
      let h := pY (x 1) (x 2) * (pX (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      h * (-pXt (x 1) (x 2) * pZ (x 1) (x 2))
  | 2, x =>
      let h := pY (x 1) (x 2) * (pX (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2)
      h * (pXm (x 2) * pZ (x 1) (x 2))

private lemma differentiableAt_piola_factors {x : Fin 3 → ℝ}
    (ht : x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pX (y 1) (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pY (y 1) (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pZ (y 1) (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pXm (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pXt (y 1) (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pYm (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pYt (y 1) (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pZm (y 2)) x ∧
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ pZt (y 1) (y 2)) x := by
  have hc1 : Real.cos (x 2) + 1 ≠ 0 := (cos_add_one_pos_div (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos (x 2) + 1 := two_cos_add_one_pos_div ht
  have hsq : Real.sqrt (2 * Real.cos (x 2) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
  dsimp only [pX, pY, pZ, pXm, pXt, pYm, pYt, pZm, pZt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    fun_prop (disch := first | exact hc1 | exact h2c.ne' |
      exact pow_ne_zero 2 hc1 | exact mul_ne_zero (pow_ne_zero 2 hc1) hsq)

private lemma differentiableAt_piolaXX (i : Fin 3) {x : Fin 3 → ℝ}
    (ht : x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    DifferentiableAt ℝ (piolaXX i) x := by
  rcases differentiableAt_piola_factors ht with ⟨dX, dY, dZ, _, _, dYm, dYt, dZm, dZt⟩
  have dp0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x := differentiableAt_proj_fin3 0 x
  have dg : DifferentiableAt ℝ
      (fun y : Fin 3 → ℝ ↦ pX (y 1) (y 2) * (pY (y 1) (y 2) ^ 2 + (y 0 * pZ (y 1) (y 2)) ^ 2))
      x :=
    dX.mul ((dY.pow 2).add ((dp0.mul dZ).pow 2))
  fin_cases i
  · exact dg.mul (dp0.mul ((dYm.mul dZt).sub (dZm.mul dYt)))
  · exact dg.mul (dYt.mul dZ)
  · exact dg.mul (dYm.neg.mul dZ)

private lemma differentiableAt_piolaYY (i : Fin 3) {x : Fin 3 → ℝ}
    (ht : x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    DifferentiableAt ℝ (piolaYY i) x := by
  rcases differentiableAt_piola_factors ht with ⟨dX, dY, dZ, dXm, dXt, _, _, dZm, dZt⟩
  have dp0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x := differentiableAt_proj_fin3 0 x
  have dh : DifferentiableAt ℝ
      (fun y : Fin 3 → ℝ ↦ pY (y 1) (y 2) * (pX (y 1) (y 2) ^ 2 + (y 0 * pZ (y 1) (y 2)) ^ 2))
      x :=
    dY.mul ((dX.pow 2).add ((dp0.mul dZ).pow 2))
  fin_cases i
  · exact dh.mul (dp0.mul ((dZm.mul dXt).sub (dXm.mul dZt)))
  · exact dh.mul (dXt.neg.mul dZ)
  · exact dh.mul (dXm.mul dZ)

private lemma sum_fderiv_piolaXX_eq {x : Fin 3 → ℝ}
    (ht : x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    (∑ i : Fin 3, fderiv ℝ (piolaXX i) x (Pi.single i 1)) =
      oloidSolidJac (x 1) (x 2) * (pY (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2) := by
  have hc1 : Real.cos (x 2) + 1 ≠ 0 := (cos_add_one_pos_div (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos (x 2) + 1 := two_cos_add_one_pos_div ht
  set s := x 0
  set m := x 1
  set t := x 2
  set g := pX m t * (pY m t ^ 2 + (s * pZ m t) ^ 2)
  let gs := pX m t * (2 * s * pZ m t ^ 2)
  let gm := pXm t * (pY m t ^ 2 + (s * pZ m t) ^ 2) +
    pX m t * (2 * pY m t * pYm t + 2 * (s * pZ m t) * (s * pZm t))
  let gt := pXt m t * (pY m t ^ 2 + (s * pZ m t) ^ 2) +
    pX m t * (2 * pY m t * pYt m t + 2 * (s * pZ m t) * (s * pZt m t))
  have h_upd0 : ∀ r : ℝ, Function.update x 0 r 0 = r ∧
      Function.update x 0 r 1 = m ∧ Function.update x 0 r 2 = t :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have h_upd1 : ∀ r : ℝ, Function.update x 1 r 0 = s ∧
      Function.update x 1 r 1 = r ∧ Function.update x 1 r 2 = t :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have h_upd2 : ∀ r : ℝ, Function.update x 2 r 0 = s ∧
      Function.update x 2 r 1 = m ∧ Function.update x 2 r 2 = r :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have hd0 : HasDerivAt (fun r ↦ piolaXX 0 (Function.update x 0 r))
      (gs * (s * (pYm t * pZt m t - pZm t * pYt m t)) +
        g * (pYm t * pZt m t - pZm t * pYt m t)) s := by
    have hg0 : HasDerivAt (fun r ↦ pX m t * (pY m t ^ 2 + (r * pZ m t) ^ 2)) gs s := by
      have hmul : HasDerivAt (fun r ↦ r * pZ m t) (1 * pZ m t) s :=
        (hasDerivAt_id' s).mul_const (pZ m t)
      have hsq := (hasDerivAt_sq_comp hmul).const_add (pY m t ^ 2) |>.const_mul (pX m t)
      refine hsq.congr_deriv ?_
      dsimp [gs]; ring
    have hc : HasDerivAt (fun r ↦ r * (pYm t * pZt m t - pZm t * pYt m t))
        (1 * (pYm t * pZt m t - pZm t * pYt m t)) s :=
      (hasDerivAt_id' s).mul_const _
    have hprod := hg0.mul hc
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [piolaXX, Pi.mul_apply]; rw [(h_upd0 r).1, (h_upd0 r).2.1, (h_upd0 r).2.2]
    · simp only [one_mul]; rfl
  have hd1 : HasDerivAt (fun r ↦ piolaXX 1 (Function.update x 1 r))
      (gm * (pYt m t * pZ m t) + g * (pYmt t * pZ m t + pYt m t * pZm t)) m := by
    have hg1 : HasDerivAt (fun r ↦ pX r t * (pY r t ^ 2 + (s * pZ r t) ^ 2)) gm m := by
      have hy2 := hasDerivAt_sq_comp (hasDerivAt_pY_m m t)
      have hz2 := hasDerivAt_sq_comp ((hasDerivAt_pZ_m m t).const_mul s)
      exact (hasDerivAt_pX_m m t).mul (hy2.add hz2)
    have hc : HasDerivAt (fun r ↦ pYt r t * pZ r t) (pYmt t * pZ m t + pYt m t * pZm t) m :=
      (hasDerivAt_pYt_m m t).mul (hasDerivAt_pZ_m m t)
    refine (hg1.mul hc).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [piolaXX, Pi.mul_apply]; rw [(h_upd1 r).1, (h_upd1 r).2.1, (h_upd1 r).2.2]
  have hd2 : HasDerivAt (fun r ↦ piolaXX 2 (Function.update x 2 r))
      (gt * (-pYm t * pZ m t) + g * (-pYmt t * pZ m t + -pYm t * pZt m t)) t := by
    have hg2 : HasDerivAt (fun r ↦ pX m r * (pY m r ^ 2 + (s * pZ m r) ^ 2)) gt t := by
      have hy2 := hasDerivAt_sq_comp (hasDerivAt_pY_t m t)
      have hz2 := hasDerivAt_sq_comp ((hasDerivAt_pZ_t m hc1 h2c).const_mul s)
      exact (hasDerivAt_pX_t m hc1).mul (hy2.add hz2)
    have hc : HasDerivAt (fun r ↦ -pYm r * pZ m r) (-pYmt t * pZ m t + -pYm t * pZt m t) t :=
      (hasDerivAt_pYm_t t).neg.mul (hasDerivAt_pZ_t m hc1 h2c)
    refine (hg2.mul hc).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [piolaXX, Pi.mul_apply]; rw [(h_upd2 r).1, (h_upd2 r).2.1, (h_upd2 r).2.2]
  rw [Fin.sum_univ_three,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaXX 0 ht) hd0,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaXX 1 ht) hd1,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaXX 2 ht) hd2]
  rw [← det_jac_identity m hc1]
  dsimp [gs, gm, gt, g]
  ring

private lemma sum_fderiv_piolaYY_eq {x : Fin 3 → ℝ}
    (ht : x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    (∑ i : Fin 3, fderiv ℝ (piolaYY i) x (Pi.single i 1)) =
      oloidSolidJac (x 1) (x 2) * (pX (x 1) (x 2) ^ 2 + (x 0 * pZ (x 1) (x 2)) ^ 2) := by
  have hc1 : Real.cos (x 2) + 1 ≠ 0 := (cos_add_one_pos_div (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos (x 2) + 1 := two_cos_add_one_pos_div ht
  set s := x 0
  set m := x 1
  set t := x 2
  set h := pY m t * (pX m t ^ 2 + (s * pZ m t) ^ 2)
  let hs := pY m t * (2 * s * pZ m t ^ 2)
  let hm := pYm t * (pX m t ^ 2 + (s * pZ m t) ^ 2) +
    pY m t * (2 * pX m t * pXm t + 2 * (s * pZ m t) * (s * pZm t))
  let ht_d := pYt m t * (pX m t ^ 2 + (s * pZ m t) ^ 2) +
    pY m t * (2 * pX m t * pXt m t + 2 * (s * pZ m t) * (s * pZt m t))
  have h_upd0 : ∀ r : ℝ, Function.update x 0 r 0 = r ∧
      Function.update x 0 r 1 = m ∧ Function.update x 0 r 2 = t :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have h_upd1 : ∀ r : ℝ, Function.update x 1 r 0 = s ∧
      Function.update x 1 r 1 = r ∧ Function.update x 1 r 2 = t :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have h_upd2 : ∀ r : ℝ, Function.update x 2 r 0 = s ∧
      Function.update x 2 r 1 = m ∧ Function.update x 2 r 2 = r :=
    fun r ↦ ⟨rfl, rfl, rfl⟩
  have hd0 : HasDerivAt (fun r ↦ piolaYY 0 (Function.update x 0 r))
      (hs * (s * (pZm t * pXt m t - pXm t * pZt m t)) +
        h * (pZm t * pXt m t - pXm t * pZt m t)) s := by
    have hh0 : HasDerivAt (fun r ↦ pY m t * (pX m t ^ 2 + (r * pZ m t) ^ 2)) hs s := by
      have hmul : HasDerivAt (fun r ↦ r * pZ m t) (1 * pZ m t) s :=
        (hasDerivAt_id' s).mul_const (pZ m t)
      have hsq := (hasDerivAt_sq_comp hmul).const_add (pX m t ^ 2) |>.const_mul (pY m t)
      refine hsq.congr_deriv ?_
      dsimp [hs]; ring
    have hc : HasDerivAt (fun r ↦ r * (pZm t * pXt m t - pXm t * pZt m t))
        (1 * (pZm t * pXt m t - pXm t * pZt m t)) s :=
      (hasDerivAt_id' s).mul_const _
    refine ((hh0.mul hc).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [piolaYY, Pi.mul_apply]; rw [(h_upd0 r).1, (h_upd0 r).2.1, (h_upd0 r).2.2]
    · simp only [one_mul]; rfl
  have hd1 : HasDerivAt (fun r ↦ piolaYY 1 (Function.update x 1 r))
      (hm * (-pXt m t * pZ m t) + h * (-pXmt t * pZ m t + -pXt m t * pZm t)) m := by
    have hh1 : HasDerivAt (fun r ↦ pY r t * (pX r t ^ 2 + (s * pZ r t) ^ 2)) hm m := by
      have hx2 := hasDerivAt_sq_comp (hasDerivAt_pX_m m t)
      have hz2 := hasDerivAt_sq_comp ((hasDerivAt_pZ_m m t).const_mul s)
      exact (hasDerivAt_pY_m m t).mul (hx2.add hz2)
    have hc : HasDerivAt (fun r ↦ -pXt r t * pZ r t) (-pXmt t * pZ m t + -pXt m t * pZm t) m :=
      (hasDerivAt_pXt_m m t).neg.mul (hasDerivAt_pZ_m m t)
    refine (hh1.mul hc).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [piolaYY, Pi.mul_apply]; rw [(h_upd1 r).1, (h_upd1 r).2.1, (h_upd1 r).2.2]
  have hd2 : HasDerivAt (fun r ↦ piolaYY 2 (Function.update x 2 r))
      (ht_d * (pXm t * pZ m t) + h * (pXmt t * pZ m t + pXm t * pZt m t)) t := by
    have hh2 : HasDerivAt (fun r ↦ pY m r * (pX m r ^ 2 + (s * pZ m r) ^ 2)) ht_d t := by
      have hx2 := hasDerivAt_sq_comp (hasDerivAt_pX_t m hc1)
      have hz2 := hasDerivAt_sq_comp ((hasDerivAt_pZ_t m hc1 h2c).const_mul s)
      exact (hasDerivAt_pY_t m t).mul (hx2.add hz2)
    have hc : HasDerivAt (fun r ↦ pXm r * pZ m r) (pXmt t * pZ m t + pXm t * pZt m t) t :=
      (hasDerivAt_pXm_t hc1).mul (hasDerivAt_pZ_t m hc1 h2c)
    refine (hh2.mul hc).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [piolaYY, Pi.mul_apply]; rw [(h_upd2 r).1, (h_upd2 r).2.1, (h_upd2 r).2.2]
  rw [Fin.sum_univ_three,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaYY 0 ht) hd0,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaYY 1 ht) hd1,
    fderiv_single_eq_of_hasDerivAt (differentiableAt_piolaYY 2 ht) hd2]
  rw [← det_jac_identity m hc1]
  dsimp [hs, hm, ht_d, h]
  ring

private lemma piolaXX_zero_face_eq (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    piolaXX 0 ![1, m, t] - piolaXX 0 ![-1, m, t] =
      2 * (oloidParamX m t * (oloidParamY m t ^ 2 + oloidParamZ m t ^ 2) *
        oloidNormalPlus m t 0) := by
  have hn0 : pYm t * pZt m t - pZm t * pYt m t = oloidNormalPlus m t 0 := by
    have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_div (Ioo_subset_Icc_self ht)).ne'
    have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_div ht
    have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
    have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
    have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    have hch2 : Real.cos (t / 2) ^ 2 = (Real.cos t + 1) / 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      linarith
    rw [oloidNormalPlus_apply_zero m ht, hch2]
    simp only [pYm, pZt, pZm, pYt]
    field_simp
    rw [show Real.cos t * 2 + 1 = 2 * Real.cos t + 1 by ring, hrt, hsin]
    ring
  simp only [piolaXX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hn0, oloidParamX_def, oloidParamY_def, oloidParamZ_def]
  simp only [pX, pY, pZ]
  ring

private lemma piolaYY_zero_face_eq (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    piolaYY 0 ![1, m, t] - piolaYY 0 ![-1, m, t] =
      2 * (oloidParamY m t * (oloidParamX m t ^ 2 + oloidParamZ m t ^ 2) *
        oloidNormalPlus m t 1) := by
  have hn1 : pZm t * pXt m t - pXm t * pZt m t = oloidNormalPlus m t 1 := by
    have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_div (Ioo_subset_Icc_self ht)).ne'
    have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_div ht
    have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
    have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
    rw [oloidNormalPlus_apply_one m ht]
    simp only [pZm, pXt, pXm, pZt]
    field_simp
    rw [hrt]
    ring
  simp only [piolaYY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hn1, oloidParamX_def, oloidParamY_def, oloidParamZ_def]
  simp only [pX, pY, pZ]
  ring

private lemma abs_pX_le {m t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : |pX m t| ≤ 7 / 2 := by
  have hc1_ge : 1 / 2 ≤ Real.cos t + 1 := by linarith [cos_ge_neg_half_div (Ioo_subset_Icc_self ht)]
  have hm1_abs : |m - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hdiv : |m / (Real.cos t + 1)| ≤ 2 := by
    rw [abs_div, abs_of_nonneg hm.1, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    linarith [hm.2]
  calc
    |pX m t| = |-1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t| := rfl
    _ ≤ |-1 / 2| + |m / (Real.cos t + 1)| + |(m - 1) * Real.cos t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = 1 / 2 + |m / (Real.cos t + 1)| + |m - 1| * |Real.cos t| := by rw [abs_mul]; norm_num
    _ ≤ 1 / 2 + 2 + 1 * 1 := by
        gcongr
        exact Real.abs_cos_le_one t
    _ = 7 / 2 := by norm_num

private lemma abs_pY_le {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (t : ℝ) : |pY m t| ≤ 1 := by
  have h1m_abs : |1 - m| ≤ 1 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
  rw [pY, abs_mul]
  exact (mul_le_mul h1m_abs (Real.abs_sin_le_one t) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma abs_pZ_fac {m t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |pZ m t| ≤ 2 * Real.sqrt (2 * Real.cos t + 1) := by
  have hc1_ge : 1 / 2 ≤ Real.cos t + 1 := by linarith [cos_ge_neg_half_div (Ioo_subset_Icc_self ht)]
  rw [pZ, abs_div, abs_mul, abs_of_nonneg hm.1,
    abs_of_nonneg (Real.sqrt_nonneg (2 * Real.cos t + 1)),
    abs_of_pos (show 0 < Real.cos t + 1 by linarith), div_le_iff₀ (by linarith)]
  nlinarith [hm.2, Real.sqrt_nonneg (2 * Real.cos t + 1)]

private lemma abs_pZ_le {m t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : |pZ m t| ≤ 4 := by
  have hsq_lt : Real.sqrt (2 * Real.cos t + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.cos_le_one t]⟩
  exact (abs_pZ_fac hm ht).trans (by linarith)

private lemma piolaXX_two_bound {s m t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |piolaXX 2 ![s, m, t]| ≤ 120 * Real.sqrt (2 * Real.cos t + 1) := by
  have hpX_le := abs_pX_le hm ht
  have hpY_le := abs_pY_le hm t
  have hpZ_le := abs_pZ_le hm ht
  have hpZ_fac := abs_pZ_fac hm ht
  have hsZ : |(s * pZ m t) ^ 2| ≤ 16 := by
    rw [abs_sq, mul_pow]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hpZ_bnd := abs_le.mp hpZ_le
    have hz2 : pZ m t ^ 2 ≤ 16 := by nlinarith [hpZ_bnd.1, hpZ_bnd.2]
    exact (mul_le_mul hs2 hz2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 16)
  have hy2 : |pY m t ^ 2| ≤ 1 := by
    have hpY_bnd := abs_le.mp hpY_le
    rw [abs_sq]; nlinarith [hpY_bnd.1, hpY_bnd.2]
  simp only [piolaXX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul,
    pYm, abs_neg]
  have h1 : |pX m t| * |pY m t ^ 2 + (s * pZ m t) ^ 2| ≤ (7 / 2) * (1 + 16) :=
    mul_le_mul hpX_le ((abs_add_le _ _).trans (add_le_add hy2 hsZ)) (abs_nonneg _) (by norm_num)
  have h2 : |Real.sin t| * |pZ m t| ≤ 1 * (2 * Real.sqrt (2 * Real.cos t + 1)) :=
    mul_le_mul (Real.abs_sin_le_one t) hpZ_fac (abs_nonneg _) zero_le_one
  have h3 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  exact h3.trans (by nlinarith [Real.sqrt_nonneg (2 * Real.cos t + 1)])

private lemma piolaYY_two_bound {s m t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |piolaYY 2 ![s, m, t]| ≤ 200 * Real.sqrt (2 * Real.cos t + 1) := by
  have hc1_ge : 1 / 2 ≤ Real.cos t + 1 := by linarith [cos_ge_neg_half_div (Ioo_subset_Icc_self ht)]
  have hpX_le := abs_pX_le hm ht
  have hpY_le := abs_pY_le hm t
  have hpZ_le := abs_pZ_le hm ht
  have hpZ_fac := abs_pZ_fac hm ht
  have hpXm_le : |pXm t| ≤ 3 := by
    have hdiv : |1 / (Real.cos t + 1)| ≤ 2 := by
      rw [abs_div, abs_one, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      linarith
    exact (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one t) hdiv) |>.trans (by norm_num)
  have hsZ : |(s * pZ m t) ^ 2| ≤ 16 := by
    rw [abs_sq, mul_pow]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hpZ_bnd := abs_le.mp hpZ_le
    have hz2 : pZ m t ^ 2 ≤ 16 := by nlinarith [hpZ_bnd.1, hpZ_bnd.2]
    exact (mul_le_mul hs2 hz2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 16)
  have hx2 : |pX m t ^ 2| ≤ 49 / 4 := by
    have hpX_bnd := abs_le.mp hpX_le
    rw [abs_sq]; nlinarith [hpX_bnd.1, hpX_bnd.2]
  simp only [piolaYY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul]
  have h1 : |pY m t| * |pX m t ^ 2 + (s * pZ m t) ^ 2| ≤ 1 * (49 / 4 + 16) :=
    mul_le_mul hpY_le ((abs_add_le _ _).trans (add_le_add hx2 hsZ)) (abs_nonneg _) zero_le_one
  have h2 : |pXm t| * |pZ m t| ≤ 3 * (2 * Real.sqrt (2 * Real.cos t + 1)) :=
    mul_le_mul hpXm_le hpZ_fac (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  exact h3.trans (by nlinarith [Real.sqrt_nonneg (2 * Real.cos t + 1)])

private noncomputable def surfIntegrandXX (m t : ℝ) : ℝ :=
  2 * inner ℝ (oloidDivFieldXX (oloidParamPlus m t)) (oloidNormalPlus m t)

private noncomputable def surfIntegrandYY (m t : ℝ) : ℝ :=
  2 * inner ℝ (oloidDivFieldYY (oloidParamPlus m t)) (oloidNormalPlus m t)

private lemma continuousOn_surfIntegrandXX :
    ContinuousOn (Function.uncurry surfIntegrandXX)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let expr : ℝ × ℝ → ℝ := fun p ↦
    Real.cos p.2 * ((3 * p.1 - 2) * Real.cos p.2 - 1) *
      (p.1 / (Real.cos p.2 + 1) + (p.1 - 1) * Real.cos p.2 - 1 / 2) *
      (p.1 ^ 2 * (2 * Real.cos p.2 + 1) / (Real.cos p.2 + 1) ^ 2 +
        (p.1 - 1) ^ 2 * Real.sin p.2 ^ 2) /
      (Real.cos (p.2 / 2) ^ 2 * Real.sqrt (2 * Real.cos p.2 + 1))
  have hcongr : Set.EqOn (Function.uncurry surfIntegrandXX) expr S := by
    intro p hp
    dsimp [expr, Function.uncurry, surfIntegrandXX]
    rw [inner_oloidDivFieldXX_oloidNormalPlus, oloidInertiaXX_integrand_eq p.1 hp.2]
  have hm : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have hch2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos (p.2 / 2) ^ 2) :=
    (Real.continuous_cos.comp (continuous_snd.div_const 2)).pow 2
  have hsq : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2 + 1)) :=
    Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
  have hc1_ne : ∀ p ∈ S, Real.cos p.2 + 1 ≠ 0 :=
    fun p hp ↦ (cos_add_one_pos_div (Ioo_subset_Icc_self hp.2)).ne'
  have hden_ne : ∀ p ∈ S,
      Real.cos (p.2 / 2) ^ 2 * Real.sqrt (2 * Real.cos p.2 + 1) ≠ 0 := by
    intro p hp
    have hch_ne : Real.cos (p.2 / 2) ^ 2 ≠ 0 := by
      have h2 := Real.cos_two_mul (p.2 / 2)
      rw [show 2 * (p.2 / 2) = p.2 by ring] at h2
      have hc1 := cos_add_one_pos_div (Ioo_subset_Icc_self hp.2)
      intro h0; rw [h0] at h2; linarith
    exact mul_ne_zero hch_ne (Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_div hp.2))
  have hcont : ContinuousOn expr S := by
    refine ContinuousOn.div ?_ (hch2.mul hsq).continuousOn hden_ne
    have hA : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2 * ((3 * p.1 - 2) * Real.cos p.2 - 1)) :=
      hc.mul (((continuous_const.mul hm).sub continuous_const).mul hc |>.sub continuous_const)
    have hB : ContinuousOn
        (fun p : ℝ × ℝ ↦ p.1 / (Real.cos p.2 + 1) + (p.1 - 1) * Real.cos p.2 - 1 / 2) S :=
      ((hm.continuousOn.div (hc.add continuous_const).continuousOn hc1_ne).add
        ((hm.sub continuous_const).mul hc).continuousOn).sub continuousOn_const
    have hC : ContinuousOn
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (2 * Real.cos p.2 + 1) / (Real.cos p.2 + 1) ^ 2 +
          (p.1 - 1) ^ 2 * Real.sin p.2 ^ 2) S :=
      (((hm.pow 2).mul ((continuous_const.mul hc).add continuous_const)).continuousOn.div
        ((hc.add continuous_const).pow 2).continuousOn
        (fun p hp ↦ pow_ne_zero 2 (hc1_ne p hp))).add
        (((hm.sub continuous_const).pow 2).mul (hs.pow 2)).continuousOn
    exact (hA.continuousOn.mul hB).mul hC
  exact hcont.congr hcongr

private lemma abs_surfIntegrandXX_le {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |surfIntegrandXX m t| ≤ 714 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
  have hm_icc : m ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hm
  have hc1_ge : 1 / 2 ≤ Real.cos t + 1 :=
    by linarith [cos_ge_neg_half_div (Ioo_subset_Icc_self ht)]
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_div ht
  have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) := Real.sqrt_pos.mpr h2c
  have hn0 : |oloidNormalPlus m t 0| ≤ 6 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
    rw [oloidNormalPlus_apply_zero m ht]
    have h2ch : 2 * Real.cos (t / 2) ^ 2 = Real.cos t + 1 := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      linarith
    rw [h2ch, abs_div, abs_mul, abs_mul, abs_of_pos (show 0 < Real.cos t + 1 by linarith),
      abs_of_pos hsq]
    have hm3 : |3 * m - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hnum1 : |(3 * m - 2) * Real.cos t - 1| ≤ 3 := by
      calc
        |(3 * m - 2) * Real.cos t - 1|
          ≤ |(3 * m - 2) * Real.cos t| + |1| := abs_sub _ _
        _ = |3 * m - 2| * |Real.cos t| + 1 := by rw [abs_mul, abs_one]
        _ ≤ 2 * 1 + 1 := by gcongr; exact Real.abs_cos_le_one t
        _ = 3 := by norm_num
    have hnum : |Real.cos t| * |(3 * m - 2) * Real.cos t - 1| ≤ 3 := by
      nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
    have hdiv : |Real.cos t| * |(3 * m - 2) * Real.cos t - 1| /
        ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) ≤
        3 / ((1 / 2) * Real.sqrt (2 * Real.cos t + 1)) :=
      div_le_div₀ (by positivity) hnum (mul_pos (by linarith) hsq)
        (mul_le_mul_of_nonneg_right hc1_ge hsq.le)
    exact hdiv.trans_eq (by ring)
  have hx : |oloidParamX m t| ≤ 7 / 2 := by
    rw [oloidParamX_def]; exact abs_pX_le hm_icc ht
  have hy : |oloidParamY m t| ≤ 1 := by
    rw [oloidParamY_def]; exact abs_pY_le hm_icc t
  have hz : |oloidParamZ m t| ≤ 4 := by
    rw [oloidParamZ_def]; exact abs_pZ_le hm_icc ht
  have hyz : |oloidParamY m t ^ 2 + oloidParamZ m t ^ 2| ≤ 17 := by
    have hy2 : oloidParamY m t ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    have hz2 : oloidParamZ m t ^ 2 ≤ 16 := by nlinarith [abs_le.mp hz]
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith
  dsimp only [surfIntegrandXX]
  rw [inner_oloidDivFieldXX_oloidNormalPlus, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
  have hprod : 2 * (|oloidParamX m t| * |oloidParamY m t ^ 2 + oloidParamZ m t ^ 2| *
      |oloidNormalPlus m t 0|) ≤ 2 * ((7 / 2) * 17 * (6 * (1 / Real.sqrt (2 * Real.cos t + 1)))) :=
    by gcongr
  exact hprod.trans_eq (by ring)

private lemma continuousOn_surfIntegrandYY :
    ContinuousOn (Function.uncurry surfIntegrandYY)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let expr : ℝ × ℝ → ℝ := fun p ↦
    2 * (1 - p.1) * Real.sin p.2 ^ 2 * ((2 - 3 * p.1) * Real.cos p.2 + 1) *
      ((p.1 - 1) ^ 2 * Real.cos p.2 ^ 2 - (p.1 - 1) * Real.cos p.2 +
        p.1 * (2 * p.1 + 1 / (Real.cos p.2 + 1) - 2) + 1 / 4) /
      ((Real.cos p.2 + 1) * Real.sqrt (2 * Real.cos p.2 + 1))
  have hcongr : Set.EqOn (Function.uncurry surfIntegrandYY) expr S := by
    intro p hp
    dsimp [expr, Function.uncurry, surfIntegrandYY]
    rw [inner_oloidDivFieldYY_oloidNormalPlus, oloidInertiaYY_integrand_eq p.1 hp.2]
  have hm : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have hsq : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2 + 1)) :=
    Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
  have hc1_ne : ∀ p ∈ S, Real.cos p.2 + 1 ≠ 0 :=
    fun p hp ↦ (cos_add_one_pos_div (Ioo_subset_Icc_self hp.2)).ne'
  have hden_ne : ∀ p ∈ S,
      (Real.cos p.2 + 1) * Real.sqrt (2 * Real.cos p.2 + 1) ≠ 0 := fun p hp ↦
    mul_ne_zero (hc1_ne p hp) (Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_div hp.2))
  have hcont : ContinuousOn expr S := by
    refine ContinuousOn.div ?_ ((hc.add continuous_const).mul hsq).continuousOn hden_ne
    have hA : Continuous (fun p : ℝ × ℝ ↦
        2 * (1 - p.1) * Real.sin p.2 ^ 2 * ((2 - 3 * p.1) * Real.cos p.2 + 1)) :=
      ((continuous_const.mul (continuous_const.sub hm)).mul (hs.pow 2)).mul
        (((continuous_const.sub (continuous_const.mul hm)).mul hc).add continuous_const)
    have hB : ContinuousOn (fun p : ℝ × ℝ ↦
        (p.1 - 1) ^ 2 * Real.cos p.2 ^ 2 - (p.1 - 1) * Real.cos p.2 +
          p.1 * (2 * p.1 + 1 / (Real.cos p.2 + 1) - 2) + 1 / 4) S :=
      (((((hm.sub continuous_const).pow 2).mul (hc.pow 2)).sub
        ((hm.sub continuous_const).mul hc)).continuousOn.add
        (hm.continuousOn.mul (((continuous_const.mul hm).continuousOn.add
          (continuousOn_const.div (hc.add continuous_const).continuousOn hc1_ne)).sub
            continuousOn_const))).add continuousOn_const
    exact hA.continuousOn.mul hB
  exact hcont.congr hcongr

private lemma abs_surfIntegrandYY_le {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |surfIntegrandYY m t| ≤ 339 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
  have hm_icc : m ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hm
  have hc1_ge : 1 / 2 ≤ Real.cos t + 1 :=
    by linarith [cos_ge_neg_half_div (Ioo_subset_Icc_self ht)]
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_div ht
  have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) := Real.sqrt_pos.mpr h2c
  have hn1 : |oloidNormalPlus m t 1| ≤ 6 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
    rw [oloidNormalPlus_apply_one m ht, abs_div, abs_mul, abs_mul,
      abs_of_pos (show 0 < Real.cos t + 1 by linarith), abs_of_pos hsq]
    have hm2 : |2 - 3 * m| ≤ 2 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hnum1 : |(2 - 3 * m) * Real.cos t + 1| ≤ 3 := by
      calc
        |(2 - 3 * m) * Real.cos t + 1|
          ≤ |(2 - 3 * m) * Real.cos t| + |1| := abs_add_le _ _
        _ = |2 - 3 * m| * |Real.cos t| + 1 := by rw [abs_mul, abs_one]
        _ ≤ 2 * 1 + 1 := by gcongr; exact Real.abs_cos_le_one t
        _ = 3 := by norm_num
    have hnum : |Real.sin t| * |(2 - 3 * m) * Real.cos t + 1| ≤ 3 := by
      nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
    have hdiv : |Real.sin t| * |(2 - 3 * m) * Real.cos t + 1| /
        ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) ≤
        3 / ((1 / 2) * Real.sqrt (2 * Real.cos t + 1)) :=
      div_le_div₀ (by positivity) hnum (mul_pos (by linarith) hsq)
        (mul_le_mul_of_nonneg_right hc1_ge hsq.le)
    exact hdiv.trans_eq (by ring)
  have hx : |oloidParamX m t| ≤ 7 / 2 := by
    rw [oloidParamX_def]; exact abs_pX_le hm_icc ht
  have hy : |oloidParamY m t| ≤ 1 := by
    rw [oloidParamY_def]; exact abs_pY_le hm_icc t
  have hz : |oloidParamZ m t| ≤ 4 := by
    rw [oloidParamZ_def]; exact abs_pZ_le hm_icc ht
  have hxz : |oloidParamX m t ^ 2 + oloidParamZ m t ^ 2| ≤ 113 / 4 := by
    have hx2 : oloidParamX m t ^ 2 ≤ 49 / 4 := by nlinarith [abs_le.mp hx]
    have hz2 : oloidParamZ m t ^ 2 ≤ 16 := by nlinarith [abs_le.mp hz]
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith
  dsimp only [surfIntegrandYY]
  rw [inner_oloidDivFieldYY_oloidNormalPlus, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
  have hprod : 2 * (|oloidParamY m t| * |oloidParamX m t ^ 2 + oloidParamZ m t ^ 2| *
      |oloidNormalPlus m t 1|) ≤ 2 * (1 * (113 / 4) * (6 * (1 / Real.sqrt (2 * Real.cos t + 1)))) :=
    by gcongr
  exact hprod.trans_eq (by ring)

theorem oloidDivFieldXX_reflectZ (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldXX (reflectZ p) = reflectZ (oloidDivFieldXX p) := by
  ext i
  fin_cases i
  · change oloidDivFieldXX (reflectZ p) 0 = reflectZ (oloidDivFieldXX p) 0
    simp
  · change oloidDivFieldXX (reflectZ p) 1 = reflectZ (oloidDivFieldXX p) 1
    simp
  · change oloidDivFieldXX (reflectZ p) 2 = reflectZ (oloidDivFieldXX p) 2
    simp

theorem oloidDivFieldYY_reflectZ (p : EuclideanSpace ℝ (Fin 3)) :
    oloidDivFieldYY (reflectZ p) = reflectZ (oloidDivFieldYY p) := by
  ext i
  fin_cases i
  · change oloidDivFieldYY (reflectZ p) 0 = reflectZ (oloidDivFieldYY p) 0
    simp
  · change oloidDivFieldYY (reflectZ p) 1 = reflectZ (oloidDivFieldYY p) 1
    simp
  · change oloidDivFieldYY (reflectZ p) 2 = reflectZ (oloidDivFieldYY p) 2
    simp

private lemma integrableOn_surfIntegrandXX :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        2 * inner ℝ (oloidDivFieldXX (oloidParamPlus q.1 q.2)) (oloidNormalPlus q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :=
  integrableOn_oloidProd_of_bound
    (continuousOn_surfIntegrandXX.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun _ hm _ ht ↦ abs_surfIntegrandXX_le hm ht)

private lemma integrableOn_surfIntegrandYY :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        2 * inner ℝ (oloidDivFieldYY (oloidParamPlus q.1 q.2)) (oloidNormalPlus q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :=
  integrableOn_oloidProd_of_bound
    (continuousOn_surfIntegrandYY.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun _ hm _ ht ↦ abs_surfIntegrandYY_le hm ht)

/-- Intrinsic 2D Hausdorff boundary surface integral identity (`\eqref{eq:intixx}`) reducing
$\oiint_{\partial V} F_{xx} \cdot \mathrm{d}\vec{S}$ to the 2D parametric double integral. -/
theorem boundary_integral_xx_eq_surface_double_integral :
    (∫ p in frontier unitOloid,
        inner ℝ (oloidDivFieldXX p) (oloidOutwardNormal p) ∂μHE[2]) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * inner ℝ (oloidDivFieldXX (oloidParamPlus m t)) (oloidNormalPlus m t) :=
  integral_frontier_unitOloid_eq_iterated oloidDivFieldXX_reflectZ
    integrableOn_surfIntegrandXX

/-- Divergence-theorem reduction of $I_{xx}$ (`unitOloidInertia 0 0`) to the 2D parametric
surface integral over $(m, t) \in [0, 1] \times [-2\pi/3, 2\pi/3]$ (`\eqref{eq:intixx}`). -/
theorem unitOloidInertia_xx_eq_surface_double_integral :
    unitOloidInertia 0 0 =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * inner ℝ (oloidDivFieldXX (oloidParamPlus m t)) (oloidNormalPlus m t) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 ^ 2 + p 2 ^ 2) :=
    ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2)
  rw [unitOloidInertia_xx_eq_integral]
  refine piola_divergence_limit (f := piolaXX) (G := surfIntegrandXX) (C_G := 714) (C_2 := 120)
    hcont (fun _ ht i ↦ differentiableAt_piolaXX i ht)
    (fun _ ht ↦ (sum_fderiv_piolaXX_eq ht).trans (by
      simp only [oloidSolidParam_apply_one, oloidSolidParam_apply_two, oloidZRadius_apply,
        pY, pZ]))
    (fun m t ht ↦ by
      dsimp only [surfIntegrandXX]
      rw [inner_oloidDivFieldXX_oloidNormalPlus]
      exact piolaXX_zero_face_eq m ht)
    (fun s t ↦ by simp [piolaXX, pZ])
    (fun s t ↦ by simp [piolaXX, pYt])
    (fun s hs m hm t ht ↦ piolaXX_two_bound hs hm ht)
    continuousOn_surfIntegrandXX (fun m hm t ht ↦ abs_surfIntegrandXX_le hm ht)

/-- Divergence-theorem identity equating $I_{xx}$ (`unitOloidInertia 0 0`) to the intrinsic
2D Hausdorff boundary surface integral over `frontier unitOloid` (`\eqref{eq:intixx}`). -/
theorem unitOloidInertia_xx_eq_boundary_integral :
    unitOloidInertia 0 0 =
      ∫ p in frontier unitOloid,
        inner ℝ (oloidDivFieldXX p) (oloidOutwardNormal p) ∂μHE[2] := by
  rw [unitOloidInertia_xx_eq_surface_double_integral,
    boundary_integral_xx_eq_surface_double_integral]

/-- Fubini-swapped divergence-theorem surface double integral for $I_{xx}$ in the order
$\int_{-2\pi/3}^{2\pi/3} \int_0^1 \mathrm{d}m\,\mathrm{d}t$. -/
theorem unitOloidInertia_xx_eq_surface_double_integral_t_m :
    unitOloidInertia 0 0 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1,
        2 * inner ℝ (oloidDivFieldXX (oloidParamPlus m t)) (oloidNormalPlus m t) := by
  rw [unitOloidInertia_xx_eq_surface_double_integral]
  exact swap_double_integral_oloid
    (continuousOn_surfIntegrandXX.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun m hm t ht ↦ abs_surfIntegrandXX_le hm ht)

private lemma integral_congr_oloid_Ioo {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), f t = g t) :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), f t =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), g t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂volume, t ≠ -2 * Real.pi / 3 ∧ t ≠ 2 * Real.pi / 3 :=
    (Measure.ae_ne volume (-2 * Real.pi / 3)).and (Measure.ae_ne volume (2 * Real.pi / 3))
  filter_upwards [hae] with t ⟨hne1, hne2⟩ ht
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  exact h t ⟨lt_of_le_of_ne ht.1.le (Ne.symm hne1), lt_of_le_of_ne ht.2 hne2⟩

/-- Explicit parametric formula (`\eqref{eq:finaleqxx}`) for $I_{xx}$ derived directly via the
divergence theorem. -/
theorem unitOloidInertia_xx_eq_finaleqxx :
    unitOloidInertia 0 0 =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        Real.cos t * ((3 * m - 2) * Real.cos t - 1) *
          (m / (Real.cos t + 1) + (m - 1) * Real.cos t - 1 / 2) *
          (m ^ 2 * (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 +
            (m - 1) ^ 2 * Real.sin t ^ 2) /
          (Real.cos (t / 2) ^ 2 * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [unitOloidInertia_xx_eq_surface_double_integral]
  refine intervalIntegral.integral_congr fun m _ ↦ integral_congr_oloid_Ioo fun t ht ↦ ?_
  rw [inner_oloidDivFieldXX_oloidNormalPlus]
  exact oloidInertiaXX_integrand_eq m ht

/-- Reduction of $I_{xx}$ (`unitOloidInertia 0 0`) to the 1D trigonometric integral in Eq. (121)
via the divergence theorem, Fubini interchange, and polynomial $m$-integration. -/
theorem unitOloidInertia_xx_eq_trig_integral_via_divergence :
    unitOloidInertia 0 0 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        -(Real.cos t ^ 2 *
          (-2510 * Real.cos t + 547 * Real.cos (2 * t) + 1129 * Real.cos (3 * t) +
            648 * Real.cos (4 * t) + 181 * Real.cos (5 * t) + 21 * Real.cos (6 * t) - 1744)) /
          (15360 * Real.cos (t / 2) ^ 8 * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [unitOloidInertia_xx_eq_surface_double_integral_t_m]
  refine integral_congr_oloid_Ioo fun t ht ↦ ?_
  simp_rw [inner_oloidDivFieldXX_oloidNormalPlus]
  exact integral_oloidInertiaXX_m ht

/-- Intrinsic 2D Hausdorff boundary surface integral identity (`\eqref{eq:intiyy}`) reducing
$\oiint_{\partial V} F_{yy} \cdot \mathrm{d}\vec{S}$ to the 2D parametric double integral. -/
theorem boundary_integral_yy_eq_surface_double_integral :
    (∫ p in frontier unitOloid,
        inner ℝ (oloidDivFieldYY p) (oloidOutwardNormal p) ∂μHE[2]) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * inner ℝ (oloidDivFieldYY (oloidParamPlus m t)) (oloidNormalPlus m t) :=
  integral_frontier_unitOloid_eq_iterated oloidDivFieldYY_reflectZ
    integrableOn_surfIntegrandYY

/-- Divergence-theorem reduction of $I_{yy}$ (`unitOloidInertia 1 1`) to the 2D parametric
surface integral over $(m, t) \in [0, 1] \times [-2\pi/3, 2\pi/3]$ (`\eqref{eq:intiyy}`). -/
theorem unitOloidInertia_yy_eq_surface_double_integral :
    unitOloidInertia 1 1 =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * inner ℝ (oloidDivFieldYY (oloidParamPlus m t)) (oloidNormalPlus m t) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 2 ^ 2) :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2)
  rw [unitOloidInertia_yy_eq_integral]
  refine piola_divergence_limit (f := piolaYY) (G := surfIntegrandYY) (C_G := 339) (C_2 := 200)
    hcont (fun _ ht i ↦ differentiableAt_piolaYY i ht)
    (fun _ ht ↦ (sum_fderiv_piolaYY_eq ht).trans (by
      simp only [oloidSolidParam_apply_zero, oloidSolidParam_apply_two, oloidZRadius_apply,
        pX, pZ]))
    (fun m t ht ↦ by
      dsimp only [surfIntegrandYY]
      rw [inner_oloidDivFieldYY_oloidNormalPlus]
      exact piolaYY_zero_face_eq m ht)
    (fun s t ↦ by simp [piolaYY, pZ])
    (fun s t ↦ by simp [piolaYY, pY])
    (fun s hs m hm t ht ↦ piolaYY_two_bound hs hm ht)
    continuousOn_surfIntegrandYY (fun m hm t ht ↦ abs_surfIntegrandYY_le hm ht)

/-- Divergence-theorem identity equating $I_{yy}$ (`unitOloidInertia 1 1`) to the intrinsic
2D Hausdorff boundary surface integral over `frontier unitOloid` (`\eqref{eq:intiyy}`). -/
theorem unitOloidInertia_yy_eq_boundary_integral :
    unitOloidInertia 1 1 =
      ∫ p in frontier unitOloid,
        inner ℝ (oloidDivFieldYY p) (oloidOutwardNormal p) ∂μHE[2] := by
  rw [unitOloidInertia_yy_eq_surface_double_integral,
    boundary_integral_yy_eq_surface_double_integral]

/-- Fubini-swapped divergence-theorem surface double integral for $I_{yy}$ in the order
$\int_{-2\pi/3}^{2\pi/3} \int_0^1 \mathrm{d}m\,\mathrm{d}t$. -/
theorem unitOloidInertia_yy_eq_surface_double_integral_t_m :
    unitOloidInertia 1 1 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1,
        2 * inner ℝ (oloidDivFieldYY (oloidParamPlus m t)) (oloidNormalPlus m t) := by
  rw [unitOloidInertia_yy_eq_surface_double_integral]
  exact swap_double_integral_oloid
    (continuousOn_surfIntegrandYY.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun m hm t ht ↦ abs_surfIntegrandYY_le hm ht)

/-- Explicit parametric formula (`\eqref{eq:finaleqyy}`) for $I_{yy}$ derived directly via the
divergence theorem. -/
theorem unitOloidInertia_yy_eq_finaleqyy :
    unitOloidInertia 1 1 =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * (1 - m) * Real.sin t ^ 2 * ((2 - 3 * m) * Real.cos t + 1) *
          ((m - 1) ^ 2 * Real.cos t ^ 2 - (m - 1) * Real.cos t +
            m * (2 * m + 1 / (Real.cos t + 1) - 2) + 1 / 4) /
          ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [unitOloidInertia_yy_eq_surface_double_integral]
  refine intervalIntegral.integral_congr fun m _ ↦ integral_congr_oloid_Ioo fun t ht ↦ ?_
  rw [inner_oloidDivFieldYY_oloidNormalPlus]
  exact oloidInertiaYY_integrand_eq m ht

/-- Reduction of $I_{yy}$ (`unitOloidInertia 1 1`) to the 1D trigonometric integral in Eq. (122)
via the divergence theorem, Fubini interchange, and polynomial $m$-integration. -/
theorem unitOloidInertia_yy_eq_trig_integral_via_divergence :
    unitOloidInertia 1 1 =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        (542 * Real.cos t + 322 * Real.cos (2 * t) + 122 * Real.cos (3 * t) +
          21 * Real.cos (4 * t) + 361) * Real.tan (t / 2) ^ 2 /
          (240 * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [unitOloidInertia_yy_eq_surface_double_integral_t_m]
  refine integral_congr_oloid_Ioo fun t ht ↦ ?_
  simp_rw [inner_oloidDivFieldYY_oloidNormalPlus]
  exact integral_oloidInertiaYY_m ht

end Papers.arxiv_2603_15145
