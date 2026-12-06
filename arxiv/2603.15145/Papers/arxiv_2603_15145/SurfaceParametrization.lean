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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_15145.Geometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Surface and Moments-of-Inertia Reduction of the Unit Oloid

This module formalizes the ruled surface parametrization $P(m, t)$ of the unit oloid, its
`ℝ² → ℝ³` sheet charts `oloidChartPlus` and `oloidChartMinus`, its tangent vectors
$\partial P/\partial m$ and $\partial P/\partial t$, their cross product normal vector via
`InnerProductGeometry.cross3` and `ParametricSurface.normalCross`, and the surface integrands and
$m$-integrated trigonometric integrands for the principal moments of inertia $I_{xx}$ and $I_{yy}$.

## Main declarations

* `Papers.arxiv_2603_15145.oloidParamX`, `Papers.arxiv_2603_15145.oloidParamY`,
  `Papers.arxiv_2603_15145.oloidParamZ`, `Papers.arxiv_2603_15145.oloidParamPlus`,
  `Papers.arxiv_2603_15145.oloidParamMinus`: the ruled surface parametrization of the upper
  and lower shells of the unit oloid for $m \in [0, 1]$ and $t \in [-2\pi/3, 2\pi/3]$.
* `Papers.arxiv_2603_15145.oloidParamOpenRect`, `Papers.arxiv_2603_15145.oloidChartPlus`,
  `Papers.arxiv_2603_15145.oloidChartMinus`,
  `Papers.arxiv_2603_15145.normalCross_oloidChartPlus`:
  $\mathbb{R}^2 \to \mathbb{R}^3$ charts and bridge to `ParametricSurface.normalCross`.
* `Papers.arxiv_2603_15145.oloidParamPlus_mem_convexHull`,
  `Papers.arxiv_2603_15145.oloidParamMinus_mem_convexHull`,
  `Papers.arxiv_2603_15145.oloidParamPlus_mem_unitOloid_of_endpoints`,
  `Papers.arxiv_2603_15145.oloidParamMinus_mem_unitOloid_of_endpoints`: membership of the
  ruled surface in the convex hull of the two perpendicular unit circles.
* `Papers.arxiv_2603_15145.oloidDerivM`, `Papers.arxiv_2603_15145.oloidDerivT`,
  `Papers.arxiv_2603_15145.oloidNormalPlus`: partial derivatives and cross product normal on the
  upper shell via `InnerProductGeometry.cross3`.
* `Papers.arxiv_2603_15145.integral_oloidInertiaXX_m`,
  `Papers.arxiv_2603_15145.integral_oloidInertiaYY_m`: polynomial integration in $m \in [0, 1]$
  yielding the trigonometric integrands for $I_{xx}$ and $I_{yy}$.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\eqref{eq:para}`, lines 35--49): `oloidParamPlus`, `oloidParamMinus`, boundary
    circle equations, linear ruling, and convex-hull membership.
  - Section 1 (`\eqref{eq:cross}`, lines 91--110): `oloidDerivM`, `oloidDerivT`,
    `hasDerivAt_oloidParamPlus_m`, `hasDerivAt_oloidParamPlus_t`, coordinate formulas for
    `oloidNormalPlus`, and `ParametricSurface.normalCross` identification.
  - Section 1 (`\eqref{eq:finaleqxx}`, `\eqref{eq:finaleqyy}`, lines 111--124):
    `oloidInertiaXX_integrand_eq`, `oloidInertiaYY_integrand_eq`, `integral_oloidInertiaXX_m`,
    and `integral_oloidInertiaYY_m`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory Set Topology

/-! ### Ruled surface parametrization of the unit oloid -/

/-- The $x$-coordinate $x(m, t) = -\frac{1}{2} + \frac{m}{\cos t + 1} + (m - 1)\cos t$ of the
parametric unit oloid surface. -/
noncomputable def oloidParamX (m t : ℝ) : ℝ :=
  -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t

/-- The $y$-coordinate $y(m, t) = (1 - m)\sin t$ of the parametric unit oloid surface. -/
noncomputable def oloidParamY (m t : ℝ) : ℝ :=
  (1 - m) * Real.sin t

/-- The upper-shell $z$-coordinate $z(m, t) = \frac{m\sqrt{2\cos t + 1}}{\cos t + 1}$ of the
parametric unit oloid surface. -/
noncomputable def oloidParamZ (m t : ℝ) : ℝ :=
  m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)

/-- Upper shell $P_+(m, t)$ of the ruled parametric surface of the unit oloid. -/
noncomputable def oloidParamPlus (m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (oloidParamX m t) (oloidParamY m t) (oloidParamZ m t)

/-- Lower shell $P_-(m, t)$ of the ruled parametric surface of the unit oloid. -/
noncomputable def oloidParamMinus (m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (oloidParamX m t) (oloidParamY m t) (-oloidParamZ m t)

theorem oloidParamX_def (m t : ℝ) :
    oloidParamX m t = -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t := by
  unfold oloidParamX; rfl

theorem oloidParamY_def (m t : ℝ) :
    oloidParamY m t = (1 - m) * Real.sin t := by
  unfold oloidParamY; rfl

theorem oloidParamZ_def (m t : ℝ) :
    oloidParamZ m t = m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) := by
  unfold oloidParamZ; rfl

theorem oloidParamPlus_def (m t : ℝ) :
    oloidParamPlus m t = mkVec3 (oloidParamX m t) (oloidParamY m t) (oloidParamZ m t) := by
  unfold oloidParamPlus; rfl

theorem oloidParamMinus_def (m t : ℝ) :
    oloidParamMinus m t = mkVec3 (oloidParamX m t) (oloidParamY m t) (-oloidParamZ m t) := by
  unfold oloidParamMinus; rfl

@[simp]
theorem oloidParamPlus_apply_zero (m t : ℝ) : oloidParamPlus m t 0 = oloidParamX m t := by
  simp [oloidParamPlus]

@[simp]
theorem oloidParamPlus_apply_one (m t : ℝ) : oloidParamPlus m t 1 = oloidParamY m t := by
  simp [oloidParamPlus]

@[simp]
theorem oloidParamPlus_apply_two (m t : ℝ) : oloidParamPlus m t 2 = oloidParamZ m t := by
  simp [oloidParamPlus]

@[simp]
theorem oloidParamMinus_apply_zero (m t : ℝ) : oloidParamMinus m t 0 = oloidParamX m t := by
  simp [oloidParamMinus]

@[simp]
theorem oloidParamMinus_apply_one (m t : ℝ) : oloidParamMinus m t 1 = oloidParamY m t := by
  simp [oloidParamMinus]

@[simp]
theorem oloidParamMinus_apply_two (m t : ℝ) : oloidParamMinus m t 2 = -oloidParamZ m t := by
  simp [oloidParamMinus]

/-! ### Trigonometric bounds on $[-2\pi/3, 2\pi/3]$ -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma cos_ge_neg_half_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 ≤ Real.cos t := by
  rw [← cos_two_pi_div_three]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2
  · rw [← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma cos_add_one_pos_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos t + 1 := by
  linarith [cos_ge_neg_half_of_mem_Icc ht]

private lemma two_cos_add_one_nonneg_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 ≤ 2 * Real.cos t + 1 := by
  linarith [cos_ge_neg_half_of_mem_Icc ht]

private lemma cos_gt_neg_half_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 < Real.cos t := by
  rw [← cos_two_pi_div_three]
  have hpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi0 : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.strictAntiOn_cos ⟨ht0, ht.2.le.trans hpi⟩ ⟨hpi0, hpi⟩ ht.2
  · rw [← Real.cos_neg t]
    exact Real.strictAntiOn_cos ⟨neg_nonneg.mpr ht0, by linarith [ht.1, Real.pi_pos]⟩
      ⟨hpi0, hpi⟩ (by linarith [ht.1])

private lemma two_cos_add_one_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < 2 * Real.cos t + 1 := by
  linarith [cos_gt_neg_half_of_mem_Ioo ht]

private lemma cos_half_ge_half_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    1 / 2 ≤ Real.cos (t / 2) := by
  rw [← Real.cos_pi_div_three]
  rcases le_total 0 (t / 2) with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) (by linarith [ht.2])
  · rw [← Real.cos_neg (t / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma cos_half_pos_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos (t / 2) := by
  linarith [cos_half_ge_half_of_mem_Icc ht]

private lemma cos_add_one_eq_two_mul_cos_half_sq (t : ℝ) :
    Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 := by
  have h : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
  rw [h, Real.cos_two_mul]
  ring

/-! ### Boundary circles, linear ruling, and membership in the unit oloid -/

theorem oloidParamPlus_zero_circle₁_eq (t : ℝ) :
    ((oloidParamPlus 0 t) 0 + 1 / 2) ^ 2 + (oloidParamPlus 0 t) 1 ^ 2 = 1 ∧
      (oloidParamPlus 0 t) 2 = 0 := by
  simp only [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
    oloidParamX, oloidParamY, oloidParamZ, zero_div, add_zero, zero_sub, neg_one_mul, sub_zero,
    one_mul, zero_mul, and_true]
  calc
    (-1 / 2 + -Real.cos t + 1 / 2) ^ 2 + Real.sin t ^ 2
      = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq t

theorem oloidParamMinus_zero_circle₁_eq (t : ℝ) :
    ((oloidParamMinus 0 t) 0 + 1 / 2) ^ 2 + (oloidParamMinus 0 t) 1 ^ 2 = 1 ∧
      (oloidParamMinus 0 t) 2 = 0 := by
  have h := oloidParamPlus_zero_circle₁_eq t
  simp only [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
    oloidParamMinus_apply_zero, oloidParamMinus_apply_one, oloidParamMinus_apply_two,
    neg_eq_zero] at h ⊢
  exact h

theorem oloidParamPlus_one_circle₂_eq {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    ((oloidParamPlus 1 t) 0 - 1 / 2) ^ 2 + (oloidParamPlus 1 t) 2 ^ 2 = 1 ∧
      (oloidParamPlus 1 t) 1 = 0 := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht).ne'
  have h2c : 0 ≤ 2 * Real.cos t + 1 := two_cos_add_one_nonneg_of_mem_Icc ht
  simp only [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
    oloidParamX, oloidParamY, oloidParamZ, sub_self, zero_mul, one_mul, and_true]
  have hx : -1 / 2 + 1 / (Real.cos t + 1) + 0 - 1 / 2 = -Real.cos t / (Real.cos t + 1) := by
    field_simp
    ring
  rw [hx, div_pow, div_pow, Real.sq_sqrt h2c, ← add_div]
  have hnum : (-Real.cos t) ^ 2 + (2 * Real.cos t + 1) = (Real.cos t + 1) ^ 2 := by ring
  rw [hnum, div_self (pow_ne_zero 2 hc1)]

theorem oloidParamMinus_one_circle₂_eq {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    ((oloidParamMinus 1 t) 0 - 1 / 2) ^ 2 + (oloidParamMinus 1 t) 2 ^ 2 = 1 ∧
      (oloidParamMinus 1 t) 1 = 0 := by
  have h := oloidParamPlus_one_circle₂_eq ht
  simp only [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
    oloidParamMinus_apply_zero, oloidParamMinus_apply_one, oloidParamMinus_apply_two,
    neg_sq] at h ⊢
  exact h

theorem oloidParamPlus_eq_line (m t : ℝ) :
    oloidParamPlus m t = (1 - m) • oloidParamPlus 0 t + m • oloidParamPlus 1 t := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
      oloidParamX, oloidParamY, oloidParamZ] <;> ring

theorem oloidParamMinus_eq_line (m t : ℝ) :
    oloidParamMinus m t = (1 - m) • oloidParamMinus 0 t + m • oloidParamMinus 1 t := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, oloidParamMinus_apply_zero, oloidParamMinus_apply_one,
      oloidParamMinus_apply_two, oloidParamX, oloidParamY, oloidParamZ] <;> ring

theorem oloidParamPlus_mem_convexHull {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamPlus m t ∈
      convexHull ℝ
        ({p : EuclideanSpace ℝ (Fin 3) | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} ∪
          {p : EuclideanSpace ℝ (Fin 3) | (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0}) := by
  rw [oloidParamPlus_eq_line]
  refine (convex_convexHull ℝ _) ?_ ?_ (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)
  · exact subset_convexHull ℝ _ (Or.inl (oloidParamPlus_zero_circle₁_eq t))
  · exact subset_convexHull ℝ _ (Or.inr (oloidParamPlus_one_circle₂_eq ht))

theorem oloidParamMinus_mem_convexHull {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamMinus m t ∈
      convexHull ℝ
        ({p : EuclideanSpace ℝ (Fin 3) | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} ∪
          {p : EuclideanSpace ℝ (Fin 3) | (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0}) := by
  rw [oloidParamMinus_eq_line]
  refine (convex_convexHull ℝ _) ?_ ?_ (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)
  · exact subset_convexHull ℝ _ (Or.inl (oloidParamMinus_zero_circle₁_eq t))
  · exact subset_convexHull ℝ _ (Or.inr (oloidParamMinus_one_circle₂_eq ht))

theorem oloidParamPlus_mem_unitOloid_of_endpoints {m t : ℝ} (hm : m ∈ Icc 0 1)
    (h0 : oloidParamPlus 0 t ∈ circle₁) (h1 : oloidParamPlus 1 t ∈ circle₂) :
    oloidParamPlus m t ∈ unitOloid := by
  rw [oloidParamPlus_eq_line]
  exact convex_unitOloid (circle₁_subset_unitOloid h0) (circle₂_subset_unitOloid h1)
    (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)

theorem oloidParamMinus_mem_unitOloid_of_endpoints {m t : ℝ} (hm : m ∈ Icc 0 1)
    (h0 : oloidParamMinus 0 t ∈ circle₁) (h1 : oloidParamMinus 1 t ∈ circle₂) :
    oloidParamMinus m t ∈ unitOloid := by
  rw [oloidParamMinus_eq_line]
  exact convex_unitOloid (circle₁_subset_unitOloid h0) (circle₂_subset_unitOloid h1)
    (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)

theorem oloidParamPlus_mem_unitOloid {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamPlus m t ∈ unitOloid := by
  refine oloidParamPlus_mem_unitOloid_of_endpoints hm ?_ ?_
  · rw [mem_circle₁_iff]; exact oloidParamPlus_zero_circle₁_eq t
  · rw [mem_circle₂_iff]; exact oloidParamPlus_one_circle₂_eq ht

theorem oloidParamMinus_mem_unitOloid {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamMinus m t ∈ unitOloid := by
  refine oloidParamMinus_mem_unitOloid_of_endpoints hm ?_ ?_
  · rw [mem_circle₁_iff]; exact oloidParamMinus_zero_circle₁_eq t
  · rw [mem_circle₂_iff]; exact oloidParamMinus_one_circle₂_eq ht

/-! ### Surface tangent vectors and normal vector -/

/-- Partial derivative $\partial P_+ / \partial m$ along the rulings of the upper shell. -/
noncomputable def oloidDerivM (_m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (Real.cos t + 1 / (Real.cos t + 1)) (-Real.sin t)
    (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1))

/-- Partial derivative $\partial P_+ / \partial t$ along the generating circles on the upper
shell. -/
noncomputable def oloidDerivT (m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (Real.sin t * (m * (1 / (Real.cos t + 1) ^ 2 - 1) + 1))
    ((1 - m) * Real.cos t)
    (m * Real.sin t * Real.cos t / ((Real.cos t + 1) ^ 2 * Real.sqrt (2 * Real.cos t + 1)))

/-- Normal vector field $\frac{\partial P_+}{\partial m} \times \frac{\partial P_+}{\partial t}$ on
the upper shell of the unit oloid, using `InnerProductGeometry.cross3`. -/
noncomputable def oloidNormalPlus (m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  InnerProductGeometry.cross3 (oloidDerivM m t) (oloidDerivT m t)

theorem oloidDerivM_def (m t : ℝ) :
    oloidDerivM m t = mkVec3 (Real.cos t + 1 / (Real.cos t + 1)) (-Real.sin t)
      (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)) := by
  unfold oloidDerivM; rfl

theorem oloidDerivT_def (m t : ℝ) :
    oloidDerivT m t = mkVec3 (Real.sin t * (m * (1 / (Real.cos t + 1) ^ 2 - 1) + 1))
      ((1 - m) * Real.cos t)
      (m * Real.sin t * Real.cos t /
        ((Real.cos t + 1) ^ 2 * Real.sqrt (2 * Real.cos t + 1))) := by
  unfold oloidDerivT; rfl

theorem oloidNormalPlus_def (m t : ℝ) :
    oloidNormalPlus m t = InnerProductGeometry.cross3 (oloidDerivM m t) (oloidDerivT m t) := by
  unfold oloidNormalPlus; rfl

private lemma hasDerivAt_mkVec3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ mkVec3 (f₀ s) (f₁ s) (f₂ s)) (mkVec3 f₀' f₁' f₂') t := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![f₀', f₁', f₂'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

theorem hasDerivAt_oloidParamPlus_m (m t : ℝ) :
    HasDerivAt (fun s ↦ oloidParamPlus s t) (oloidDerivM m t) m := by
  refine hasDerivAt_mkVec3 ?_ ?_ ?_
  · have h1 : HasDerivAt (fun s ↦ s * (1 / (Real.cos t + 1))) (1 * (1 / (Real.cos t + 1))) m :=
      (hasDerivAt_id m).mul_const (1 / (Real.cos t + 1))
    have h2 : HasDerivAt (fun s ↦ -1 / 2 + s * (1 / (Real.cos t + 1)))
        (1 * (1 / (Real.cos t + 1))) m :=
      (hasDerivAt_const_add_iff (-1 / 2)).mpr h1
    have h3 : HasDerivAt (fun s ↦ (s - 1) * Real.cos t) (1 * Real.cos t) m :=
      ((hasDerivAt_id m).sub_const 1).mul_const (Real.cos t)
    convert h2.add h3 using 1
    · ext s; simp [oloidParamX, div_eq_mul_inv]
    · ring
  · have h1 : HasDerivAt (fun s ↦ (1 - s) * Real.sin t) (-1 * Real.sin t) m :=
      ((hasDerivAt_id m).const_sub 1).mul_const (Real.sin t)
    simpa [oloidParamY] using h1
  · have h1 : HasDerivAt (fun s ↦ s * (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)))
        (1 * (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1))) m :=
      (hasDerivAt_id m).mul_const _
    convert h1 using 1
    · ext s; simp [oloidParamZ]; ring
    · ring

theorem hasDerivAt_oloidParamPlus_t (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt (fun s ↦ oloidParamPlus m s) (oloidDerivT m t) t := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 2 * Real.cos t + 1 ≠ 0 := (two_cos_add_one_pos_of_mem_Ioo ht).ne'
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  have hdcos : HasDerivAt (fun s ↦ Real.cos s + 1) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).add_const 1
  refine hasDerivAt_mkVec3 ?_ ?_ ?_
  · have hinv : HasDerivAt (fun s ↦ (Real.cos s + 1)⁻¹) (-(-Real.sin t) / (Real.cos t + 1) ^ 2) t :=
      hdcos.inv hc1
    have hx1 : HasDerivAt (fun s ↦ -1 / 2 + m * (Real.cos s + 1)⁻¹)
        (m * (-(-Real.sin t) / (Real.cos t + 1) ^ 2)) t :=
      (hasDerivAt_const_add_iff (-1 / 2)).mpr (hinv.const_mul m)
    have hx2 : HasDerivAt (fun s ↦ (m - 1) * Real.cos s) ((m - 1) * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (m - 1)
    convert hx1.add hx2 using 1
    · ext s; simp [oloidParamX, div_eq_mul_inv]
    · field_simp
      ring
  · exact (Real.hasDerivAt_sin t).const_mul (1 - m)
  · have hd2 : HasDerivAt (fun s ↦ 2 * Real.cos s + 1) (2 * -Real.sin t) t :=
      ((Real.hasDerivAt_cos t).const_mul 2).add_const 1
    have hdsq : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.cos s + 1))
        ((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1))) t :=
      HasDerivAt.sqrt hd2 h2c
    have hq : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.cos s + 1) / (Real.cos s + 1))
        (((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1)) * (Real.cos t + 1) -
          Real.sqrt (2 * Real.cos t + 1) * (-Real.sin t)) / (Real.cos t + 1) ^ 2) t :=
      hdsq.div hdcos hc1
    convert hq.const_mul m using 1
    · ext s; simp [oloidParamZ]; ring
    · have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 :=
        Real.sq_sqrt (two_cos_add_one_pos_of_mem_Ioo ht).le
      field_simp
      simp only [mul_comm (Real.cos t) 2, hrt]
      ring

theorem oloidNormalPlus_apply_zero (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidNormalPlus m t 0 =
      Real.cos t * ((3 * m - 2) * Real.cos t - 1) /
        (2 * Real.cos (t / 2) ^ 2 * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 ≤ 2 * Real.cos t + 1 := (two_cos_add_one_pos_of_mem_Ioo ht).le
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
  have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  rw [← cos_add_one_eq_two_mul_cos_half_sq]
  change (InnerProductGeometry.cross3 (oloidDerivM m t) (oloidDerivT m t)).ofLp 0 = _
  rw [InnerProductGeometry.cross3_apply_zero]
  change oloidDerivM m t 1 * oloidDerivT m t 2 - oloidDerivM m t 2 * oloidDerivT m t 1 = _
  simp only [oloidDerivM, oloidDerivT, mkVec3_apply_one, mkVec3_apply_two]
  field_simp
  simp only [mul_comm (Real.cos t) 2, hrt, hsin]
  ring

theorem oloidNormalPlus_apply_one (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidNormalPlus m t 1 =
      Real.sin t * ((2 - 3 * m) * Real.cos t + 1) /
        ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 ≤ 2 * Real.cos t + 1 := (two_cos_add_one_pos_of_mem_Ioo ht).le
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
  change (InnerProductGeometry.cross3 (oloidDerivM m t) (oloidDerivT m t)).ofLp 1 = _
  rw [InnerProductGeometry.cross3_apply_one]
  change oloidDerivM m t 2 * oloidDerivT m t 0 - oloidDerivM m t 0 * oloidDerivT m t 2 = _
  simp only [oloidDerivM, oloidDerivT, mkVec3_apply_zero, mkVec3_apply_two]
  field_simp
  simp only [hrt]
  ring

theorem oloidNormalPlus_apply_two (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidNormalPlus m t 2 = ((2 - 3 * m) * Real.cos t + 1) / (Real.cos t + 1) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  change (InnerProductGeometry.cross3 (oloidDerivM m t) (oloidDerivT m t)).ofLp 2 = _
  rw [InnerProductGeometry.cross3_apply_two]
  change oloidDerivM m t 0 * oloidDerivT m t 1 - oloidDerivM m t 1 * oloidDerivT m t 0 = _
  simp only [oloidDerivM, oloidDerivT, mkVec3_apply_zero, mkVec3_apply_one]
  field_simp
  simp only [hsin]
  ring

/-! ### `ℝ² → ℝ³` charts and `ParametricSurface` bridge -/

/-- Open parameter rectangle $(0, 1) \times (-2\pi/3, 2\pi/3)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def oloidParamOpenRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 ∈ Ioo (0 : ℝ) 1 ∧ ξ 1 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)}

@[simp]
theorem mem_oloidParamOpenRect_iff (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ∈ oloidParamOpenRect ↔
      ξ 0 ∈ Ioo (0 : ℝ) 1 ∧ ξ 1 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) := by
  unfold oloidParamOpenRect; rfl

theorem measurableSet_oloidParamOpenRect : MeasurableSet oloidParamOpenRect := by
  have h0 : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).continuous.measurable
  have h1 : MeasurableSet
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 1 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)} :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ).continuous.measurable
  exact h0.inter h1

/-- Upper ruled sheet chart `ℝ² → ℝ³` for `ParametricSurface`. -/
noncomputable def oloidChartPlus (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  oloidParamPlus (ξ 0) (ξ 1)

/-- Lower ruled sheet chart `ℝ² → ℝ³` for `ParametricSurface`. -/
noncomputable def oloidChartMinus (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  oloidParamMinus (ξ 0) (ξ 1)

theorem oloidChartPlus_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    oloidChartPlus ξ = oloidParamPlus (ξ 0) (ξ 1) := by
  unfold oloidChartPlus; rfl

theorem oloidChartMinus_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    oloidChartMinus ξ = oloidParamMinus (ξ 0) (ξ 1) := by
  unfold oloidChartMinus; rfl

theorem oloidChartMinus_eq_reflectZ_comp :
    oloidChartMinus = reflectZ ∘ oloidChartPlus := by
  ext ξ i
  fin_cases i <;> simp [oloidChartMinus_def, oloidChartPlus_def]

theorem hasFDerivAt_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (ht : ξ 1 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasFDerivAt oloidChartPlus
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (oloidDerivM (ξ 0) (ξ 1)) +
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (oloidDerivT (ξ 0) (ξ 1)))
      ξ := by
  have hc1 : Real.cos (ξ 1) + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 2 * Real.cos (ξ 1) + 1 ≠ 0 := (two_cos_add_one_pos_of_mem_Ioo ht).ne'
  have hrt : Real.sqrt (2 * Real.cos (ξ 1) + 1) ^ 2 = 2 * Real.cos (ξ 1) + 1 :=
    Real.sq_sqrt (two_cos_add_one_pos_of_mem_Ioo ht).le
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) p0 ξ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) p1 ξ := p1.hasFDerivAt
  have hcos : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (η 1))
      ((-Real.sin (ξ 1)) • p1) ξ := by
    change HasFDerivAt (Real.cos ∘ fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) _ ξ
    exact (Real.hasDerivAt_cos (ξ 1)).comp_hasFDerivAt ξ hp1
  have hsin : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (η 1))
      (Real.cos (ξ 1) • p1) ξ := by
    change HasFDerivAt (Real.sin ∘ fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) _ ξ
    exact (Real.hasDerivAt_sin (ξ 1)).comp_hasFDerivAt ξ hp1
  have hc1_fd : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (η 1) + 1)
      ((-Real.sin (ξ 1)) • p1) ξ :=
    hcos.add_const 1
  have hinv_fd : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (η 1) + 1)⁻¹)
      (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ • ((-Real.sin (ξ 1)) • p1)) ξ :=
    (hasDerivAt_inv hc1).comp_hasFDerivAt ξ hc1_fd
  have hsqrt_fd : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (2 * Real.cos (η 1) + 1))
      ((1 / (2 * Real.sqrt (2 * Real.cos (ξ 1) + 1))) • ((2 : ℝ) • ((-Real.sin (ξ 1)) • p1))) ξ :=
    ((hcos.const_mul 2).add_const 1).sqrt h2c
  have hf0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ oloidParamX (η 0) (η 1))
      ((ξ 0 • (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ • ((-Real.sin (ξ 1)) • p1)) +
          (Real.cos (ξ 1) + 1)⁻¹ • p0) +
        ((ξ 0 - 1) • ((-Real.sin (ξ 1)) • p1) + Real.cos (ξ 1) • p0)) ξ := by
    have hA := hp0.mul hinv_fd
    have hB := (hp0.sub_const 1).mul hcos
    convert (hA.const_add (-1 / 2)).add hB using 1
    ext η; simp [oloidParamX, div_eq_mul_inv]
  have hf1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ oloidParamY (η 0) (η 1))
      ((1 - ξ 0) • (Real.cos (ξ 1) • p1) + Real.sin (ξ 1) • (-p0)) ξ := by
    convert (hp0.const_sub 1).mul hsin using 1
    ext η; simp [oloidParamY]
  have hf2 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ oloidParamZ (η 0) (η 1))
      ((ξ 0 * Real.sqrt (2 * Real.cos (ξ 1) + 1)) •
          (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ • ((-Real.sin (ξ 1)) • p1)) +
        (Real.cos (ξ 1) + 1)⁻¹ •
          (ξ 0 • ((1 / (2 * Real.sqrt (2 * Real.cos (ξ 1) + 1))) •
              ((2 : ℝ) • ((-Real.sin (ξ 1)) • p1))) +
            Real.sqrt (2 * Real.cos (ξ 1) + 1) • p0)) ξ := by
    convert (hp0.mul hsqrt_fd).mul hinv_fd using 1
    ext η; simp [oloidParamZ, div_eq_mul_inv]
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ξ 0 • (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ • ((-Real.sin (ξ 1)) • p1)) +
        (Real.cos (ξ 1) + 1)⁻¹ • p0) +
      ((ξ 0 - 1) • ((-Real.sin (ξ 1)) • p1) + Real.cos (ξ 1) • p0)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 - ξ 0) • (Real.cos (ξ 1) • p1) + Real.sin (ξ 1) • (-p0)
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ξ 0 * Real.sqrt (2 * Real.cos (ξ 1) + 1)) •
        (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ • ((-Real.sin (ξ 1)) • p1)) +
      (Real.cos (ξ 1) + 1)⁻¹ •
        (ξ 0 • ((1 / (2 * Real.sqrt (2 * Real.cos (ξ 1) + 1))) •
            ((2 : ℝ) • ((-Real.sin (ξ 1)) • p1))) +
          Real.sqrt (2 * Real.cos (ξ 1) + 1) • p0)
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hpi : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin 2) ↦
        ![oloidParamX (η 0) (η 1), oloidParamY (η 0) (η 1), oloidParamZ (η 0) (η 1)])
      (ContinuousLinearMap.pi ![L₀, L₁, L₂]) ξ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i <;> dsimp [L₀, L₁, L₂]
    · exact hf0
    · exact hf1
    · exact hf2
  have heq : oloidChartPlus = fun η ↦
      e ![oloidParamX (η 0) (η 1), oloidParamY (η 0) (η 1), oloidParamZ (η 0) (η 1)] := by
    ext η i
    fin_cases i <;> simp [e, oloidChartPlus_def, oloidParamPlus_def]
  rw [heq]
  refine (e.toContinuousLinearMap.hasFDerivAt.comp ξ hpi).congr_fderiv ?_
  ext v i
  fin_cases i
  · change (ξ 0 * (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ * (-Real.sin (ξ 1) * v 1)) +
        (Real.cos (ξ 1) + 1)⁻¹ * v 0) +
      ((ξ 0 - 1) * (-Real.sin (ξ 1) * v 1) + Real.cos (ξ 1) * v 0) =
      v 0 * oloidDerivM (ξ 0) (ξ 1) 0 + v 1 * oloidDerivT (ξ 0) (ξ 1) 0
    simp only [oloidDerivM, oloidDerivT, mkVec3_apply_zero]
    field_simp
    ring
  · change (1 - ξ 0) * (Real.cos (ξ 1) * v 1) + Real.sin (ξ 1) * (-v 0) =
      v 0 * oloidDerivM (ξ 0) (ξ 1) 1 + v 1 * oloidDerivT (ξ 0) (ξ 1) 1
    simp only [oloidDerivM, oloidDerivT, mkVec3_apply_one]
    ring
  · change (ξ 0 * Real.sqrt (2 * Real.cos (ξ 1) + 1)) *
        (-((Real.cos (ξ 1) + 1) ^ 2)⁻¹ * (-Real.sin (ξ 1) * v 1)) +
      (Real.cos (ξ 1) + 1)⁻¹ *
        (ξ 0 * (1 / (2 * Real.sqrt (2 * Real.cos (ξ 1) + 1)) * (2 * (-Real.sin (ξ 1) * v 1))) +
          Real.sqrt (2 * Real.cos (ξ 1) + 1) * v 0) =
      v 0 * oloidDerivM (ξ 0) (ξ 1) 2 + v 1 * oloidDerivT (ξ 0) (ξ 1) 2
    simp only [oloidDerivM, oloidDerivT, mkVec3_apply_two]
    have hsq : Real.sqrt (2 * Real.cos (ξ 1) + 1) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
    field_simp
    rw [hrt]
    ring

theorem differentiableAt_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    DifferentiableAt ℝ oloidChartPlus ξ :=
  (hasFDerivAt_oloidChartPlus hξ.2).differentiableAt

theorem differentiableAt_oloidChartMinus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    DifferentiableAt ℝ oloidChartMinus ξ := by
  rw [oloidChartMinus_eq_reflectZ_comp]
  exact reflectZ.toContinuousLinearMap.differentiableAt.comp ξ
    (differentiableAt_oloidChartPlus hξ)

theorem paramTangent_oloidChartPlus_zero {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.paramTangent oloidChartPlus ξ 0 = oloidDerivM (ξ 0) (ξ 1) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_oloidChartPlus hξ.2).fderiv]
  ext i
  simp [EuclideanSpace.proj, EuclideanSpace.single]

theorem paramTangent_oloidChartPlus_one {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.paramTangent oloidChartPlus ξ 1 = oloidDerivT (ξ 0) (ξ 1) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_oloidChartPlus hξ.2).fderiv]
  ext i
  simp [EuclideanSpace.proj, EuclideanSpace.single]

theorem normalCross_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.normalCross oloidChartPlus ξ = oloidNormalPlus (ξ 0) (ξ 1) := by
  rw [ParametricSurface.normalCross_def, paramTangent_oloidChartPlus_zero hξ,
    paramTangent_oloidChartPlus_one hξ, oloidNormalPlus_def, InnerProductGeometry.cross3_def]

/-! ### Surface integrands and $m$-integration for $I_{xx}$ and $I_{yy}$ -/

theorem oloidInertiaXX_integrand_eq (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    2 * (oloidParamX m t * (oloidParamY m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 0) =
      Real.cos t * ((3 * m - 2) * Real.cos t - 1) *
        (m / (Real.cos t + 1) + (m - 1) * Real.cos t - 1 / 2) *
        (m ^ 2 * (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 + (m - 1) ^ 2 * Real.sin t ^ 2) /
        (Real.cos (t / 2) ^ 2 * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hch : Real.cos (t / 2) ≠ 0 :=
    (cos_half_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 ≤ 2 * Real.cos t + 1 := (two_cos_add_one_pos_of_mem_Ioo ht).le
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  rw [oloidNormalPlus_apply_zero m ht]
  simp only [oloidParamX, oloidParamY, oloidParamZ]
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
  simp_rw [div_pow, mul_pow, hrt]
  have hch2 : Real.cos (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hch
  have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  field_simp
  ring

theorem oloidInertiaYY_integrand_eq (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    2 * (oloidParamY m t * (oloidParamX m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 1) =
      2 * (1 - m) * Real.sin t ^ 2 * ((2 - 3 * m) * Real.cos t + 1) *
        ((m - 1) ^ 2 * Real.cos t ^ 2 - (m - 1) * Real.cos t +
          m * (2 * m + 1 / (Real.cos t + 1) - 2) + 1 / 4) /
        ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 ≤ 2 * Real.cos t + 1 := (two_cos_add_one_pos_of_mem_Ioo ht).le
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  rw [oloidNormalPlus_apply_one m ht]
  simp only [oloidParamX, oloidParamY, oloidParamZ]
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
  simp_rw [div_pow, mul_pow, hrt]
  have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  field_simp
  ring

private lemma integral_poly4_unit (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ m in (0 : ℝ)..1, (a₀ + a₁ * m + a₂ * m ^ 2 + a₃ * m ^ 3 + a₄ * m ^ 4) =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ a₀) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun m : ℝ ↦ a₁ * m) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun m : ℝ ↦ a₂ * m ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun m : ℝ ↦ a₃ * m ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun m : ℝ ↦ a₄ * m ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2 |>.add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hp1 : ∫ m : ℝ in (0 : ℝ)..1, m = 1 / 2 := by
    rw [integral_id]
    norm_num
  have hp2 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 2 = 1 / 3 := by
    rw [integral_pow 2]
    norm_num
  have hp3 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 3 = 1 / 4 := by
    rw [integral_pow 3]
    norm_num
  have hp4 : ∫ m : ℝ in (0 : ℝ)..1, m ^ 4 = 1 / 5 := by
    rw [integral_pow 4]
    norm_num
  rw [hp1, hp2, hp3, hp4]
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma cos_multiple_angles (t : ℝ) :
    Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 ∧
      Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t ∧
      Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 ∧
      Real.cos (5 * t) = 16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t ∧
      Real.cos (6 * t) = 32 * Real.cos t ^ 6 - 48 * Real.cos t ^ 4 + 18 * Real.cos t ^ 2 - 1 := by
  have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
  have h3 : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := by
    have : 3 * t = 2 * t + t := by ring
    rw [this, Real.cos_add, h2, Real.sin_two_mul]
    have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    linear_combination -2 * Real.cos t * hsin
  have h4 : Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 := by
    have : 4 * t = 2 * (2 * t) := by ring
    rw [this, Real.cos_two_mul, h2]
    ring
  have h5 : Real.cos (5 * t) = 16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t := by
    have : 5 * t = 3 * t + 2 * t := by ring
    rw [this, Real.cos_add, h3, h2]
    have hs3 : Real.sin (3 * t) = (4 * Real.cos t ^ 2 - 1) * Real.sin t := by
      have : 3 * t = 2 * t + t := by ring
      rw [this, Real.sin_add, Real.sin_two_mul, h2]
      ring
    rw [hs3, Real.sin_two_mul]
    have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    linear_combination -(8 * Real.cos t ^ 3 - 2 * Real.cos t) * hsin
  have h6 : Real.cos (6 * t) =
      32 * Real.cos t ^ 6 - 48 * Real.cos t ^ 4 + 18 * Real.cos t ^ 2 - 1 := by
    have : 6 * t = 2 * (3 * t) := by ring
    rw [this, Real.cos_two_mul, h3]
    ring
  exact ⟨h2, h3, h4, h5, h6⟩

theorem integral_oloidInertiaXX_m {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    ∫ m in (0 : ℝ)..1,
        2 * (oloidParamX m t *
          (oloidParamY m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 0) =
      -(Real.cos t ^ 2 *
        (-2510 * Real.cos t + 547 * Real.cos (2 * t) + 1129 * Real.cos (3 * t) +
          648 * Real.cos (4 * t) + 181 * Real.cos (5 * t) + 21 * Real.cos (6 * t) - 1744)) /
        (15360 * Real.cos (t / 2) ^ 8 * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hch : Real.cos (t / 2) ≠ 0 :=
    (cos_half_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  set c := Real.cos t
  set d := (c + 1) ^ 4 * Real.sqrt (2 * c + 1)
  set b₀ := -c * (c - 1) * (c + 1) ^ 4 * (2 * c + 1) ^ 2
  set b₁ := c * (c - 1) * (c + 1) ^ 3 * (2 * c + 1) * (9 * c ^ 2 + 11 * c + 4)
  set b₂ := -c * (c + 1) *
    (30 * c ^ 6 + 74 * c ^ 5 + 43 * c ^ 4 - 48 * c ^ 3 - 80 * c ^ 2 - 40 * c - 6)
  set b₃ := c *
    (22 * c ^ 7 + 71 * c ^ 6 + 75 * c ^ 5 - 20 * c ^ 4 - 112 * c ^ 3 - 102 * c ^ 2 - 38 * c - 4)
  set b₄ := -6 * c ^ 2 * (c ^ 2 + c + 1) * (c ^ 4 + 2 * c ^ 3 - 4 * c - 2)
  have hpoly : ∀ m : ℝ,
      2 * (oloidParamX m t * (oloidParamY m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 0) =
        (b₀ / d) + (b₁ / d) * m + (b₂ / d) * m ^ 2 + (b₃ / d) * m ^ 3 + (b₄ / d) * m ^ 4 := by
    intro m
    rw [oloidInertiaXX_integrand_eq m ht]
    have hch2 : Real.cos (t / 2) ^ 2 = (c + 1) / 2 := by
      have := cos_add_one_eq_two_mul_cos_half_sq t
      dsimp [c]; linarith
    have hsin : Real.sin t ^ 2 = 1 - c ^ 2 := Real.sin_sq t
    have hid :
        2 * (c * ((3 * m - 2) * c - 1) * (m + (m - 1) * c * (c + 1) - (c + 1) / 2) *
            (m ^ 2 * (2 * c + 1) + (m - 1) ^ 2 * (1 - c ^ 2) * (c + 1) ^ 2)) =
          b₀ + b₁ * m + b₂ * m ^ 2 + b₃ * m ^ 3 + b₄ * m ^ 4 := by
      dsimp [b₀, b₁, b₂, b₃, b₄]
      ring
    have hlhs :
        Real.cos t * ((3 * m - 2) * Real.cos t - 1) *
            (m / (Real.cos t + 1) + (m - 1) * Real.cos t - 1 / 2) *
            (m ^ 2 * (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 + (m - 1) ^ 2 * Real.sin t ^ 2) /
            (Real.cos (t / 2) ^ 2 * Real.sqrt (2 * Real.cos t + 1)) =
          (2 * (c * ((3 * m - 2) * c - 1) * (m + (m - 1) * c * (c + 1) - (c + 1) / 2) *
              (m ^ 2 * (2 * c + 1) + (m - 1) ^ 2 * (1 - c ^ 2) * (c + 1) ^ 2))) / d := by
      rw [hch2, hsin]
      dsimp [c, d]
      have hc1' : Real.cos t + 1 ≠ 0 := hc1
      have hsq' : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := hsq
      have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
      have hc1_4 : (Real.cos t + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
      field_simp
    rw [hlhs, hid]
    ring
  simp_rw [hpoly]
  rw [integral_poly4_unit]
  rcases cos_multiple_angles t with ⟨h2, h3, h4, h5, h6⟩
  have hch8 : Real.cos (t / 2) ^ 8 = (c + 1) ^ 4 / 16 := by
    have hch2 : Real.cos (t / 2) ^ 2 = (c + 1) / 2 := by
      have := cos_add_one_eq_two_mul_cos_half_sq t
      dsimp [c]; linarith
    calc
      Real.cos (t / 2) ^ 8 = (Real.cos (t / 2) ^ 2) ^ 4 := by ring
      _ = ((c + 1) / 2) ^ 4 := by rw [hch2]
      _ = (c + 1) ^ 4 / 16 := by ring
  have hsum : b₀ + b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5 =
      -(c ^ 2 * (-2510 * c + 547 * (2 * c ^ 2 - 1) + 1129 * (4 * c ^ 3 - 3 * c) +
        648 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 181 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
        21 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) - 1744)) / 960 := by
    dsimp [b₀, b₁, b₂, b₃, b₄]
    ring
  rw [h2, h3, h4, h5, h6, hch8]
  have hd_ne : d ≠ 0 := by
    dsimp [d]
    exact mul_ne_zero (pow_ne_zero 4 hc1) hsq
  have hnum_den : (15360 * ((c + 1) ^ 4 / 16) * Real.sqrt (2 * c + 1)) = 960 * d := by
    dsimp [d]
    ring
  rw [hnum_den]
  calc
    b₀ / d + b₁ / d / 2 + b₂ / d / 3 + b₃ / d / 4 + b₄ / d / 5
      = (b₀ + b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5) / d := by ring
    _ = (-(c ^ 2 * (-2510 * c + 547 * (2 * c ^ 2 - 1) + 1129 * (4 * c ^ 3 - 3 * c) +
          648 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 181 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
          21 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) - 1744)) / 960) / d := by
        rw [hsum]
    _ = -(c ^ 2 * (-2510 * c + 547 * (2 * c ^ 2 - 1) + 1129 * (4 * c ^ 3 - 3 * c) +
          648 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 181 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
          21 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) - 1744)) / (960 * d) := by
        rw [div_div]

theorem integral_oloidInertiaYY_m {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    ∫ m in (0 : ℝ)..1,
        2 * (oloidParamY m t *
          (oloidParamX m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 1) =
      (542 * Real.cos t + 322 * Real.cos (2 * t) + 122 * Real.cos (3 * t) +
        21 * Real.cos (4 * t) + 361) * Real.tan (t / 2) ^ 2 /
        (240 * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hch : Real.cos (t / 2) ≠ 0 :=
    (cos_half_pos_of_mem_Icc (Ioo_subset_Icc_self ht)).ne'
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_of_mem_Ioo ht)
  set c := Real.cos t
  set d := 2 * (c + 1) ^ 2 * Real.sqrt (2 * c + 1)
  set b₀ := -(c - 1) * (c + 1) ^ 2 * (2 * c + 1) ^ 3
  set b₁ := (c - 1) * (c + 1) * (2 * c + 1) ^ 2 * (9 * c ^ 2 + 10 * c + 5)
  set b₂ := -(c - 1) * (c + 1) * (2 * c + 1) ^ 2 * (15 * c ^ 2 + 11 * c + 12)
  set b₃ := 4 * (c - 1) * (c + 1) * (11 * c ^ 4 + 15 * c ^ 3 + 20 * c ^ 2 + 15 * c + 2)
  set b₄ := -12 * c * (c - 1) * (c + 1) ^ 2 * (c ^ 2 + 2)
  have hpoly : ∀ m : ℝ,
      2 * (oloidParamY m t * (oloidParamX m t ^ 2 + oloidParamZ m t ^ 2) * oloidNormalPlus m t 1) =
        (b₀ / d) + (b₁ / d) * m + (b₂ / d) * m ^ 2 + (b₃ / d) * m ^ 3 + (b₄ / d) * m ^ 4 := by
    intro m
    rw [oloidInertiaYY_integrand_eq m ht]
    have hsin : Real.sin t ^ 2 = 1 - c ^ 2 := Real.sin_sq t
    have hid :
        4 * (1 - m) * (1 - c ^ 2) * ((2 - 3 * m) * c + 1) *
            (((m - 1) ^ 2 * c ^ 2 - (m - 1) * c + 1 / 4) * (c + 1) +
              m * (2 * m * (c + 1) + 1 - 2 * (c + 1))) =
          b₀ + b₁ * m + b₂ * m ^ 2 + b₃ * m ^ 3 + b₄ * m ^ 4 := by
      dsimp [b₀, b₁, b₂, b₃, b₄]
      ring
    have hlhs :
        2 * (1 - m) * Real.sin t ^ 2 * ((2 - 3 * m) * Real.cos t + 1) *
            ((m - 1) ^ 2 * Real.cos t ^ 2 - (m - 1) * Real.cos t +
              m * (2 * m + 1 / (Real.cos t + 1) - 2) + 1 / 4) /
            ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) =
          (4 * (1 - m) * (1 - c ^ 2) * ((2 - 3 * m) * c + 1) *
              (((m - 1) ^ 2 * c ^ 2 - (m - 1) * c + 1 / 4) * (c + 1) +
                m * (2 * m * (c + 1) + 1 - 2 * (c + 1)))) / d := by
      rw [hsin]
      dsimp [c, d]
      have hc1' : Real.cos t + 1 ≠ 0 := hc1
      have hsq' : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := hsq
      have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
      field_simp
      ring
    rw [hlhs, hid]
    ring
  simp_rw [hpoly]
  rw [integral_poly4_unit]
  rcases cos_multiple_angles t with ⟨h2, h3, h4, _, _⟩
  have htan2 : Real.tan (t / 2) ^ 2 = (1 - c) / (1 + c) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
    have hch2 : Real.cos (t / 2) ^ 2 = (c + 1) / 2 := by
      have := cos_add_one_eq_two_mul_cos_half_sq t
      dsimp [c]; linarith
    rw [hch2]
    dsimp [c]
    have hc1' : Real.cos t + 1 ≠ 0 := hc1
    have h1c' : 1 + Real.cos t ≠ 0 := by rw [add_comm]; exact hc1
    field_simp
    ring
  have hsum : b₀ + b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5 =
      (542 * c + 322 * (2 * c ^ 2 - 1) + 122 * (4 * c ^ 3 - 3 * c) +
        21 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 361) * (1 - c) * (c + 1) / 120 := by
    dsimp [b₀, b₁, b₂, b₃, b₄]
    ring
  rw [htan2, h2, h3, h4]
  have h1c : 1 + c ≠ 0 := by
    dsimp [c]
    rw [add_comm]
    exact hc1
  calc
    b₀ / d + b₁ / d / 2 + b₂ / d / 3 + b₃ / d / 4 + b₄ / d / 5
      = (b₀ + b₁ / 2 + b₂ / 3 + b₃ / 4 + b₄ / 5) / d := by ring
    _ = ((542 * c + 322 * (2 * c ^ 2 - 1) + 122 * (4 * c ^ 3 - 3 * c) +
          21 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 361) * (1 - c) * (c + 1) / 120) / d := by
        rw [hsum]
    _ = (542 * c + 322 * (2 * c ^ 2 - 1) + 122 * (4 * c ^ 3 - 3 * c) +
          21 * (8 * c ^ 4 - 8 * c ^ 2 + 1) + 361) * ((1 - c) / (1 + c)) /
          (240 * Real.sqrt (2 * c + 1)) := by
        dsimp [d]
        have hc1' : c + 1 ≠ 0 := hc1
        have hsq' : Real.sqrt (2 * c + 1) ≠ 0 := hsq
        field_simp
        ring

end Papers.arxiv_2603_15145
