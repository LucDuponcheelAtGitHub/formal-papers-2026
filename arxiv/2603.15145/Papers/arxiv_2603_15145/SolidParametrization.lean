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
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2603_15145.Geometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 3D Solid Jacobian Parametrization of the Unit Oloid

This module bridges the 3D Lebesgue volume and moment-of-inertia integrals `unitOloidVolume`,
`unitOloidInertia 0 0`, and `unitOloidInertia 1 1` (defined in `Geometry.lean` as set integrals
over `unitOloid`) to 1D integrals over $t \in (-2\pi/3, 2\pi/3)$ via the 3D solid parametrization
$$\Psi(s, m, t) = \left(-\frac{1}{2} + \frac{m}{\cos t + 1} + (m - 1)\cos t,\;
  (1 - m)\sin t,\; s\,\frac{m\sqrt{2\cos t + 1}}{\cos t + 1}\right)$$
on $U = (-1, 1) \times (0, 1) \times (-2\pi/3, 2\pi/3)$.

## Main declarations

* `Papers.arxiv_2603_15145.oloidZRadius`: the vertical half-thickness
  $z_0(m, t) = m\sqrt{2\cos t + 1}/(\cos t + 1)$.
* `Papers.arxiv_2603_15145.oloidSolidParam`, `Papers.arxiv_2603_15145.oloidSolidParam₃`,
  `Papers.arxiv_2603_15145.oloidSolidVec`: the 3D solid parametrization $\Psi(s, m, t)$ and its
  uncurried variants on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ and
  $\mathbb{R}^3$.
* `Papers.arxiv_2603_15145.oloidSolidParam_mem_unitOloid`,
  `Papers.arxiv_2603_15145.unitOloid_supporting_hyperplane`,
  `Papers.arxiv_2603_15145.volume_unitOloid_diff_image_oloidSolidVec_eq_zero`: exact image
  agreement between $\Psi(U)$ and `unitOloid` up to a set of Lebesgue measure zero.
* `Papers.arxiv_2603_15145.injOn_oloidSolidVec`: injectivity of $\Psi$ on $U$.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\label{eq:para}`, lines 36--48): surface parametrization $P_\pm(m, t)$ extended
    linearly in $s \in (-1, 1)$ to parametrize the solid interior `unitOloid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open MeasureTheory Set
open scoped Matrix

/-! ### Definitions and basic coordinate API -/

/-- Vertical half-thickness $z_0(m, t) = \frac{m\sqrt{2\cos t + 1}}{\cos t + 1}$ of the unit
oloid at parameters $(m, t)$. -/
noncomputable def oloidZRadius (m t : ℝ) : ℝ :=
  m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)

theorem oloidZRadius_def (m t : ℝ) :
    oloidZRadius m t = m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) := by
  unfold oloidZRadius; rfl

theorem oloidZRadius_apply (m t : ℝ) :
    oloidZRadius m t = m * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) := by
  unfold oloidZRadius; rfl

/-- 3D solid parametrization $\Psi(s, m, t)$ of the unit oloid, interpolating linearly in
$s \in [-1, 1]$ between the lower and upper ruled surface sheets $P_-(m, t)$ and $P_+(m, t)$. -/
noncomputable def oloidSolidParam (s m t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3
    (-1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t)
    ((1 - m) * Real.sin t)
    (s * oloidZRadius m t)

theorem oloidSolidParam_def (s m t : ℝ) :
    oloidSolidParam s m t =
      mkVec3
        (-1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t)
        ((1 - m) * Real.sin t)
        (s * oloidZRadius m t) := by
  unfold oloidSolidParam; rfl

theorem oloidSolidParam_apply (s m t : ℝ) :
    oloidSolidParam s m t =
      mkVec3
        (-1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t)
        ((1 - m) * Real.sin t)
        (s * oloidZRadius m t) := by
  unfold oloidSolidParam; rfl

@[simp]
theorem oloidSolidParam_apply_zero (s m t : ℝ) :
    oloidSolidParam s m t 0 = -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t := by
  rw [oloidSolidParam_def]; simp

@[simp]
theorem oloidSolidParam_apply_one (s m t : ℝ) :
    oloidSolidParam s m t 1 = (1 - m) * Real.sin t := by
  rw [oloidSolidParam_def]; simp

@[simp]
theorem oloidSolidParam_apply_two (s m t : ℝ) :
    oloidSolidParam s m t 2 = s * oloidZRadius m t := by
  rw [oloidSolidParam_def]; simp

/-- Uncurried 3D solid parametrization on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
noncomputable def oloidSolidParam₃ (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  oloidSolidParam p.1 p.2.1 p.2.2

@[simp]
theorem oloidSolidParam₃_apply (p : ℝ × ℝ × ℝ) :
    oloidSolidParam₃ p = oloidSolidParam p.1 p.2.1 p.2.2 := by
  unfold oloidSolidParam₃; rfl

/-- Endomorphism form $\Psi : \mathbb{R}^3 \to \mathbb{R}^3$ of the solid parametrization on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def oloidSolidVec (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  oloidSolidParam (u 0) (u 1) (u 2)

@[simp]
theorem oloidSolidVec_apply (u : EuclideanSpace ℝ (Fin 3)) :
    oloidSolidVec u = oloidSolidParam (u 0) (u 1) (u 2) := by
  unfold oloidSolidVec; rfl

theorem oloidSolidVec_mkVec3 (s m t : ℝ) :
    oloidSolidVec (mkVec3 s m t) = oloidSolidParam s m t := by
  simp

/-- Open parameter box $U = (-1, 1) \times (0, 1) \times (-2\pi/3, 2\pi/3)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def oloidSolidOpenBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)}

/-- Compact parameter box $\overline{U} = [-1, 1] \times [0, 1] \times [-2\pi/3, 2\pi/3]$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def oloidSolidClosedBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ u 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    u 2 ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)}

@[simp]
theorem mem_oloidSolidOpenBox_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ oloidSolidOpenBox ↔
      u 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) := by
  unfold oloidSolidOpenBox; rfl

@[simp]
theorem mem_oloidSolidClosedBox_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ oloidSolidClosedBox ↔
      u 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ u 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        u 2 ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) := by
  unfold oloidSolidClosedBox; rfl

theorem oloidSolidOpenBox_subset_closedBox : oloidSolidOpenBox ⊆ oloidSolidClosedBox := by
  intro u hu
  rw [mem_oloidSolidOpenBox_iff] at hu
  rw [mem_oloidSolidClosedBox_iff]
  exact ⟨Set.Ioo_subset_Icc_self hu.1, Set.Ioo_subset_Icc_self hu.2.1,
    Set.Ioo_subset_Icc_self hu.2.2⟩

theorem measurableSet_oloidSolidOpenBox : MeasurableSet oloidSolidOpenBox := by
  have hcont : ∀ i : Fin 3, Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have h0 : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | u 0 ∈ Set.Ioo (-1 : ℝ) 1} :=
    measurableSet_Ioo.preimage (hcont 0).measurable
  have h1 : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | u 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage (hcont 1).measurable
  have h2 : MeasurableSet
      {u : EuclideanSpace ℝ (Fin 3) | u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)} :=
    measurableSet_Ioo.preimage (hcont 2).measurable
  change MeasurableSet {u : EuclideanSpace ℝ (Fin 3) |
    u 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)}
  exact h0.inter (h1.inter h2)

theorem oloidSolidParam_neg_t (s m t : ℝ) :
    oloidSolidParam s m (-t) = reflectY (oloidSolidParam s m t) := by
  ext i
  fin_cases i
  · simp [Real.cos_neg]
  · simp [Real.sin_neg]
  · simp [oloidZRadius_apply, Real.cos_neg]

/-! ### Trigonometric bounds on $[-2\pi/3, 2\pi/3]$ -/

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma sin_two_pi_div_three_eq : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma neg_half_le_cos_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 := by
  refine ⟨?_, Real.cos_le_one t⟩
  have habs : |t| ≤ 2 * Real.pi / 3 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hle : Real.cos (2 * Real.pi / 3) ≤ Real.cos |t| := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ habs
    · exact ⟨abs_nonneg t, le_trans habs (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_abs, cos_two_pi_div_three_eq] at hle
  exact hle

private lemma neg_half_lt_cos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -1 / 2 < Real.cos t ∧ Real.cos t ≤ 1 := by
  refine ⟨?_, Real.cos_le_one t⟩
  have habs : |t| < 2 * Real.pi / 3 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hlt : Real.cos (2 * Real.pi / 3) < Real.cos |t| := by
    refine Real.strictAntiOn_cos ?_ ?_ habs
    · exact ⟨abs_nonneg t, le_trans habs.le (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_abs, cos_two_pi_div_three_eq] at hlt
  exact hlt

private lemma cos_add_one_pos_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos t + 1 := by
  linarith [(neg_half_le_cos_of_mem_Icc ht).1]

private lemma two_cos_add_one_nonneg_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 ≤ 2 * Real.cos t + 1 := by
  linarith [(neg_half_le_cos_of_mem_Icc ht).1]

private lemma two_cos_add_one_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < 2 * Real.cos t + 1 := by
  linarith [(neg_half_lt_cos_of_mem_Ioo ht).1]

theorem oloidZRadius_nonneg {m t : ℝ} (hm : 0 ≤ m)
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 ≤ oloidZRadius m t := by
  rw [oloidZRadius_apply]
  exact div_nonneg (mul_nonneg hm (Real.sqrt_nonneg _)) (cos_add_one_pos_of_mem_Icc ht).le

theorem oloidZRadius_pos {m t : ℝ} (hm : 0 < m)
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < oloidZRadius m t := by
  rw [oloidZRadius_apply]
  exact div_pos
    (mul_pos hm (Real.sqrt_pos.mpr (two_cos_add_one_pos_of_mem_Ioo ht)))
    (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht))

/-! ### Image equality between $\Psi(U)$ and `unitOloid` up to measure zero -/

private lemma upper_boundary_mem_unitOloid {m t : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidSolidParam 1 m t ∈ unitOloid := by
  let p₁ : EuclideanSpace ℝ (Fin 3) := mkVec3 (-1 / 2 - Real.cos t) (Real.sin t) 0
  let p₂ : EuclideanSpace ℝ (Fin 3) :=
    mkVec3 (-1 / 2 + 1 / (Real.cos t + 1)) 0 (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1))
  have hp₁ : p₁ ∈ unitOloid := by
    refine circle₁_subset_unitOloid ?_
    rw [mem_circle₁_iff]
    refine ⟨?_, rfl⟩
    simp only [p₁, mkVec3_apply_zero, mkVec3_apply_one]
    have htrig := Real.cos_sq_add_sin_sq t
    linarith [show (-1 / 2 - Real.cos t + 1 / 2) ^ 2 = Real.cos t ^ 2 by ring]
  have hp₂ : p₂ ∈ unitOloid := by
    refine circle₂_subset_unitOloid ?_
    rw [mem_circle₂_iff]
    refine ⟨?_, rfl⟩
    simp only [p₂, mkVec3_apply_zero, mkVec3_apply_two]
    have hden : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht).ne'
    have hsq : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 :=
      Real.sq_sqrt (two_cos_add_one_nonneg_of_mem_Icc ht)
    calc
      (-1 / 2 + 1 / (Real.cos t + 1) - 1 / 2) ^ 2 +
          (Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1)) ^ 2
        = ((-Real.cos t) / (Real.cos t + 1)) ^ 2 +
            Real.sqrt (2 * Real.cos t + 1) ^ 2 / (Real.cos t + 1) ^ 2 := by
          congr 1
          · congr 1; field_simp; ring
          · rw [div_pow]
      _ = (Real.cos t ^ 2 + (2 * Real.cos t + 1)) / (Real.cos t + 1) ^ 2 := by
          rw [hsq]; field_simp
      _ = 1 := by field_simp; ring
  have hcomb : (1 - m) • p₁ + m • p₂ = oloidSolidParam 1 m t := by
    have hden : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht).ne'
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₁, p₂,
        oloidSolidParam_apply_zero, mkVec3_apply_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₁, p₂,
        oloidSolidParam_apply_one, mkVec3_apply_one]
      ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₁, p₂,
        oloidSolidParam_apply_two, oloidZRadius_apply, mkVec3_apply_two]
      field_simp
      ring
  rw [← hcomb]
  exact convex_unitOloid hp₁ hp₂ (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)

private lemma lower_boundary_mem_unitOloid {m t : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidSolidParam (-1) m t ∈ unitOloid := by
  have heq : oloidSolidParam (-1) m t = reflectZ (oloidSolidParam 1 m t) := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp
  rw [heq, ← image_reflectZ_unitOloid]
  exact Set.mem_image_of_mem _ (upper_boundary_mem_unitOloid hm ht)

theorem oloidSolidParam_mem_unitOloid {s m t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidSolidParam s m t ∈ unitOloid := by
  have hcomb : ((1 + s) / 2) • oloidSolidParam 1 m t +
      ((1 - s) / 2) • oloidSolidParam (-1) m t = oloidSolidParam s m t := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        oloidSolidParam_apply_zero]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        oloidSolidParam_apply_one]
      ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        oloidSolidParam_apply_two]
      ring
  rw [← hcomb]
  exact convex_unitOloid
    (upper_boundary_mem_unitOloid hm ht)
    (lower_boundary_mem_unitOloid hm ht)
    (by linarith [hs.1]) (by linarith [hs.2]) (by ring)

theorem oloidSolidVec_image_openBox_subset_unitOloid :
    oloidSolidVec '' oloidSolidOpenBox ⊆ unitOloid := by
  rintro _ ⟨u, hu, rfl⟩
  have hcl := oloidSolidOpenBox_subset_closedBox hu
  rw [mem_oloidSolidClosedBox_iff] at hcl
  exact oloidSolidParam_mem_unitOloid hcl.1 hcl.2.1 hcl.2.2

theorem oloidSolidVec_image_closedBox_subset_unitOloid :
    oloidSolidVec '' oloidSolidClosedBox ⊆ unitOloid := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_oloidSolidClosedBox_iff] at hu
  exact oloidSolidParam_mem_unitOloid hu.1 hu.2.1 hu.2.2

/-! ### Supporting hyperplane inequality and reverse coverage -/

/-- Supporting hyperplane inequality for `unitOloid`: for every `p ∈ unitOloid` and
$t \in [-2\pi/3, 2\pi/3]$,
$-\cos t \cdot p_0 + \sin t \cdot p_1 + \sqrt{2\cos t + 1}\,|p_2| \le 1 + \frac{1}{2}\cos t$. -/
theorem unitOloid_supporting_hyperplane {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid)
    {t : ℝ} (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -Real.cos t * p 0 + Real.sin t * p 1 + Real.sqrt (2 * Real.cos t + 1) * |p 2| ≤
      1 + (1 / 2) * Real.cos t := by
  have h2c : 0 ≤ 2 * Real.cos t + 1 := two_cos_add_one_nonneg_of_mem_Icc ht
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
  have hc1_nonneg : 0 ≤ Real.cos t + 1 := (cos_add_one_pos_of_mem_Icc ht).le
  have hbound : ∀ ε : ℝ, |ε| = 1 → ∀ q ∈ unitOloid,
      -Real.cos t * q 0 + Real.sin t * q 1 + ε * Real.sqrt (2 * Real.cos t + 1) * q 2 ≤
        1 + (1 / 2) * Real.cos t := by
    intro ε hε q hq
    have hconv : Convex ℝ {r : EuclideanSpace ℝ (Fin 3) |
        -Real.cos t * r 0 + Real.sin t * r 1 + ε * Real.sqrt (2 * Real.cos t + 1) * r 2 ≤
          1 + (1 / 2) * Real.cos t} := by
      intro x hx y hy a b ha hb hab
      change -Real.cos t * x 0 + Real.sin t * x 1 +
          ε * Real.sqrt (2 * Real.cos t + 1) * x 2 ≤ 1 + (1 / 2) * Real.cos t at hx
      change -Real.cos t * y 0 + Real.sin t * y 1 +
          ε * Real.sqrt (2 * Real.cos t + 1) * y 2 ≤ 1 + (1 / 2) * Real.cos t at hy
      change -Real.cos t * (a • x + b • y) 0 + Real.sin t * (a • x + b • y) 1 +
          ε * Real.sqrt (2 * Real.cos t + 1) * (a • x + b • y) 2 ≤
        1 + (1 / 2) * Real.cos t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      have hlin : a * (1 + (1 / 2) * Real.cos t) + b * (1 + (1 / 2) * Real.cos t) =
          1 + (1 / 2) * Real.cos t := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hsub : circle₁ ∪ circle₂ ⊆ {r : EuclideanSpace ℝ (Fin 3) |
        -Real.cos t * r 0 + Real.sin t * r 1 + ε * Real.sqrt (2 * Real.cos t + 1) * r 2 ≤
          1 + (1 / 2) * Real.cos t} := by
      rintro r (hr | hr)
      · rw [mem_circle₁_iff] at hr
        change -Real.cos t * r 0 + Real.sin t * r 1 +
            ε * Real.sqrt (2 * Real.cos t + 1) * r 2 ≤ 1 + (1 / 2) * Real.cos t
        have hcs : (-Real.cos t * (r 0 + 1 / 2) + Real.sin t * r 1) ^ 2 ≤ 1 ^ 2 := by
          have htrig := Real.cos_sq_add_sin_sq t
          nlinarith [sq_nonneg (-Real.cos t * r 1 - Real.sin t * (r 0 + 1 / 2)), hr.1]
        have hle1 : -Real.cos t * (r 0 + 1 / 2) + Real.sin t * r 1 ≤ 1 :=
          (abs_le_of_sq_le_sq' hcs zero_le_one).2
        rw [hr.2, mul_zero, add_zero]
        linarith
      · rw [mem_circle₂_iff] at hr
        change -Real.cos t * r 0 + Real.sin t * r 1 +
            ε * Real.sqrt (2 * Real.cos t + 1) * r 2 ≤ 1 + (1 / 2) * Real.cos t
        have hε2 : ε ^ 2 = 1 := by
          rw [← sq_abs, hε, one_pow]
        have hcs : (-Real.cos t * (r 0 - 1 / 2) +
            ε * Real.sqrt (2 * Real.cos t + 1) * r 2) ^ 2 ≤ (Real.cos t + 1) ^ 2 := by
          have hnonneg : 0 ≤ (-Real.cos t * r 2 -
              ε * Real.sqrt (2 * Real.cos t + 1) * (r 0 - 1 / 2)) ^ 2 := sq_nonneg _
          have hid : (-Real.cos t * (r 0 - 1 / 2) + ε * Real.sqrt (2 * Real.cos t + 1) * r 2) ^ 2 +
              (-Real.cos t * r 2 - ε * Real.sqrt (2 * Real.cos t + 1) * (r 0 - 1 / 2)) ^ 2 =
              (Real.cos t ^ 2 + ε ^ 2 * Real.sqrt (2 * Real.cos t + 1) ^ 2) *
                ((r 0 - 1 / 2) ^ 2 + r 2 ^ 2) := by ring
          rw [hε2, hrt, hr.1, mul_one] at hid
          linarith [show Real.cos t ^ 2 + 1 * (2 * Real.cos t + 1) = (Real.cos t + 1) ^ 2 by ring]
        have hle : -Real.cos t * (r 0 - 1 / 2) + ε * Real.sqrt (2 * Real.cos t + 1) * r 2 ≤
            Real.cos t + 1 :=
          (abs_le_of_sq_le_sq' hcs hc1_nonneg).2
        rw [hr.2, mul_zero, add_zero]
        linarith
    rw [unitOloid_def] at hq
    exact convexHull_min hsub hconv hq
  rcases le_total 0 (p 2) with hp2 | hp2
  · rw [abs_of_nonneg hp2]
    simpa using hbound 1 abs_one p hp
  · rw [abs_of_nonpos hp2]
    simpa [mul_neg, neg_mul] using hbound (-1) (by norm_num) p hp

private lemma supporting_hyperplane_identity (m t : ℝ)
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    -Real.cos t * oloidSolidParam 1 m t 0 + Real.sin t * oloidSolidParam 1 m t 1 +
        Real.sqrt (2 * Real.cos t + 1) * oloidZRadius m t =
      1 + (1 / 2) * Real.cos t := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht).ne'
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 :=
    Real.sq_sqrt (two_cos_add_one_nonneg_of_mem_Icc ht)
  have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  simp only [oloidSolidParam_apply_zero, oloidSolidParam_apply_one, oloidZRadius_apply]
  field_simp
  simp only [mul_comm 2 (Real.cos t)] at hrt
  rw [hrt, hsin]
  ring

private lemma unitOloid_abs_y_le_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid) :
    |p 1| ≤ 1 := by
  have hconv : Convex ℝ {r : EuclideanSpace ℝ (Fin 3) | |r 1| ≤ 1} := by
    intro x hx y hy a b ha hb hab
    change |x 1| ≤ 1 at hx
    change |y 1| ≤ 1 at hy
    change |(a • x + b • y) 1| ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have hsub : circle₁ ∪ circle₂ ⊆ {r : EuclideanSpace ℝ (Fin 3) | |r 1| ≤ 1} := by
    rintro r (hr | hr)
    · rw [mem_circle₁_iff] at hr
      change |r 1| ≤ 1
      have hsq : r 1 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (r 0 + 1 / 2), hr.1]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
    · rw [mem_circle₂_iff] at hr
      change |r 1| ≤ 1
      rw [hr.2, abs_zero]
      exact zero_le_one
  rw [unitOloid_def] at hp
  exact convexHull_min hsub hconv hp

private lemma exists_param_of_pos_y_aux {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid)
    (hy0 : 0 < p 1) (hy1 : p 1 < 1)
    (hneq1 : p 0 + 1 / 2 + Real.cos (Real.arcsin (p 1)) ≠ 0)
    (hneq2 : Real.sqrt 3 / 2 < p 1 → p 0 + 1 / 2 - Real.cos (Real.arcsin (p 1)) ≠ 0)
    (hlin : p 0 + Real.sqrt 3 * p 1 ≠ 3 / 2) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3),
        oloidSolidParam s m t = p := by
  set x := p 0
  set y := p 1
  set z := p 2
  set t₁ := Real.arcsin y
  have ht₁_pos : 0 < t₁ := Real.arcsin_pos.mpr hy0
  have ht₁_lt : t₁ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hy1
  have hsin_t₁ : Real.sin t₁ = y := Real.sin_arcsin (by linarith) hy1.le
  have hcos_t₁_pos : 0 < Real.cos t₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₁_lt⟩
  have hcos_t₁_sq : Real.cos t₁ ^ 2 = 1 - y ^ 2 := by
    rw [← hsin_t₁]
    linarith [Real.sin_sq_add_cos_sq t₁]
  let h : ℝ → ℝ := fun t ↦
    (x + 1 / 2) * (Real.cos t + 1) * Real.sin t - Real.sin t +
      y * (Real.cos t ^ 2 + Real.cos t + 1)
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have ht₁_mem : t₁ ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhyp1 := unitOloid_supporting_hyperplane hp ht₁_mem
  have hbound1 : -Real.cos t₁ * (x + 1 / 2) + y * y ≤ 1 := by
    have h0 : 0 ≤ Real.sqrt (2 * Real.cos t₁ + 1) * |p 2| :=
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    change -Real.cos t₁ * x + Real.sin t₁ * y + Real.sqrt (2 * Real.cos t₁ + 1) * |p 2| ≤
      1 + 1 / 2 * Real.cos t₁ at hhyp1
    rw [hsin_t₁] at hhyp1
    linarith
  have hge1 : 0 < x + 1 / 2 + Real.cos t₁ := by
    have hmul : 0 ≤ Real.cos t₁ * (x + 1 / 2 + Real.cos t₁) := by
      have : Real.cos t₁ ^ 2 + y ^ 2 = 1 := by linarith
      nlinarith
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hcos_t₁_pos).mp hmul) (Ne.symm hneq1)
  have hh1 : 0 < h t₁ := by
    dsimp [h]
    rw [hsin_t₁]
    have hid : (x + 1 / 2) * (Real.cos t₁ + 1) * y - y +
        y * (Real.cos t₁ ^ 2 + Real.cos t₁ + 1) =
        y * (Real.cos t₁ + 1) * (x + 1 / 2 + Real.cos t₁) := by ring
    rw [hid]
    have hc1 : 0 < Real.cos t₁ + 1 := by linarith
    positivity
  have hsub_t : ∃ t₂, t₁ < t₂ ∧ t₂ ≤ 2 * Real.pi / 3 ∧ t₂ ≤ Real.pi - t₁ ∧ h t₂ < 0 := by
    by_cases hy_hi : Real.sqrt 3 / 2 < y
    · have hpi3_lt : Real.pi / 3 < t₁ := by
        by_contra hle
        push Not at hle
        have hsin_le := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
        rw [hsin_t₁, Real.sin_pi_div_three] at hsin_le
        linarith
      refine ⟨Real.pi - t₁, by linarith, by linarith, le_rfl, ?_⟩
      have ht₂_mem : Real.pi - t₁ ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
        ⟨by linarith [Real.pi_pos], by linarith⟩
      have hhyp2 := unitOloid_supporting_hyperplane hp ht₂_mem
      have hsin2 : Real.sin (Real.pi - t₁) = y := by rw [Real.sin_pi_sub, hsin_t₁]
      have hcos2 : Real.cos (Real.pi - t₁) = -Real.cos t₁ := Real.cos_pi_sub t₁
      have hbound2 : Real.cos t₁ * (x + 1 / 2) + y * y ≤ 1 := by
        change -Real.cos (Real.pi - t₁) * x + Real.sin (Real.pi - t₁) * y +
            Real.sqrt (2 * Real.cos (Real.pi - t₁) + 1) * |p 2| ≤
          1 + 1 / 2 * Real.cos (Real.pi - t₁) at hhyp2
        rw [hsin2, hcos2] at hhyp2
        simp only [neg_neg, mul_neg] at hhyp2
        have h0 : 0 ≤ Real.sqrt (-(2 * Real.cos t₁) + 1) * |p 2| :=
          mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        linarith
      have hle2 : x + 1 / 2 + Real.cos (Real.pi - t₁) < 0 := by
        have hmul : Real.cos t₁ * (x + 1 / 2 - Real.cos t₁) ≤ 0 := by
          nlinarith [hcos_t₁_sq]
        have hle_zero : x + 1 / 2 - Real.cos t₁ ≤ 0 := by
          by_contra hgt
          push Not at hgt
          linarith [mul_pos hcos_t₁_pos hgt]
        rw [hcos2]
        exact lt_of_le_of_ne hle_zero (hneq2 hy_hi)
      dsimp [h]
      rw [hsin2]
      have hid : (x + 1 / 2) * (Real.cos (Real.pi - t₁) + 1) * y - y +
          y * (Real.cos (Real.pi - t₁) ^ 2 + Real.cos (Real.pi - t₁) + 1) =
          y * (Real.cos (Real.pi - t₁) + 1) * (x + 1 / 2 + Real.cos (Real.pi - t₁)) := by ring
      rw [hid]
      have hc2 : 0 < Real.cos (Real.pi - t₁) + 1 := cos_add_one_pos_of_mem_Icc ht₂_mem
      nlinarith [mul_pos hy0 hc2]
    · push Not at hy_hi
      have ht₁_le_pi3 : t₁ ≤ Real.pi / 3 := by
        by_contra hgt
        push Not at hgt
        have hsin_lt := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩ hgt
        rw [Real.sin_pi_div_three, hsin_t₁] at hsin_lt
        linarith
      refine ⟨2 * Real.pi / 3, by linarith [Real.pi_pos], le_rfl, by linarith, ?_⟩
      have ht₂_mem : 2 * Real.pi / 3 ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
        ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hhyp2 := unitOloid_supporting_hyperplane hp ht₂_mem
      change -Real.cos (2 * Real.pi / 3) * x + Real.sin (2 * Real.pi / 3) * y +
          Real.sqrt (2 * Real.cos (2 * Real.pi / 3) + 1) * |p 2| ≤
        1 + 1 / 2 * Real.cos (2 * Real.pi / 3) at hhyp2
      rw [cos_two_pi_div_three_eq, sin_two_pi_div_three_eq] at hhyp2
      have h0 : 0 ≤ Real.sqrt (2 * (-1 / 2) + 1) * |p 2| :=
        mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      have hlt : x + Real.sqrt 3 * y < 3 / 2 :=
        lt_of_le_of_ne (by linarith) hlin
      dsimp [h]
      rw [cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
      have hid : (x + 1 / 2) * (-1 / 2 + 1) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 +
          y * ((-1 / 2) ^ 2 + -1 / 2 + 1) =
          (Real.sqrt 3 / 4) * (x + Real.sqrt 3 * y - 3 / 2) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hid]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
  rcases hsub_t with ⟨t₂, ht₁₂, ht₂_le, ht₂_pi, hh₂⟩
  have hivt : ∃ t ∈ Set.Icc t₁ t₂, (-h) t = 0 :=
    intermediate_value_Icc ht₁₂.le hh_cont.neg.continuousOn
      ⟨by change -h t₁ ≤ 0; linarith, by change 0 ≤ -h t₂; linarith⟩
  rcases hivt with ⟨t, ht_Icc, hht⟩
  have hht0 : h t = 0 := by change -h t = 0 at hht; linarith
  have ht_ne1 : t ≠ t₁ := fun heq ↦ by rw [heq] at hht0; linarith
  have ht_ne2 : t ≠ t₂ := fun heq ↦ by rw [heq] at hht0; linarith
  have ht_ioo : t ∈ Set.Ioo t₁ t₂ :=
    ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne1), lt_of_le_of_ne ht_Icc.2 ht_ne2⟩
  have ht_dom : t ∈ Set.Ioo 0 (2 * Real.pi / 3) :=
    ⟨lt_trans ht₁_pos ht_ioo.1, lt_of_lt_of_le ht_ioo.2 ht₂_le⟩
  have hy_lt_sin : y < Real.sin t := by
    rcases le_or_gt t (Real.pi / 2) with ht_half | ht_half
    · rw [← hsin_t₁]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩
        ⟨by linarith [ht_dom.1, Real.pi_pos], ht_half⟩ ht_ioo.1
    · have hlt_pi_sub : t₁ < Real.pi - t := by
        have : t < Real.pi - t₁ := lt_of_lt_of_le ht_ioo.2 ht₂_pi
        linarith
      have hsin_lt := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩
        ⟨by linarith [ht_dom.2, Real.pi_pos], by linarith⟩ hlt_pi_sub
      rwa [hsin_t₁, Real.sin_pi_sub] at hsin_lt
  have hsin_pos : 0 < Real.sin t := lt_trans hy0 hy_lt_sin
  set m := 1 - y / Real.sin t
  have hm_pos : 0 < m := by
    dsimp [m]
    rw [sub_pos, div_lt_one hsin_pos]
    exact hy_lt_sin
  have hm_lt : m < 1 := by
    dsimp [m]
    linarith [div_pos hy0 hsin_pos]
  have ht_icc : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [ht_dom.1, Real.pi_pos], ht_dom.2.le⟩
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht_icc).ne'
  have hx_eq : -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t = x := by
    have hm1 : m - 1 = -(y / Real.sin t) := by dsimp [m]; ring
    have hm' : m = (Real.sin t - y) / Real.sin t := by dsimp [m]; field_simp
    have hsin_ne : Real.sin t ≠ 0 := hsin_pos.ne'
    have hfield : -1 / 2 + m / (Real.cos t + 1) + (m - 1) * Real.cos t =
        x - h t / (Real.sin t * (Real.cos t + 1)) := by
      dsimp [h]
      rw [hm1, hm']
      field_simp
      ring
    rw [hfield, hht0, zero_div, sub_zero]
  have hy_eq : (1 - m) * Real.sin t = y := by
    dsimp [m]
    have hsin_ne : Real.sin t ≠ 0 := hsin_pos.ne'
    field_simp
    ring
  have hhyp_t := unitOloid_supporting_hyperplane hp ht_icc
  have hid_t := supporting_hyperplane_identity m t ht_icc
  simp only [oloidSolidParam_apply_zero, oloidSolidParam_apply_one] at hid_t
  rw [hx_eq, hy_eq] at hid_t
  have hz_bound : Real.sqrt (2 * Real.cos t + 1) * |z| ≤
      Real.sqrt (2 * Real.cos t + 1) * oloidZRadius m t := by
    change -Real.cos t * x + Real.sin t * y + Real.sqrt (2 * Real.cos t + 1) * |z| ≤
      1 + 1 / 2 * Real.cos t at hhyp_t
    linarith
  have ht_ioo_full : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [ht_dom.1, Real.pi_pos], ht_dom.2⟩
  have hsq_pos : 0 < Real.sqrt (2 * Real.cos t + 1) :=
    Real.sqrt_pos.mpr (two_cos_add_one_pos_of_mem_Ioo ht_ioo_full)
  have hz_le : |z| ≤ oloidZRadius m t := (mul_le_mul_iff_right₀ hsq_pos).mp hz_bound
  have hz0_pos : 0 < oloidZRadius m t := oloidZRadius_pos hm_pos ht_ioo_full
  set s := z / oloidZRadius m t
  have hs_abs : |s| ≤ 1 := by
    rw [abs_div, abs_of_pos hz0_pos, div_le_one hz0_pos]
    exact hz_le
  refine ⟨s, abs_le.mp hs_abs, m, ⟨hm_pos, hm_lt⟩, t, ht_dom, ?_⟩
  ext i
  fin_cases i
  · simp [hx_eq, x]
  · simp [hy_eq, y]
  · simp [s, hz0_pos.ne', z]

private lemma exists_param_of_pos_y {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid)
    (hy0 : 0 < p 1) (hy1 : p 1 < 1)
    (hcyl : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 ≠ 1)
    (hlin : p 0 + Real.sqrt 3 * p 1 ≠ 3 / 2) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3),
        oloidSolidParam s m t = p := by
  have hcos_sq : Real.cos (Real.arcsin (p 1)) ^ 2 = 1 - p 1 ^ 2 := by
    have hs := Real.sin_arcsin (by linarith : -1 ≤ p 1) hy1.le
    have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (p 1))
    rw [hs] at hsc
    linarith
  refine exists_param_of_pos_y_aux hp hy0 hy1 ?_ (fun _ ↦ ?_) hlin
  · intro heq
    apply hcyl
    have hsub : p 0 + 1 / 2 = -Real.cos (Real.arcsin (p 1)) := by linarith
    rw [hsub, neg_sq, hcos_sq]
    ring
  · intro heq
    apply hcyl
    have hadd : p 0 + 1 / 2 = Real.cos (Real.arcsin (p 1)) := by linarith
    rw [hadd, hcos_sq]
    ring

private lemma exists_param_of_pos_y_not_circle₁ {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitOloid) (hy0 : 0 < p 1) (hy1 : p 1 < 1) (hnc1 : p ∉ circle₁)
    (hlin : p 0 + Real.sqrt 3 * p 1 ≠ 3 / 2) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3),
        oloidSolidParam s m t = p := by
  set t₁ := Real.arcsin (p 1)
  have ht₁_pos : 0 < t₁ := Real.arcsin_pos.mpr hy0
  have ht₁_lt : t₁ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hy1
  have hsin_t₁ : Real.sin t₁ = p 1 := Real.sin_arcsin (by linarith) hy1.le
  have hcos_t₁_pos : 0 < Real.cos t₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₁_lt⟩
  have hcos_sq : Real.cos t₁ ^ 2 = 1 - p 1 ^ 2 := by
    rw [← hsin_t₁]
    linarith [Real.sin_sq_add_cos_sq t₁]
  refine exists_param_of_pos_y_aux hp hy0 hy1 ?_ ?_ hlin
  · intro heq
    apply hnc1
    rw [mem_circle₁_iff]
    have hsub : p 0 + 1 / 2 = -Real.cos t₁ := by linarith
    have hcyl : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 := by
      rw [hsub, neg_sq, hcos_sq]
      ring
    refine ⟨hcyl, ?_⟩
    have ht₁_mem : t₁ ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hhyp := unitOloid_supporting_hyperplane hp ht₁_mem
    have hsq : 0 < Real.sqrt (2 * Real.cos t₁ + 1) :=
      Real.sqrt_pos.mpr (by linarith)
    have hprod : Real.sqrt (2 * Real.cos t₁ + 1) * |p 2| ≤ 0 := by
      rw [hsin_t₁] at hhyp
      have hp0_eq : p 0 = -Real.cos t₁ - 1 / 2 := by linarith
      rw [hp0_eq] at hhyp
      nlinarith [hcos_sq]
    by_contra hp2
    have hpos : 0 < |p 2| := abs_pos.mpr hp2
    nlinarith
  · intro hy_hi heq
    apply hnc1
    rw [mem_circle₁_iff]
    have hadd : p 0 + 1 / 2 = Real.cos t₁ := by linarith
    have hcyl : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 := by
      rw [hadd, hcos_sq]
      ring
    refine ⟨hcyl, ?_⟩
    have hpi3_lt : Real.pi / 3 < t₁ := by
      by_contra hle
      push Not at hle
      have hsin_le := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
      rw [hsin_t₁, Real.sin_pi_div_three] at hsin_le
      linarith
    have hcos_lt : Real.cos t₁ < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨ht₁_pos.le, by linarith [Real.pi_pos]⟩ hpi3_lt
    have ht₂_mem : Real.pi - t₁ ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hhyp := unitOloid_supporting_hyperplane hp ht₂_mem
    rw [Real.sin_pi_sub, Real.cos_pi_sub, hsin_t₁] at hhyp
    have hsq : 0 < Real.sqrt (2 * (-Real.cos t₁) + 1) :=
      Real.sqrt_pos.mpr (by linarith)
    have hprod : Real.sqrt (2 * (-Real.cos t₁) + 1) * |p 2| ≤ 0 := by
      have hp0_eq : p 0 = Real.cos t₁ - 1 / 2 := by linarith
      rw [hp0_eq] at hhyp
      nlinarith [hcos_sq]
    by_contra hp2
    have hpos : 0 < |p 2| := abs_pos.mpr hp2
    nlinarith

private lemma volume_ker_proj_eq_zero (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) :
    MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 3) | f p = c} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  have hK_ne : K ≠ ⊤ := by
    intro htop
    apply hf
    ext p
    have hp : p ∈ K := htop ▸ Submodule.mem_top
    simpa [K] using hp
  have hvolK : MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume K hK_ne
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext h)
  let p₀ : EuclideanSpace ℝ (Fin 3) := (c / f v) • v
  have hp₀ : f p₀ = c := by simp [p₀, smul_eq_mul, hv]
  have hset : {p : EuclideanSpace ℝ (Fin 3) | f p = c} =
      (fun p ↦ -p₀ + p) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_neg, hp₀, K]
    constructor <;> intro h <;> linarith
  rw [hset, MeasureTheory.measure_preimage_add]
  exact hvolK

private lemma volume_cylinder_eq_zero :
    MeasureTheory.volume
      {p : EuclideanSpace ℝ (Fin 3) | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1} = 0 := by
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ mkVec3 (-1 / 2 + Real.cos (u 0)) (Real.sin (u 0)) (u 1)
  let S₀ : Set (EuclideanSpace ℝ (Fin 3)) := {u | (EuclideanSpace.proj 2 : _ →L[ℝ] ℝ) u = 0}
  have hS₀ : MeasureTheory.volume S₀ = 0 := by
    refine volume_ker_proj_eq_zero (EuclideanSpace.proj 2) ?_ 0
    intro h
    have h1 := congr_fun (congr_arg DFunLike.coe h) (mkVec3 0 0 1)
    simp at h1
  have hφ_diff : DifferentiableOn ℝ φ S₀ := by
    refine Differentiable.differentiableOn ?_
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    change Differentiable ℝ
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ e ![-1 / 2 + Real.cos (u 0), Real.sin (u 0), u 1])
    refine e.differentiable.comp (differentiable_pi.mpr fun i ↦ ?_)
    have hp0 : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    have hp1 : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    fin_cases i <;> dsimp
    · exact (differentiable_const _).add (Real.differentiable_cos.comp hp0)
    · exact Real.differentiable_sin.comp hp0
    · exact hp1
  have himg_zero : MeasureTheory.volume (φ '' S₀) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hφ_diff hS₀
  refine MeasureTheory.measure_mono_null ?_ himg_zero
  intro p hp
  change (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 at hp
  have hsq : (p 0 + 1 / 2) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (p 1), hp]
  rcases abs_le_of_sq_le_sq' hsq zero_le_one with ⟨hl, hr⟩
  set θ₀ := Real.arccos (p 0 + 1 / 2)
  have hcos : Real.cos θ₀ = p 0 + 1 / 2 := Real.cos_arccos hl hr
  have hsin_sq : Real.sin θ₀ ^ 2 = p 1 ^ 2 := by
    rw [← hcos] at hp
    linarith [Real.sin_sq_add_cos_sq θ₀]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
  · refine ⟨mkVec3 θ₀ (p 2) 0, ?_, ?_⟩
    · simp [S₀]
    · ext i
      fin_cases i
      · simp [φ, hcos]; ring
      · simp [φ, hsin]
      · simp [φ]
  · refine ⟨mkVec3 (-θ₀) (p 2) 0, ?_, ?_⟩
    · simp [S₀]
    · ext i
      fin_cases i
      · simp [φ, Real.cos_neg, hcos]; ring
      · simp [φ, Real.sin_neg, hsin]
      · simp [φ]

private lemma differentiableOn_oloidSolidVec_of_bounds {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ u ∈ S, u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    DifferentiableOn ℝ oloidSolidVec S := by
  intro u hu
  have ht : u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) := hS u hu
  have hc1 : Real.cos (u 2) + 1 ≠ 0 :=
    (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht)).ne'
  have h2c : 2 * Real.cos (u 2) + 1 ≠ 0 := (two_cos_add_one_pos_of_mem_Ioo ht).ne'
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have h_eq : oloidSolidVec = fun v ↦
      e ![-1 / 2 + v 1 * (Real.cos (v 2) + 1)⁻¹ + (v 1 - 1) * Real.cos (v 2),
          (1 - v 1) * Real.sin (v 2),
          v 0 * (v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹)] := by
    ext v i
    fin_cases i <;>
      simp [e, oloidSolidVec_apply, oloidSolidParam_apply, oloidZRadius_apply, div_eq_mul_inv]
  rw [h_eq]
  refine (e.differentiable.differentiableAt.comp u ?_).differentiableWithinAt
  rw [differentiableAt_pi]
  intro i
  have hp0 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) u :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) u :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) u :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hcos2 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (v 2)) u :=
    Real.differentiableAt_cos.comp u hp2
  have hsin2 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (v 2)) u :=
    Real.differentiableAt_sin.comp u hp2
  have hsqrt2 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.sqrt (2 * Real.cos (v 2) + 1)) u :=
    ((hcos2.const_mul 2).add_const 1).sqrt h2c
  have hc0a : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 * (Real.cos (v 2) + 1)⁻¹) u :=
    hp1.mul ((hcos2.add_const 1).inv hc1)
  have hc0b : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 1 - 1) * Real.cos (v 2)) u :=
    (hp1.sub_const 1).mul hcos2
  have hc2a : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 * Real.sqrt (2 * Real.cos (v 2) + 1)) u :=
    hp1.mul hsqrt2
  have hc2b : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        v 1 * Real.sqrt (2 * Real.cos (v 2) + 1) * (Real.cos (v 2) + 1)⁻¹) u :=
    hc2a.mul ((hcos2.add_const 1).inv hc1)
  fin_cases i <;> dsimp
  · exact (hc0a.const_add (-1 / 2)).add hc0b
  · exact ((differentiableAt_const (1 : ℝ)).sub hp1).mul hsin2
  · exact hp0.mul hc2b

/-- The part of `unitOloid` not hit by `oloidSolidVec '' oloidSolidOpenBox` has 3D Lebesgue
measure zero. -/
theorem volume_unitOloid_diff_image_oloidSolidVec_eq_zero :
    MeasureTheory.volume (unitOloid \ (oloidSolidVec '' oloidSolidOpenBox)) = 0 := by
  let H_y : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ) p = 0}
  let H_y1 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ) p = 1}
  let H_ym1 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ) p = -1}
  let H_pos : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (EuclideanSpace.proj 0 + Real.sqrt 3 • EuclideanSpace.proj 1 : _ →L[ℝ] ℝ) p = 3 / 2}
  let H_neg : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (EuclideanSpace.proj 0 - Real.sqrt 3 • EuclideanSpace.proj 1 : _ →L[ℝ] ℝ) p = 3 / 2}
  let H_cyl : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1}
  let S_p1 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | u 0 = 1 ∧ u 1 ∈ Set.Ioo 0 1 ∧ u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)}
  let S_m1 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | u 0 = -1 ∧ u 1 ∈ Set.Ioo 0 1 ∧ u 2 ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)}
  have hp1_ne : (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) (mkVec3 0 1 0)
    simp at this
  have hpos_ne : (EuclideanSpace.proj 0 + Real.sqrt 3 • EuclideanSpace.proj 1 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) (mkVec3 1 0 0)
    simp at this
  have hneg_ne : (EuclideanSpace.proj 0 - Real.sqrt 3 • EuclideanSpace.proj 1 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) (mkVec3 1 0 0)
    simp at this
  have hp0_ne : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) (mkVec3 1 0 0)
    simp at this
  have hS_p1_zero : MeasureTheory.volume S_p1 = 0 :=
    MeasureTheory.measure_mono_null (fun u hu ↦ hu.1) (volume_ker_proj_eq_zero _ hp0_ne 1)
  have hS_m1_zero : MeasureTheory.volume S_m1 = 0 :=
    MeasureTheory.measure_mono_null (fun u hu ↦ hu.1) (volume_ker_proj_eq_zero _ hp0_ne (-1))
  have himg_p1 : MeasureTheory.volume (oloidSolidVec '' S_p1) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (differentiableOn_oloidSolidVec_of_bounds fun _ hu ↦ hu.2.2) hS_p1_zero
  have himg_m1 : MeasureTheory.volume (oloidSolidVec '' S_m1) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (differentiableOn_oloidSolidVec_of_bounds fun _ hu ↦ hu.2.2) hS_m1_zero
  have hunion :
      MeasureTheory.volume
        (H_y ∪ H_y1 ∪ H_ym1 ∪ H_pos ∪ H_neg ∪ H_cyl ∪
          (oloidSolidVec '' S_p1) ∪ (oloidSolidVec '' S_m1)) = 0 := by
    repeat rw [MeasureTheory.measure_union_null_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact volume_ker_proj_eq_zero _ hp1_ne 0
    · exact volume_ker_proj_eq_zero _ hp1_ne 1
    · exact volume_ker_proj_eq_zero _ hp1_ne (-1)
    · exact volume_ker_proj_eq_zero _ hpos_ne (3 / 2)
    · exact volume_ker_proj_eq_zero _ hneg_ne (3 / 2)
    · exact volume_cylinder_eq_zero
    · exact himg_p1
    · exact himg_m1
  refine MeasureTheory.measure_mono_null ?_ hunion
  intro p ⟨hp_oloid, hp_not⟩
  by_cases hy0 : p 1 = 0
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy0))))))
  by_cases hy1 : p 1 = 1
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy1))))))
  by_cases hym1 : p 1 = -1
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hym1)))))
  by_cases hpos : p 0 + Real.sqrt 3 * p 1 = 3 / 2
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hpos))))
  by_cases hneg : p 0 - Real.sqrt 3 * p 1 = 3 / 2
  · exact Or.inl (Or.inl (Or.inl (Or.inr hneg)))
  by_cases hcyl : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1
  · exact Or.inl (Or.inl (Or.inr hcyl))
  have habs_y : |p 1| < 1 := lt_of_le_of_ne (unitOloid_abs_y_le_one hp_oloid) fun heq ↦ by
    rcases abs_eq zero_le_one |>.mp heq with h | h
    · exact hy1 h
    · exact hym1 h
  rcases lt_trichotomy (p 1) 0 with hy_lt | hy_eq0 | hy_gt
  · have href_mem : reflectY p ∈ unitOloid := by
      rw [← image_reflectY_unitOloid]
      exact Set.mem_image_of_mem _ hp_oloid
    have href_y0 : 0 < (reflectY p) 1 := by simp [hy_lt]
    have href_y1 : (reflectY p) 1 < 1 := by
      simp only [reflectY_apply_one]
      linarith [(abs_lt.mp habs_y).1]
    have href_cyl : ((reflectY p) 0 + 1 / 2) ^ 2 + (reflectY p) 1 ^ 2 ≠ 1 := by
      simpa [neg_sq] using hcyl
    have href_lin : (reflectY p) 0 + Real.sqrt 3 * (reflectY p) 1 ≠ 3 / 2 := by
      simpa [mul_neg, ← sub_eq_add_neg] using hneg
    rcases exists_param_of_pos_y href_mem href_y0 href_y1 href_cyl href_lin with
      ⟨s, hs, m, hm, t, ht, hparam⟩
    have hparam' : oloidSolidParam s m (-t) = p := by
      rw [oloidSolidParam_neg_t, hparam]
      ext i; fin_cases i <;> simp
    have ht_dom : -t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · exact Or.inr ⟨mkVec3 (-1) m (-t), ⟨rfl, hm, ht_dom⟩, by simpa using hparam'⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact Or.inl (Or.inr ⟨mkVec3 1 m (-t), ⟨rfl, hm, ht_dom⟩, by simpa using hparam'⟩)
      · exfalso
        refine hp_not ⟨mkVec3 s m (-t), ?_, by simpa using hparam'⟩
        rw [mem_oloidSolidOpenBox_iff]
        exact ⟨by simpa using And.intro hs_gt hs_lt, by simpa using hm, by simpa using ht_dom⟩
  · exact absurd hy_eq0 hy0
  · rcases exists_param_of_pos_y hp_oloid hy_gt (abs_lt.mp habs_y).2 hcyl hpos with
      ⟨s, hs, m, hm, t, ht, hparam⟩
    have ht_dom : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · exact Or.inr ⟨mkVec3 (-1) m t, ⟨rfl, hm, ht_dom⟩, by simpa using hparam⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact Or.inl (Or.inr ⟨mkVec3 1 m t, ⟨rfl, hm, ht_dom⟩, by simpa using hparam⟩)
      · exfalso
        refine hp_not ⟨mkVec3 s m t, ?_, by simpa using hparam⟩
        rw [mem_oloidSolidOpenBox_iff]
        exact ⟨by simpa using And.intro hs_gt hs_lt, by simpa using hm, by simpa using ht_dom⟩

/-- Every point of `unitOloid` outside `oloidSolidVec '' oloidSolidOpenBox` and outside the open
upper and lower sheet images `oloidSolidParam (±1)` lies on `circle₁` or on one of the five
exceptional hyperplanes $y = 0$, $y = \pm 1$, or $x \pm \sqrt{3}\,y = 3/2$. -/
theorem unitOloid_frontier_case_split {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitOloid)
    (hp_open : p ∉ oloidSolidVec '' oloidSolidOpenBox)
    (hp_plus : ¬ ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam 1 m t = p)
    (hp_minus : ¬ ∃ m ∈ Set.Ioo (0 : ℝ) 1,
      ∃ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam (-1) m t = p) :
    p ∈ circle₁ ∨ p 1 = 0 ∨ p 1 = 1 ∨ p 1 = -1 ∨
      p 0 + Real.sqrt 3 * p 1 = 3 / 2 ∨ p 0 - Real.sqrt 3 * p 1 = 3 / 2 := by
  by_cases hc1 : p ∈ circle₁
  · exact Or.inl hc1
  by_cases hy0 : p 1 = 0
  · exact Or.inr (Or.inl hy0)
  by_cases hy1 : p 1 = 1
  · exact Or.inr (Or.inr (Or.inl hy1))
  by_cases hym1 : p 1 = -1
  · exact Or.inr (Or.inr (Or.inr (Or.inl hym1)))
  by_cases hpos : p 0 + Real.sqrt 3 * p 1 = 3 / 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpos))))
  by_cases hneg : p 0 - Real.sqrt 3 * p 1 = 3 / 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg))))
  have habs_y : |p 1| < 1 := lt_of_le_of_ne (unitOloid_abs_y_le_one hp) fun heq ↦ by
    rcases abs_eq zero_le_one |>.mp heq with h | h
    · exact hy1 h
    · exact hym1 h
  exfalso
  rcases lt_trichotomy (p 1) 0 with hy_lt | hy_eq0 | hy_gt
  · have href_mem : reflectY p ∈ unitOloid := by
      rw [← image_reflectY_unitOloid]
      exact Set.mem_image_of_mem _ hp
    have href_y0 : 0 < (reflectY p) 1 := by simp [hy_lt]
    have href_y1 : (reflectY p) 1 < 1 := by
      simp only [reflectY_apply_one]
      linarith [(abs_lt.mp habs_y).1]
    have href_nc1 : reflectY p ∉ circle₁ := by
      intro hmem
      rw [mem_circle₁_iff] at hmem
      apply hc1
      rw [mem_circle₁_iff]
      simpa [neg_sq] using hmem
    have href_lin : (reflectY p) 0 + Real.sqrt 3 * (reflectY p) 1 ≠ 3 / 2 := by
      simpa [mul_neg, ← sub_eq_add_neg] using hneg
    rcases exists_param_of_pos_y_not_circle₁ href_mem href_y0 href_y1 href_nc1 href_lin with
      ⟨s, hs, m, hm, t, ht, hparam⟩
    have hparam' : oloidSolidParam s m (-t) = p := by
      rw [oloidSolidParam_neg_t, hparam]
      ext i; fin_cases i <;> simp
    have ht_dom : -t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · exact hp_minus ⟨m, hm, -t, ht_dom, hparam'⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hp_plus ⟨m, hm, -t, ht_dom, hparam'⟩
      · refine hp_open ⟨mkVec3 s m (-t), ?_, by simpa using hparam'⟩
        rw [mem_oloidSolidOpenBox_iff]
        exact ⟨by simpa using And.intro hs_gt hs_lt, by simpa using hm, by simpa using ht_dom⟩
  · exact hy0 hy_eq0
  · rcases exists_param_of_pos_y_not_circle₁ hp hy_gt (abs_lt.mp habs_y).2 hc1 hpos with
      ⟨s, hs, m, hm, t, ht, hparam⟩
    have ht_dom : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · exact hp_minus ⟨m, hm, t, ht_dom, hparam⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hp_plus ⟨m, hm, t, ht_dom, hparam⟩
      · refine hp_open ⟨mkVec3 s m t, ?_, by simpa using hparam⟩
        rw [mem_oloidSolidOpenBox_iff]
        exact ⟨by simpa using And.intro hs_gt hs_lt, by simpa using hm, by simpa using ht_dom⟩

/-! ### Injectivity on the open parameter box -/

private lemma deriv_x_slice {y t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi / 3)) :
    HasDerivAt (fun s ↦ -1 / 2 + (1 - y / Real.sin s) / (Real.cos s + 1) -
        y / Real.sin s * Real.cos s)
      (((2 - 3 * (1 - y / Real.sin t)) * Real.cos t + 1) / (Real.sin t * (Real.cos t + 1)))
      t := by
  have ht_icc : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_of_mem_Icc ht_icc).ne'
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hsin_ne : Real.sin t ≠ 0 := hsin_pos.ne'
  have hcos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hsin : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hd_inv : HasDerivAt (fun s ↦ y / Real.sin s) (-(y * Real.cos t) / Real.sin t ^ 2) t := by
    convert (hasDerivAt_const t y).div hsin hsin_ne using 1
    ring
  have hm : HasDerivAt (fun s ↦ 1 - y / Real.sin s)
      (0 - -(y * Real.cos t) / Real.sin t ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hd_inv
  have ht1 := hm.div (hcos.add_const 1) hc1
  have ht2 := hd_inv.mul hcos
  have hadd := ((hasDerivAt_const t (-1 / 2 : ℝ)).add ht1).sub ht2
  refine hadd.congr_deriv ?_
  have hsin2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  field_simp
  rw [hsin2]
  ring

theorem injOn_oloidSolidVec : Set.InjOn oloidSolidVec oloidSolidOpenBox := by
  have hpos_inj : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 3),
      u₁ ∈ oloidSolidOpenBox → u₂ ∈ oloidSolidOpenBox →
      0 < u₁ 2 → 0 < u₂ 2 → oloidSolidVec u₁ = oloidSolidVec u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ ht₁_pos ht₂_pos heq
    rw [mem_oloidSolidOpenBox_iff] at hu₁ hu₂
    have hy : (1 - u₁ 1) * Real.sin (u₁ 2) = (1 - u₂ 1) * Real.sin (u₂ 2) := by
      have := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
      simpa using this
    set y := (1 - u₁ 1) * Real.sin (u₁ 2)
    have hsin1 : 0 < Real.sin (u₁ 2) :=
      Real.sin_pos_of_pos_of_lt_pi ht₁_pos (by linarith [hu₁.2.2.2, Real.pi_pos])
    have hy_pos : 0 < y := mul_pos (sub_pos.mpr hu₁.2.1.2) hsin1
    let D : Set ℝ := {t ∈ Set.Ioo 0 (2 * Real.pi / 3) | y < Real.sin t}
    have hD_conv : Convex ℝ D := by
      intro a ha b hb c d hc hd hcd
      refine ⟨convex_Ioo 0 (2 * Real.pi / 3) ha.1 hb.1 hc hd hcd, ?_⟩
      have hconc := strictConcaveOn_sin_Icc.concaveOn
      have ha_icc : a ∈ Set.Icc 0 Real.pi := ⟨ha.1.1.le, by linarith [ha.1.2, Real.pi_pos]⟩
      have hb_icc : b ∈ Set.Icc 0 Real.pi := ⟨hb.1.1.le, by linarith [hb.1.2, Real.pi_pos]⟩
      have hineq := hconc.2 ha_icc hb_icc hc hd hcd
      have hc_or_hd : 0 < c ∨ 0 < d := by
        rcases eq_or_lt_of_le hc with rfl | hc'
        · exact Or.inr (by linarith)
        · exact Or.inl hc'
      rcases hc_or_hd with hc' | hd'
      · calc
          y = c * y + d * y := by rw [← add_mul, hcd, one_mul]
          _ < c * Real.sin a + d * Real.sin b := by
              nlinarith [ha.2, hb.2]
          _ ≤ Real.sin (c * a + d * b) := by simpa [smul_eq_mul] using hineq
      · calc
          y = c * y + d * y := by rw [← add_mul, hcd, one_mul]
          _ < c * Real.sin a + d * Real.sin b := by
              nlinarith [ha.2, hb.2]
          _ ≤ Real.sin (c * a + d * b) := by simpa [smul_eq_mul] using hineq
    let ξ : ℝ → ℝ := fun t ↦
      -1 / 2 + (1 - y / Real.sin t) / (Real.cos t + 1) - y / Real.sin t * Real.cos t
    have hD_open : IsOpen D :=
      isOpen_Ioo.inter (isOpen_lt continuous_const Real.continuous_sin)
    have hξ_cont : ContinuousOn ξ D := by
      have hsin_cont : ContinuousOn Real.sin D := Real.continuous_sin.continuousOn
      have hcos_cont : ContinuousOn Real.cos D := Real.continuous_cos.continuousOn
      have hsin_ne : ∀ t ∈ D, Real.sin t ≠ 0 := fun t ht ↦
        (Real.sin_pos_of_pos_of_lt_pi ht.1.1 (by linarith [ht.1.2, Real.pi_pos])).ne'
      have hc1_ne : ∀ t ∈ D, Real.cos t + 1 ≠ 0 := fun t ht ↦
        (cos_add_one_pos_of_mem_Icc ⟨by linarith [ht.1.1, Real.pi_pos], ht.1.2.le⟩).ne'
      have hy_div : ContinuousOn (fun t ↦ y / Real.sin t) D :=
        continuousOn_const.div hsin_cont hsin_ne
      exact (continuousOn_const.add
        ((continuousOn_const.sub hy_div).div (hcos_cont.add continuousOn_const) hc1_ne)).sub
        (hy_div.mul hcos_cont)
    have hξ_mono : StrictMonoOn ξ D := by
      refine strictMonoOn_of_deriv_pos hD_conv hξ_cont fun t ht ↦ ?_
      rw [hD_open.interior_eq] at ht
      have hder := deriv_x_slice (y := y) ht.1
      dsimp only [ξ]
      rw [hder.deriv]
      have ht_icc : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
        ⟨by linarith [ht.1.1, Real.pi_pos], ht.1.2.le⟩
      have hc1 : 0 < Real.cos t + 1 := cos_add_one_pos_of_mem_Icc ht_icc
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1.1 (by linarith [ht.1.2, Real.pi_pos])
      set m := 1 - y / Real.sin t
      have hm_pos : 0 < m := sub_pos.mpr ((div_lt_one hsin_pos).mpr ht.2)
      have hm_lt : m < 1 := sub_lt_self _ (div_pos hy_pos hsin_pos)
      have hnum : 0 < (2 - 3 * m) * Real.cos t + 1 := by
        have hcos_gt : -1 / 2 < Real.cos t := (neg_half_lt_cos_of_mem_Ioo
          ⟨by linarith [ht.1.1, Real.pi_pos], ht.1.2⟩).1
        have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
        rcases le_total 0 (Real.cos t) with hc0 | hc0
        · nlinarith
        · nlinarith
      exact div_pos hnum (mul_pos hsin_pos hc1)
    have hu₁_D : u₁ 2 ∈ D := by
      refine ⟨⟨ht₁_pos, hu₁.2.2.2⟩, ?_⟩
      change (1 - u₁ 1) * Real.sin (u₁ 2) < Real.sin (u₁ 2)
      nlinarith [hu₁.2.1.1, hsin1]
    have hu₂_D : u₂ 2 ∈ D := by
      refine ⟨⟨ht₂_pos, hu₂.2.2.2⟩, ?_⟩
      have hsin2 : 0 < Real.sin (u₂ 2) :=
        Real.sin_pos_of_pos_of_lt_pi ht₂_pos (by linarith [hu₂.2.2.2, Real.pi_pos])
      change y < Real.sin (u₂ 2)
      rw [hy]
      nlinarith [hu₂.2.1.1, hsin2]
    have hξ_eq : ξ (u₁ 2) = ξ (u₂ 2) := by
      have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
      simp only [oloidSolidVec_apply, oloidSolidParam_apply_zero] at hx
      have hm1 : 1 - y / Real.sin (u₁ 2) = u₁ 1 := by
        dsimp [y]
        have hne := hsin1.ne'
        field_simp
        ring
      have hm2 : 1 - y / Real.sin (u₂ 2) = u₂ 1 := by
        have hsin2 : 0 < Real.sin (u₂ 2) :=
          Real.sin_pos_of_pos_of_lt_pi ht₂_pos (by linarith [hu₂.2.2.2, Real.pi_pos])
        rw [hy]
        have hne := hsin2.ne'
        field_simp
        ring
      have hsub1 : -(y / Real.sin (u₁ 2) * Real.cos (u₁ 2)) = (u₁ 1 - 1) * Real.cos (u₁ 2) := by
        rw [← neg_mul]
        exact congr_arg (· * Real.cos (u₁ 2)) (by linarith [hm1])
      have hsub2 : -(y / Real.sin (u₂ 2) * Real.cos (u₂ 2)) = (u₂ 1 - 1) * Real.cos (u₂ 2) := by
        rw [← neg_mul]
        exact congr_arg (· * Real.cos (u₂ 2)) (by linarith [hm2])
      dsimp [ξ]
      rw [hm1, hm2]
      linarith [hx, hsub1, hsub2]
    have ht_eq : u₁ 2 = u₂ 2 := hξ_mono.injOn hu₁_D hu₂_D hξ_eq
    have hm_eq : u₁ 1 = u₂ 1 := by
      dsimp [y] at hy
      rw [ht_eq] at hy
      have hsin2 : Real.sin (u₂ 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi ht₂_pos (by linarith [hu₂.2.2.2, Real.pi_pos])).ne'
      have : 1 - u₁ 1 = 1 - u₂ 1 := mul_right_cancel₀ hsin2 hy
      linarith
    have hs_eq : u₁ 0 = u₂ 0 := by
      have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
      simp only [oloidSolidVec_apply, oloidSolidParam_apply_two] at hz
      rw [hm_eq, ht_eq] at hz
      exact mul_right_cancel₀ (oloidZRadius_pos hu₂.2.1.1 hu₂.2.2).ne' hz
    ext i
    fin_cases i <;> assumption
  intro u₁ hu₁ u₂ hu₂ heq
  have hu₁' := hu₁
  have hu₂' := hu₂
  rw [mem_oloidSolidOpenBox_iff] at hu₁' hu₂'
  have hy : (1 - u₁ 1) * Real.sin (u₁ 2) = (1 - u₂ 1) * Real.sin (u₂ 2) := by
    have := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
    simpa using this
  have h1m₁ : 0 < 1 - u₁ 1 := sub_pos.mpr hu₁'.2.1.2
  have h1m₂ : 0 < 1 - u₂ 1 := sub_pos.mpr hu₂'.2.1.2
  rcases lt_trichotomy (u₁ 2) 0 with ht₁ | ht₁ | ht₁
  · have hsin1 : Real.sin (u₁ 2) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht₁)
        (by linarith [hu₁'.2.2.1, Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    have hy_neg : (1 - u₂ 1) * Real.sin (u₂ 2) < 0 := by
      rw [← hy]
      exact mul_neg_of_pos_of_neg h1m₁ hsin1
    have hsin2 : Real.sin (u₂ 2) < 0 := (mul_neg_iff.mp hy_neg).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 h1m₂.not_gt)
    have ht₂ : u₂ 2 < 0 := by
      by_contra hge
      push Not at hge
      have := Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [hu₂'.2.2.2, Real.pi_pos])
      linarith
    let v₁ := mkVec3 (u₁ 0) (u₁ 1) (-u₁ 2)
    let v₂ := mkVec3 (u₂ 0) (u₂ 1) (-u₂ 2)
    have hv₁ : v₁ ∈ oloidSolidOpenBox := by
      rw [mem_oloidSolidOpenBox_iff]
      exact ⟨by simpa [v₁] using hu₁'.1, by simpa [v₁] using hu₁'.2.1,
        ⟨by simpa [v₁] using show -2 * Real.pi / 3 < -u₁ 2 by linarith [hu₁'.2.2.2],
         by simpa [v₁] using show -u₁ 2 < 2 * Real.pi / 3 by linarith [hu₁'.2.2.1]⟩⟩
    have hv₂ : v₂ ∈ oloidSolidOpenBox := by
      rw [mem_oloidSolidOpenBox_iff]
      exact ⟨by simpa [v₂] using hu₂'.1, by simpa [v₂] using hu₂'.2.1,
        ⟨by simpa [v₂] using show -2 * Real.pi / 3 < -u₂ 2 by linarith [hu₂'.2.2.2],
         by simpa [v₂] using show -u₂ 2 < 2 * Real.pi / 3 by linarith [hu₂'.2.2.1]⟩⟩
    have hveq : oloidSolidVec v₁ = oloidSolidVec v₂ := by
      simp only [oloidSolidVec_apply, v₁, v₂, mkVec3_apply_zero, mkVec3_apply_one,
        mkVec3_apply_two, oloidSolidParam_neg_t]
      exact congr_arg reflectY (by simpa [oloidSolidVec_apply] using heq)
    have hv := hpos_inj v₁ v₂ hv₁ hv₂ (by simp [v₁, ht₁]) (by simp [v₂, ht₂]) hveq
    ext i
    fin_cases i
    · simpa [v₁, v₂] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hv
    · simpa [v₁, v₂] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hv
    · have := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hv
      simp only [v₁, v₂, mkVec3_apply_two, neg_inj] at this
      exact this
  · have hy2 : (1 - u₂ 1) * Real.sin (u₂ 2) = 0 := by rw [← hy, ht₁, Real.sin_zero, mul_zero]
    have hsin2 : Real.sin (u₂ 2) = 0 := (mul_eq_zero.mp hy2).resolve_left h1m₂.ne'
    have ht₂ : u₂ 2 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt)
          (by linarith [hu₂'.2.2.1, Real.pi_pos])
        rw [Real.sin_neg, hsin2] at this
        linarith
      · have := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hu₂'.2.2.2, Real.pi_pos])
        linarith
    have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
    simp only [oloidSolidVec_apply, oloidSolidParam_apply_zero, ht₁, ht₂, Real.cos_zero] at hx
    have hm_eq : u₁ 1 = u₂ 1 := by linarith
    have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    simp only [oloidSolidVec_apply, oloidSolidParam_apply_two] at hz
    rw [hm_eq, ht₁, ht₂] at hz
    have hs_eq : u₁ 0 = u₂ 0 :=
      mul_right_cancel₀ (oloidZRadius_pos hu₂'.2.1.1
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne' hz
    ext i
    fin_cases i
    · exact hs_eq
    · exact hm_eq
    · exact ht₁.trans ht₂.symm
  · have hsin1 : 0 < Real.sin (u₁ 2) :=
      Real.sin_pos_of_pos_of_lt_pi ht₁ (by linarith [hu₁'.2.2.2, Real.pi_pos])
    have hy_pos : 0 < (1 - u₂ 1) * Real.sin (u₂ 2) := by rw [← hy]; exact mul_pos h1m₁ hsin1
    have hsin2 : 0 < Real.sin (u₂ 2) := (mul_pos_iff.mp hy_pos).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 h1m₂.not_gt)
    have ht₂ : 0 < u₂ 2 := by
      by_contra hle
      push Not at hle
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (lt_of_le_of_ne hle ?_))
        (by linarith [hu₂'.2.2.1, Real.pi_pos])
      · rw [Real.sin_neg] at this; linarith
      · intro h0; rw [h0, Real.sin_zero] at hsin2; linarith
    exact hpos_inj u₁ u₂ hu₁ hu₂ ht₁ ht₂ heq

end Papers.arxiv_2603_15145
