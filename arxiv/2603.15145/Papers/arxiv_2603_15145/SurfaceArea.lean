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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Papers.arxiv_2603_15145.SolidReduction
public import Papers.arxiv_2603_15145.SurfaceParametrization

import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Papers.arxiv_2603_15145.EllipticIntegrals
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Surface Area and Chart Decomposition of the Unit Oloid

This module proves that the upper and lower parametric sheets $P_\pm(m, t)$ lie on
`frontier unitOloid`, are regular and injective on `oloidParamOpenRect`, have disjoint images,
and cover `frontier unitOloid` up to a 2-dimensional Euclidean Hausdorff null set of eight
1-dimensional curves/segments. It then defines `unitOloidSurfaceArea` intrinsically via
`μHE[2] (frontier unitOloid)`, connects it to `ParametricSurface.surfaceAreaElement` via
`ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement`, proves that
`unitOloidSurfaceArea = 4 * Real.pi`, and records the minor algebraic discrepancy in `paper.tex:186`
where omitting the factor of $2$ on $+1$ lowers the integral to $2\pi \ne 4\pi$.

## Main declarations

* `Papers.arxiv_2603_15145.norm_oloidNormalPlus`,
  `Papers.arxiv_2603_15145.two_mul_norm_oloidNormalPlus`: norm of the upper-shell cross-product
  normal and combined two-sheet area density.
* `Papers.arxiv_2603_15145.oloidParamPlus_mem_frontier_unitOloid`,
  `Papers.arxiv_2603_15145.oloidParamMinus_mem_frontier_unitOloid`: both sheets lie on
  `frontier unitOloid`.
* `Papers.arxiv_2603_15145.injOn_oloidChartPlus`,
  `Papers.arxiv_2603_15145.injOn_oloidChartMinus`,
  `Papers.arxiv_2603_15145.disjoint_oloidChartPlus_oloidChartMinus`,
  `Papers.arxiv_2603_15145.frontier_unitOloid_ae_eq_charts`: regularity, injectivity,
  disjointness, and `μHE[2]`-a.e. coverage of `frontier unitOloid`.
* `Papers.arxiv_2603_15145.unitOloidSurfaceArea`: intrinsic geometric surface area
  `(μHE[2] (frontier unitOloid)).toReal`.
* `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_parametric_integral`,
  `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_trig_integral`,
  `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_four_pi`: `ParametricSurface.Area`
  reduction and proof $A = 4\pi$.
* `Papers.arxiv_2603_15145.integral_appendix_line186_eq_two_pi`,
  `Papers.arxiv_2603_15145.integral_appendix_line186_ne_four_pi`: exact evaluation $2\pi$ and
  refutation ($\ne 4\pi$) of the unmultiplied $+1$ integrand from `paper.tex:186`.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\eqref{eq:para}`, lines 36--49): boundary-sheet identification
    `oloidParamPlus_mem_frontier_unitOloid`, `oloidParamMinus_mem_frontier_unitOloid`, sheet
    injectivity, and `frontier_unitOloid_ae_eq_charts`.
  - Appendix: Area calculation (lines 182--190): `norm_oloidNormalPlus`,
    `unitOloidSurfaceArea`, `unitOloidSurfaceArea_eq_parametric_integral`,
    `unitOloidSurfaceArea_eq_trig_integral`, `unitOloidSurfaceArea_eq_four_pi`, and
    `integral_appendix_line186_ne_four_pi`.

## Formalization Notes

* `paper.tex:186` writes $((4 - 6m)\cos t + 1)$ instead of
  $((4 - 6m)\cos t + 2)$ when distributing the factor $2$ into
  $((2 - 3m)\cos t + 1) / (\cos(t/2)\sqrt{2\cos t + 1})$; the written double integral evaluates
  to $2\pi \ne 4\pi$ (`integral_appendix_line186_eq_two_pi`,
  `integral_appendix_line186_ne_four_pi`), whereas the corrected `+ 2` form yields $4\pi$
  (`unitOloidSurfaceArea_eq_four_pi`).
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory Set Topology
open scoped ENNReal

private lemma cos_two_pi_div_three_area : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma cos_ge_neg_half_area {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : -1 / 2 ≤ Real.cos t := by
  rw [← cos_two_pi_div_three_area]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2
  · rw [← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma two_cos_add_one_pos_area {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < 2 * Real.cos t + 1 := by
  have hpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi0 : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi / 3) < Real.cos t := by
    rcases le_total 0 t with ht0 | ht0
    · exact Real.strictAntiOn_cos ⟨ht0, ht.2.le.trans hpi⟩ ⟨hpi0, hpi⟩ ht.2
    · rw [← Real.cos_neg t]
      exact Real.strictAntiOn_cos ⟨neg_nonneg.mpr ht0, by linarith [ht.1, Real.pi_pos]⟩
        ⟨hpi0, hpi⟩ (by linarith [ht.1])
  linarith [cos_two_pi_div_three_area]

private lemma cos_half_pos_area {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < Real.cos (t / 2) := by
  have hge : 1 / 2 ≤ Real.cos (t / 2) := by
    rw [← Real.cos_pi_div_three]
    rcases le_total 0 (t / 2) with ht0 | ht0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) (by linarith [ht.2])
    · rw [← Real.cos_neg (t / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
        (by linarith [ht.1])
  linarith

private lemma cos_add_one_eq_two_cos_half_sq_area (t : ℝ) :
    Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 := by
  have h : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
  rw [h, Real.cos_two_mul]
  ring

/-- Norm of the cross-product normal vector on the upper shell of the unit oloid. -/
theorem norm_oloidNormalPlus {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    ‖oloidNormalPlus m t‖ =
      ((2 - 3 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : Real.cos t + 1 ≠ 0 := by linarith [cos_ge_neg_half_area (Ioo_subset_Icc_self ht)]
  have hch : 0 < Real.cos (t / 2) := cos_half_pos_area (Ioo_subset_Icc_self ht)
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_area ht
  have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) := Real.sqrt_pos.mpr h2c
  have hnum : 0 ≤ (2 - 3 * m) * Real.cos t + 1 := by
    have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm.2
    have h1c : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
    have h2c1 : 0 ≤ 2 * Real.cos t + 1 := h2c.le
    nlinarith [hm.1]
  have hrhs : 0 ≤
      ((2 - 3 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) :=
    div_nonneg hnum (mul_pos hch hsq).le
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [oloidNormalPlus_apply_zero m ht, oloidNormalPlus_apply_one m ht,
    oloidNormalPlus_apply_two m ht]
  have hch2 : Real.cos (t / 2) ^ 2 = (Real.cos t + 1) / 2 := by
    linarith [cos_add_one_eq_two_cos_half_sq_area t]
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
  have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have h2c_ne : 2 * Real.cos t + 1 ≠ 0 := h2c.ne'
  have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  simp_rw [div_pow, mul_pow, hrt]
  rw [hch2, hsin]
  have hden1 : (2 : ℝ) ^ 2 * ((Real.cos t + 1) / 2) ^ 2 * (2 * Real.cos t + 1) =
      (Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1) := by ring
  have hden2 : (Real.cos t + 1) / 2 * (2 * Real.cos t + 1) ≠ 0 := by positivity
  have hden3 : (Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1) ≠ 0 := by positivity
  rw [hden1]
  have hcomb :
      Real.cos t ^ 2 * ((3 * m - 2) * Real.cos t - 1) ^ 2 /
          ((Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1)) +
        (1 - Real.cos t ^ 2) * ((2 - 3 * m) * Real.cos t + 1) ^ 2 /
          ((Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1)) +
        ((2 - 3 * m) * Real.cos t + 1) ^ 2 / (Real.cos t + 1) ^ 2 =
      (Real.cos t ^ 2 * ((3 * m - 2) * Real.cos t - 1) ^ 2 +
          (1 - Real.cos t ^ 2) * ((2 - 3 * m) * Real.cos t + 1) ^ 2 +
          (2 * Real.cos t + 1) * ((2 - 3 * m) * Real.cos t + 1) ^ 2) /
        ((Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1)) := by
    have hthird : ((2 - 3 * m) * Real.cos t + 1) ^ 2 / (Real.cos t + 1) ^ 2 =
        ((2 * Real.cos t + 1) * ((2 - 3 * m) * Real.cos t + 1) ^ 2) /
          ((Real.cos t + 1) ^ 2 * (2 * Real.cos t + 1)) := by
      rw [div_eq_div_iff hc1_2 hden3]
      ring
    rw [hthird, ← add_div, ← add_div]
  rw [hcomb, div_eq_div_iff hden3 hden2]
  ring

/-- Combined upper- and lower-shell surface area integrand. -/
theorem two_mul_norm_oloidNormalPlus {m t : ℝ} (hm : m ∈ Icc 0 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    2 * ‖oloidNormalPlus m t‖ =
      ((4 - 6 * m) * Real.cos t + 2) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [norm_oloidNormalPlus hm ht]
  ring

/-! ### Frontier membership, chart injectivity, and `μHE[2]`-a.e. coverage -/

private lemma cos_add_one_pos_area {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < Real.cos t + 1 := by
  linarith [cos_ge_neg_half_area ht]

private lemma two_cos_add_one_nonneg_area {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 ≤ 2 * Real.cos t + 1 := by
  linarith [cos_ge_neg_half_area ht]

@[simp]
theorem oloidSolidParam_one (m t : ℝ) : oloidSolidParam 1 m t = oloidParamPlus m t := by
  ext i
  fin_cases i <;>
    simp [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two,
      oloidParamX_def, oloidParamY_def, oloidParamZ_def, oloidZRadius_apply]

@[simp]
theorem oloidSolidParam_neg_one (m t : ℝ) : oloidSolidParam (-1) m t = oloidParamMinus m t := by
  ext i
  fin_cases i <;>
    simp [oloidParamMinus_apply_zero, oloidParamMinus_apply_one, oloidParamMinus_apply_two,
      oloidParamX_def, oloidParamY_def, oloidParamZ_def, oloidZRadius_apply]

/-- Every point on the upper parametric sheet $P_+(m, t)$ lies on the topological boundary of
`unitOloid`. -/
theorem oloidParamPlus_mem_frontier_unitOloid {m t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamPlus m t ∈ frontier unitOloid := by
  rw [isCompact_unitOloid.isClosed.frontier_eq]
  refine ⟨oloidParamPlus_mem_unitOloid hm ht, fun hint ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨r, hr_pos, hr_ball⟩
  let w : EuclideanSpace ℝ (Fin 3) :=
    mkVec3 (-Real.cos t) (Real.sin t) (Real.sqrt (2 * Real.cos t + 1))
  have hc1 : 0 < Real.cos t + 1 := cos_add_one_pos_area ht
  have h2c : 0 ≤ 2 * Real.cos t + 1 := two_cos_add_one_nonneg_area ht
  have hw_sq : ‖w‖ ^ 2 = 2 * (Real.cos t + 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, w, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two,
      Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h2c]
    linarith [Real.cos_sq_add_sin_sq t]
  have hw_pos : 0 < ‖w‖ := by
    have hpos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg w) fun h0 ↦ by rw [← h0] at hpos; norm_num at hpos
  let c : ℝ := r / (2 * ‖w‖)
  have hc_pos : 0 < c := by positivity
  let q : EuclideanSpace ℝ (Fin 3) := oloidParamPlus m t + c • w
  have hq_mem : q ∈ unitOloid := by
    refine hr_ball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - oloidParamPlus m t = c • w := by dsimp [q]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have heq : c * ‖w‖ = r / 2 := by dsimp [c]; field_simp
    rw [heq]
    linarith
  have hq_z_nonneg : 0 ≤ q 2 := by
    simp only [q, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, oloidParamPlus_apply_two,
      mkVec3_apply_two]
    rw [oloidParamZ_def]
    exact add_nonneg (div_nonneg (mul_nonneg hm.1 (Real.sqrt_nonneg _)) hc1.le)
      (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))
  have hhyp := unitOloid_supporting_hyperplane hq_mem ht
  rw [abs_of_nonneg hq_z_nonneg] at hhyp
  have hbase :
      -Real.cos t * oloidParamPlus m t 0 + Real.sin t * oloidParamPlus m t 1 +
          Real.sqrt (2 * Real.cos t + 1) * oloidParamPlus m t 2 =
        1 + (1 / 2) * Real.cos t := by
    simp only [oloidParamPlus_apply_zero, oloidParamPlus_apply_one, oloidParamPlus_apply_two]
    rw [oloidParamX_def, oloidParamY_def, oloidParamZ_def]
    have hc1_ne : Real.cos t + 1 ≠ 0 := hc1.ne'
    have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
    have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    field_simp
    rw [show Real.cos t * 2 + 1 = 2 * Real.cos t + 1 by ring, hrt, hsin]
    ring
  have hstep :
      -Real.cos t * (c * -Real.cos t) + Real.sin t * (c * Real.sin t) +
          Real.sqrt (2 * Real.cos t + 1) * (c * Real.sqrt (2 * Real.cos t + 1)) =
        c * ‖w‖ ^ 2 := by
    have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c
    have hcs := Real.cos_sq_add_sin_sq t
    rw [hw_sq]
    nlinarith
  have hexp :
      -Real.cos t * q 0 + Real.sin t * q 1 + Real.sqrt (2 * Real.cos t + 1) * q 2 =
        1 + (1 / 2) * Real.cos t + c * ‖w‖ ^ 2 := by
    simp only [q, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_apply_zero,
      mkVec3_apply_one, mkVec3_apply_two]
    linear_combination hbase + hstep
  rw [hexp] at hhyp
  have hstrict : 0 < c * ‖w‖ ^ 2 := by positivity
  linarith

/-- Every point on the lower parametric sheet $P_-(m, t)$ lies on the topological boundary of
`unitOloid`. -/
theorem oloidParamMinus_mem_frontier_unitOloid {m t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidParamMinus m t ∈ frontier unitOloid := by
  have himg : reflectZ.toHomeomorph '' frontier unitOloid = frontier unitOloid := by
    have hrz : reflectZ.toHomeomorph '' unitOloid = unitOloid := image_reflectZ_unitOloid
    rw [reflectZ.toHomeomorph.image_frontier, hrz]
  have hmem : oloidParamMinus m t = reflectZ.toHomeomorph (oloidParamPlus m t) := by
    ext i
    fin_cases i <;> simp [reflectZ_apply]
  rw [hmem, ← himg]
  exact Set.mem_image_of_mem _ (oloidParamPlus_mem_frontier_unitOloid hm ht)

theorem surfaceAreaElement_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.surfaceAreaElement oloidChartPlus ξ =
      ((2 - 3 * ξ 0) * Real.cos (ξ 1) + 1) /
        (Real.cos (ξ 1 / 2) * Real.sqrt (2 * Real.cos (ξ 1) + 1)) := by
  rw [ParametricSurface.surfaceAreaElement_def, normalCross_oloidChartPlus hξ]
  rw [mem_oloidParamOpenRect_iff] at hξ
  exact norm_oloidNormalPlus (Ioo_subset_Icc_self hξ.1) hξ.2

theorem surfaceAreaElement_oloidChartMinus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.surfaceAreaElement oloidChartMinus ξ =
      ParametricSurface.surfaceAreaElement oloidChartPlus ξ := by
  rw [oloidChartMinus_eq_reflectZ_comp]
  exact ParametricSurface.surfaceAreaElement_comp_linearIsometryEquiv reflectZ
    (differentiableAt_oloidChartPlus hξ)

theorem surfaceAreaElement_oloidChartPlus_pos {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    0 < ParametricSurface.surfaceAreaElement oloidChartPlus ξ := by
  rw [surfaceAreaElement_oloidChartPlus hξ]
  rw [mem_oloidParamOpenRect_iff] at hξ
  have hch : 0 < Real.cos (ξ 1 / 2) := cos_half_pos_area (Ioo_subset_Icc_self hξ.2)
  have h2c : 0 < 2 * Real.cos (ξ 1) + 1 := two_cos_add_one_pos_area hξ.2
  have hsq : 0 < Real.sqrt (2 * Real.cos (ξ 1) + 1) := Real.sqrt_pos.mpr h2c
  have hnum : 0 < (2 - 3 * ξ 0) * Real.cos (ξ 1) + 1 := by
    have hc_le : Real.cos (ξ 1) ≤ 1 := Real.cos_le_one _
    rcases le_total 0 (Real.cos (ξ 1)) with hc0 | hc0
    · rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
      · rw [← hc_eq]; norm_num
      · have hprod : 0 < 3 * (1 - ξ 0) * Real.cos (ξ 1) :=
          mul_pos (mul_pos (by norm_num) (sub_pos.mpr hξ.1.2)) hc_pos
        linarith
    · nlinarith [hξ.1.1]
  exact div_pos hnum (mul_pos hch hsq)

theorem surfaceAreaElement_oloidChartPlus_ne_zero {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.surfaceAreaElement oloidChartPlus ξ ≠ 0 :=
  (surfaceAreaElement_oloidChartPlus_pos hξ).ne'

theorem surfaceAreaElement_oloidChartMinus_ne_zero {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.surfaceAreaElement oloidChartMinus ξ ≠ 0 := by
  rw [surfaceAreaElement_oloidChartMinus hξ]
  exact surfaceAreaElement_oloidChartPlus_ne_zero hξ

theorem injOn_oloidChartPlus : Set.InjOn oloidChartPlus oloidParamOpenRect := by
  intro ξ hξ η hη heq
  rw [mem_oloidParamOpenRect_iff] at hξ hη
  let u := mkVec3 (1 / 2 : ℝ) (ξ 0) (ξ 1)
  let v := mkVec3 (1 / 2 : ℝ) (η 0) (η 1)
  have hu : u ∈ oloidSolidOpenBox := by
    rw [mem_oloidSolidOpenBox_iff]
    simp only [u, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    exact ⟨⟨by norm_num, by norm_num⟩, hξ.1, hξ.2⟩
  have hv : v ∈ oloidSolidOpenBox := by
    rw [mem_oloidSolidOpenBox_iff]
    simp only [v, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    exact ⟨⟨by norm_num, by norm_num⟩, hη.1, hη.2⟩
  have h0 : oloidSolidVec u 0 = oloidSolidVec v 0 := by
    simpa [u, v, oloidChartPlus_def, oloidParamPlus_apply_zero, oloidSolidVec_apply,
      oloidSolidParam_apply_zero, oloidParamX_def] using
      congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
  have h1 : oloidSolidVec u 1 = oloidSolidVec v 1 := by
    simpa [u, v, oloidChartPlus_def, oloidParamPlus_apply_one, oloidSolidVec_apply,
      oloidSolidParam_apply_one, oloidParamY_def] using
      congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
  have h2 : oloidSolidVec u 2 = oloidSolidVec v 2 := by
    have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    have hz' : oloidParamZ (ξ 0) (ξ 1) = oloidParamZ (η 0) (η 1) := by
      simpa [oloidChartPlus_def, oloidParamPlus_apply_two] using hz
    simp only [u, v, oloidSolidVec_apply, oloidSolidParam_apply_two, mkVec3_apply_zero,
      mkVec3_apply_one, mkVec3_apply_two, oloidZRadius_apply]
    rw [← oloidParamZ_def, ← oloidParamZ_def, hz']
  have huv : oloidSolidVec u = oloidSolidVec v := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have heqv := injOn_oloidSolidVec hu hv huv
  have hm_eq : ξ 0 = η 0 := by
    simpa [u, v] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heqv
  have ht_eq : ξ 1 = η 1 := by
    simpa [u, v] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heqv
  ext i
  fin_cases i
  · exact hm_eq
  · exact ht_eq

theorem injOn_oloidChartMinus : Set.InjOn oloidChartMinus oloidParamOpenRect := by
  intro ξ hξ η hη heq
  apply injOn_oloidChartPlus hξ hη
  exact reflectZ.injective (by simpa [oloidChartMinus_eq_reflectZ_comp] using heq)

theorem disjoint_oloidChartPlus_oloidChartMinus :
    Disjoint (oloidChartPlus '' oloidParamOpenRect) (oloidChartMinus '' oloidParamOpenRect) := by
  rw [Set.disjoint_left]
  rintro p ⟨ξ, hξ, rfl⟩ ⟨η, hη, heq⟩
  rw [mem_oloidParamOpenRect_iff] at hξ hη
  have hpos : 0 < oloidChartPlus ξ 2 := by
    simp only [oloidChartPlus_def, oloidParamPlus_apply_two, oloidParamZ_def]
    exact div_pos (mul_pos hξ.1.1 (Real.sqrt_pos.mpr (two_cos_add_one_pos_area hξ.2)))
      (cos_add_one_pos_area (Ioo_subset_Icc_self hξ.2))
  have hneg : oloidChartMinus η 2 < 0 := by
    simp only [oloidChartMinus_def, oloidParamMinus_apply_two, oloidParamZ_def, neg_lt_zero]
    exact div_pos (mul_pos hη.1.1 (Real.sqrt_pos.mpr (two_cos_add_one_pos_area hη.2)))
      (cos_add_one_pos_area (Ioo_subset_Icc_self hη.2))
  linarith [congr_arg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) heq]

/-- Two-chart atlas indexing the upper (`0`) and lower (`1`) parametric sheets of `unitOloid`. -/
noncomputable def oloidChart : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  ![oloidChartPlus, oloidChartMinus]

@[simp]
theorem oloidChart_zero : oloidChart 0 = oloidChartPlus := by
  unfold oloidChart; rfl

@[simp]
theorem oloidChart_one : oloidChart 1 = oloidChartMinus := by
  unfold oloidChart; rfl

private lemma euclideanHausdorffMeasure_two_image_eq_zero
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {K : NNReal} (hf : LipschitzWith K f) (s : Set ℝ) :
    μHE[2] (f '' s) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  have hdim : (μH[(2 : ℝ)] : Measure ℝ) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (E := ℝ) (d := 2) (by norm_num [Module.finrank_self])
  have hle : μH[(2 : ℝ)] (f '' s) ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * μH[(2 : ℝ)] s :=
    hf.hausdorffMeasure_image_le (by norm_num) s
  rw [hdim, FunLike.coe_zero, Pi.zero_apply, mul_zero] at hle
  exact le_antisymm hle zero_le

private lemma lipschitzWith_affineLine (p₀ v : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith ‖v‖₊ (fun r : ℝ ↦ p₀ + r • v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro r₁ r₂
  have hsub : (p₀ + r₁ • v) - (p₀ + r₂ • v) = (r₁ - r₂) • v := by
    rw [sub_smul]
    abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm, coe_nnNorm]

private lemma lipschitzWith_circle₁_trig :
    LipschitzWith 2 (fun θ : ℝ ↦ mkVec3 (-1 / 2 + Real.cos θ) (Real.sin θ) 0) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro θ₁ θ₂
  have hsq : dist (mkVec3 (-1 / 2 + Real.cos θ₁) (Real.sin θ₁) 0)
      (mkVec3 (-1 / 2 + Real.cos θ₂) (Real.sin θ₂) 0) ^ 2 ≤
      (2 * dist θ₁ θ₂) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, mkVec3_apply_zero, mkVec3_apply_one,
      mkVec3_apply_two, Real.norm_eq_abs, sq_abs, sub_zero, zero_pow two_ne_zero, add_zero]
    have hc : |Real.cos θ₁ - Real.cos θ₂| ≤ dist θ₁ θ₂ := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
    have hs : |Real.sin θ₁ - Real.sin θ₂| ≤ dist θ₁ θ₂ := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
    have hc2 : (-1 / 2 + Real.cos θ₁ - (-1 / 2 + Real.cos θ₂)) ^ 2 ≤ dist θ₁ θ₂ ^ 2 := by
      rw [show -1 / 2 + Real.cos θ₁ - (-1 / 2 + Real.cos θ₂) =
          Real.cos θ₁ - Real.cos θ₂ by ring, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hs2 : (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤ dist θ₁ θ₂ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hd0 : 0 ≤ dist θ₁ θ₂ ^ 2 := sq_nonneg _
    linarith only [hc2, hs2, hd0]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by norm_num) dist_nonneg)).2

private lemma euclideanHausdorffMeasure_two_circle₁_eq_zero : μHE[2] circle₁ = 0 := by
  have hsub : circle₁ ⊆ (fun θ : ℝ ↦ mkVec3 (-1 / 2 + Real.cos θ) (Real.sin θ) 0) '' univ := by
    intro p hp
    rw [mem_circle₁_iff] at hp
    let z : ℂ := ⟨p 0 + 1 / 2, p 1⟩
    have hnsq : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      simpa [z, sq] using hp.1
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.normSq_eq_norm_sq] at hnsq; exact hnsq
      nlinarith [norm_nonneg z]
    have hz : z ≠ 0 := fun h ↦ by simp [h] at hnorm
    refine ⟨z.arg, mem_univ _, ?_⟩
    have hcos : Real.cos z.arg = p 0 + 1 / 2 := by
      rw [Complex.cos_arg hz, hnorm, div_one]
    have hsin : Real.sin z.arg = p 1 := by
      rw [Complex.sin_arg, hnorm, div_one]
    ext i
    fin_cases i
    · simp [hcos]; ring
    · simp [hsin]
    · simp [hp.2]
  exact measure_mono_null hsub (euclideanHausdorffMeasure_two_image_eq_zero
    lipschitzWith_circle₁_trig univ)

private lemma euclideanHausdorffMeasure_two_circle₂_eq_zero : μHE[2] circle₂ = 0 := by
  have hsub : circle₂ ⊆ swapCirclesIso '' circle₁ := by
    intro p hp
    refine ⟨swapCirclesIso p, ?_, ?_⟩
    · rw [mem_circle₁_iff]
      rw [mem_circle₂_iff] at hp
      simp only [swapCirclesIso_apply_zero, swapCirclesIso_apply_one, swapCirclesIso_apply_two]
      have hsq : (-p 0 + 1 / 2) ^ 2 = (p 0 - 1 / 2) ^ 2 := by ring
      exact ⟨by linarith [hp.1, hsq], hp.2⟩
    · ext i
      fin_cases i <;> simp
  have hlip : LipschitzOnWith 1 (swapCirclesIso : EuclideanSpace ℝ (Fin 3) → _) circle₁ :=
    swapCirclesIso.isometry.lipschitzWith.lipschitzOnWith
  have hle := hlip.euclideanHausdorffMeasure_image_le 2
  rw [euclideanHausdorffMeasure_two_circle₁_eq_zero, mul_zero] at hle
  exact measure_mono_null hsub (le_antisymm hle zero_le)

private lemma euclideanHausdorffMeasure_two_subset_affine_eq_zero
    (p₀ v : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ p ∈ S, ∃ r : ℝ, p₀ + r • v = p) : μHE[2] S = 0 := by
  have hsub : S ⊆ (fun r : ℝ ↦ p₀ + r • v) '' univ := fun p hp ↦ by
    rcases hS p hp with ⟨r, hr⟩
    exact ⟨r, mem_univ _, hr⟩
  exact measure_mono_null hsub
    (euclideanHausdorffMeasure_two_image_eq_zero (lipschitzWith_affineLine p₀ v) univ)

/-- The union of the two open chart images agrees `μHE[2]`-almost everywhere with
`frontier unitOloid`. -/
theorem frontier_unitOloid_ae_eq_charts :
    frontier unitOloid =ᵐ[μHE[2]]
      (oloidChartPlus '' oloidParamOpenRect) ∪ (oloidChartMinus '' oloidParamOpenRect) := by
  have hsub :
      (oloidChartPlus '' oloidParamOpenRect) ∪ (oloidChartMinus '' oloidParamOpenRect) ⊆
        frontier unitOloid := by
    rintro p (⟨ξ, hξ, rfl⟩ | ⟨ξ, hξ, rfl⟩) <;>
      rw [mem_oloidParamOpenRect_iff] at hξ
    · rw [oloidChartPlus_def]
      exact oloidParamPlus_mem_frontier_unitOloid (Ioo_subset_Icc_self hξ.1)
        (Ioo_subset_Icc_self hξ.2)
    · rw [oloidChartMinus_def]
      exact oloidParamMinus_mem_frontier_unitOloid (Ioo_subset_Icc_self hξ.1)
        (Ioo_subset_Icc_self hξ.2)
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · let L₁ := {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ 2 ∧ p 1 = 1 ∧ p 2 = 0}
    let L₂ := {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ 2 ∧ p 1 = -1 ∧ p 2 = 0}
    let L₃ := {p : EuclideanSpace ℝ (Fin 3) |
      |p 1| ≤ 2 ∧ p 0 + Real.sqrt 3 * p 1 = 3 / 2 ∧ p 2 = 0}
    let L₄ := {p : EuclideanSpace ℝ (Fin 3) |
      |p 1| ≤ 2 ∧ p 0 - Real.sqrt 3 * p 1 = 3 / 2 ∧ p 2 = 0}
    let L₅ := {p : EuclideanSpace ℝ (Fin 3) |
      p 1 = 0 ∧ p 0 ∈ Icc (-3 / 2 : ℝ) 0 ∧ Real.sqrt 3 * p 2 = p 0 + 3 / 2}
    let L₆ := {p : EuclideanSpace ℝ (Fin 3) |
      p 1 = 0 ∧ p 0 ∈ Icc (-3 / 2 : ℝ) 0 ∧ -Real.sqrt 3 * p 2 = p 0 + 3 / 2}
    have hdiff_sub :
        frontier unitOloid \
            ((oloidChartPlus '' oloidParamOpenRect) ∪ (oloidChartMinus '' oloidParamOpenRect)) ⊆
          circle₁ ∪ circle₂ ∪ L₁ ∪ L₂ ∪ L₃ ∪ L₄ ∪ L₅ ∪ L₆ := by
      intro p ⟨hp_f, hp_n⟩
      have hp_plus : ¬ ∃ m ∈ Ioo (0 : ℝ) 1,
          ∃ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam 1 m t = p := by
        rintro ⟨m, hm, t, ht, rfl⟩
        apply hp_n
        refine Or.inl ⟨EuclideanGeometry.planarPoint m t, ?_, ?_⟩
        · simp only [mem_oloidParamOpenRect_iff, EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          exact ⟨hm, ht⟩
        · simp [oloidChartPlus_def]
      have hp_minus : ¬ ∃ m ∈ Ioo (0 : ℝ) 1,
          ∃ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), oloidSolidParam (-1) m t = p := by
        rintro ⟨m, hm, t, ht, rfl⟩
        apply hp_n
        refine Or.inr ⟨EuclideanGeometry.planarPoint m t, ?_, ?_⟩
        · simp only [mem_oloidParamOpenRect_iff, EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          exact ⟨hm, ht⟩
        · simp [oloidChartMinus_def]
      rcases unitOloid_frontier_decomp hp_f hp_plus hp_minus with
          h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hL₁ : μHE[2] L₁ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 0 1 0) (mkVec3 1 0 0) L₁ fun p hp ↦ ⟨p 0, by
      ext i; fin_cases i <;> simp [hp.2.1, hp.2.2]⟩
    have hL₂ : μHE[2] L₂ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 0 (-1) 0) (mkVec3 1 0 0) L₂ fun p hp ↦ ⟨p 0, by
      ext i; fin_cases i <;> simp [hp.2.1, hp.2.2]⟩
    have hL₃ : μHE[2] L₃ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 (3 / 2) 0 0) (mkVec3 (-Real.sqrt 3) 1 0) L₃ fun p hp ↦ ⟨p 1, by
      ext i; fin_cases i <;> simp [hp.2.2]; linarith [hp.2.1]⟩
    have hL₄ : μHE[2] L₄ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 (3 / 2) 0 0) (mkVec3 (Real.sqrt 3) 1 0) L₄ fun p hp ↦ ⟨p 1, by
      ext i; fin_cases i <;> simp [hp.2.2]; linarith [hp.2.1]⟩
    have hL₅ : μHE[2] L₅ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 (-3 / 2) 0 0) (mkVec3 (Real.sqrt 3) 0 1) L₅ fun p hp ↦ ⟨p 2, by
      ext i; fin_cases i <;> simp [hp.1]; linarith [hp.2.2]⟩
    have hL₆ : μHE[2] L₆ = 0 := euclideanHausdorffMeasure_two_subset_affine_eq_zero
        (mkVec3 (-3 / 2) 0 0) (mkVec3 (-Real.sqrt 3) 0 1) L₆ fun p hp ↦ ⟨p 2, by
      ext i; fin_cases i <;> simp [hp.1]; linarith [hp.2.2]⟩
    have hunion :
        μHE[2] (circle₁ ∪ circle₂ ∪ L₁ ∪ L₂ ∪ L₃ ∪ L₄ ∪ L₅ ∪ L₆) = 0 :=
      measure_union_null (measure_union_null (measure_union_null (measure_union_null
        (measure_union_null (measure_union_null (measure_union_null
          euclideanHausdorffMeasure_two_circle₁_eq_zero
          euclideanHausdorffMeasure_two_circle₂_eq_zero) hL₁) hL₂) hL₃) hL₄) hL₅) hL₆
    exact measure_mono_null hdiff_sub hunion
  · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-- Indexed chart-atlas version of `frontier_unitOloid_ae_eq_charts`. -/
theorem frontier_unitOloid_ae_eq_iUnion :
    frontier unitOloid =ᵐ[μHE[2]] ⋃ j : Fin 2, oloidChart j '' oloidParamOpenRect := by
  have hi : (⋃ j : Fin 2, oloidChart j '' oloidParamOpenRect) =
      (oloidChartPlus '' oloidParamOpenRect) ∪ (oloidChartMinus '' oloidParamOpenRect) := by
    ext p
    simp [Fin.exists_fin_two]
  rw [hi]
  exact frontier_unitOloid_ae_eq_charts

private lemma integrableOn_norm_oloidNormalPlus_prod :
    IntegrableOn
      (fun q : ℝ × ℝ ↦ ParametricSurface.surfaceAreaElement oloidChartPlus
        (EuclideanGeometry.planarPoint q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let F : ℝ × ℝ → ℝ := fun q ↦
    ParametricSurface.surfaceAreaElement oloidChartPlus (EuclideanGeometry.planarPoint q.1 q.2)
  have hrect : ∀ q ∈ M ×ˢ T,
      EuclideanGeometry.planarPoint q.1 q.2 ∈ oloidParamOpenRect := by
    intro q hq
    rw [mem_oloidParamOpenRect_iff, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one]
    exact hq
  have hcont_rhs : ContinuousOn
      (fun p : ℝ × ℝ ↦ ((2 - 3 * p.1) * Real.cos p.2 + 1) /
        (Real.cos (p.2 / 2) * Real.sqrt (2 * Real.cos p.2 + 1))) (M ×ˢ T) := by
    have hm : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hch : Continuous (fun p : ℝ × ℝ ↦ Real.cos (p.2 / 2)) :=
      Real.continuous_cos.comp (continuous_snd.div_const 2)
    have hsq : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2 + 1)) :=
      Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
    refine (((((continuous_const.sub (continuous_const.mul hm)).mul hc).add
      continuous_const).continuousOn).div (hch.mul hsq).continuousOn ?_)
    intro p hp
    exact mul_ne_zero (cos_half_pos_area (Ioo_subset_Icc_self hp.2)).ne'
      (Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_area hp.2))
  have hcont : ContinuousOn F (M ×ˢ T) := by
    refine hcont_rhs.congr fun q hq ↦ ?_
    dsimp [F]
    rw [surfaceAreaElement_oloidChartPlus (hrect q hq),
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have hbnd : ∀ q ∈ M ×ˢ T, ‖F q‖ ≤ 8 * (1 / Real.sqrt (2 * Real.cos q.2 + 1)) := by
    intro q hq
    rcases hq with ⟨hm, ht⟩
    dsimp [F]
    rw [abs_of_nonneg (ParametricSurface.surfaceAreaElement_nonneg _ _),
      surfaceAreaElement_oloidChartPlus (hrect q ⟨hm, ht⟩),
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    have hnum : (2 - 3 * q.1) * Real.cos q.2 + 1 ≤ 4 := by
      have h1 : |2 - 3 * q.1| ≤ 2 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have h2 : |Real.cos q.2| ≤ 1 := Real.abs_cos_le_one q.2
      have hprod : (2 - 3 * q.1) * Real.cos q.2 ≤ 2 * 1 := by
        calc
          (2 - 3 * q.1) * Real.cos q.2 ≤ |(2 - 3 * q.1) * Real.cos q.2| := le_abs_self _
          _ = |2 - 3 * q.1| * |Real.cos q.2| := abs_mul _ _
          _ ≤ 2 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      linarith
    have hch : 1 / 2 ≤ Real.cos (q.2 / 2) := by
      rw [← Real.cos_pi_div_three]
      rcases le_total 0 (q.2 / 2) with ht0 | ht0
      · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
          (by linarith [ht.2])
      · rw [← Real.cos_neg (q.2 / 2)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
          (by linarith [ht.1])
    have hsq : 0 < Real.sqrt (2 * Real.cos q.2 + 1) :=
      Real.sqrt_pos.mpr (two_cos_add_one_pos_area ht)
    have hinv : 1 / (Real.cos (q.2 / 2) * Real.sqrt (2 * Real.cos q.2 + 1)) ≤
        2 * (1 / Real.sqrt (2 * Real.cos q.2 + 1)) := by
      calc
        1 / (Real.cos (q.2 / 2) * Real.sqrt (2 * Real.cos q.2 + 1))
          ≤ 1 / ((1 / 2) * Real.sqrt (2 * Real.cos q.2 + 1)) := by gcongr
        _ = 2 * (1 / Real.sqrt (2 * Real.cos q.2 + 1)) := by ring
    calc
      ((2 - 3 * q.1) * Real.cos q.2 + 1) /
          (Real.cos (q.2 / 2) * Real.sqrt (2 * Real.cos q.2 + 1))
        ≤ 4 / (Real.cos (q.2 / 2) * Real.sqrt (2 * Real.cos q.2 + 1)) :=
          div_le_div_of_nonneg_right hnum (mul_pos (by linarith) hsq).le
      _ = 4 * (1 / (Real.cos (q.2 / 2) * Real.sqrt (2 * Real.cos q.2 + 1))) := by ring
      _ ≤ 4 * (2 * (1 / Real.sqrt (2 * Real.cos q.2 + 1))) := by gcongr
      _ = 8 * (1 / Real.sqrt (2 * Real.cos q.2 + 1)) := by ring
  have h1 : Integrable (fun _ : ℝ ↦ (8 : ℝ)) (volume.restrict M) :=
    integrableOn_const (by simp [M, Real.volume_Ioo])
  have h2 : Integrable (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.cos t + 1)) (volume.restrict T) :=
    integrableOn_inv_sqrt_two_cos_add_one.mono_set Ioo_subset_Ioc_self
  have hdom : Integrable (fun q : ℝ × ℝ ↦ (8 : ℝ) * (1 / Real.sqrt (2 * Real.cos q.2 + 1)))
      ((volume.restrict M).prod (volume.restrict T)) :=
    h1.mul_prod h2
  have hm_int : Integrable F ((volume.restrict M).prod (volume.restrict T)) := by
    refine hdom.mono' ?_ ?_
    · have hae : AEStronglyMeasurable F (volume.restrict (M ×ˢ T)) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hae
    · have hmem : ∀ᵐ q ∂((volume.restrict M).prod (volume.restrict T)), q ∈ M ×ˢ T := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with q hq
      exact hbnd q hq
  simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hm_int

theorem integrableOn_surfaceAreaElement_oloidChartPlus :
    IntegrableOn (ParametricSurface.surfaceAreaElement oloidChartPlus) oloidParamOpenRect := by
  let s : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  have hpre : EuclideanGeometry.planarMeasurableEquiv ⁻¹' s = oloidParamOpenRect := by
    ext ξ
    simp [s, mem_oloidParamOpenRect_iff]
  have hf_eq : ParametricSurface.surfaceAreaElement oloidChartPlus =
      (fun q : ℝ × ℝ ↦ ParametricSurface.surfaceAreaElement oloidChartPlus
        (EuclideanGeometry.planarPoint q.1 q.2)) ∘
        EuclideanGeometry.planarMeasurableEquiv := by
    ext ξ
    simp
  rw [← hpre, hf_eq]
  exact (EuclideanGeometry.volume_preserving_planarMeasurableEquiv.integrableOn_comp_preimage
    EuclideanGeometry.planarMeasurableEquiv.measurableEmbedding).mpr
    (by simpa only [Measure.volume_eq_prod] using integrableOn_norm_oloidNormalPlus_prod)

/-- Intrinsic geometric surface area of the unit oloid, defined via the 2-dimensional Euclidean
Hausdorff measure `μHE[2]` of `frontier unitOloid`. -/
noncomputable def unitOloidSurfaceArea : ℝ :=
  (μHE[2] (frontier unitOloid)).toReal

theorem unitOloidSurfaceArea_def :
    unitOloidSurfaceArea = (μHE[2] (frontier unitOloid)).toReal := by
  unfold unitOloidSurfaceArea; rfl

/-- The 2-dimensional Euclidean Hausdorff measure of `frontier unitOloid` equals twice the lower
Lebesgue integral of `ParametricSurface.surfaceAreaElement oloidChartPlus` over
`oloidParamOpenRect`. -/
theorem euclideanHausdorffMeasure_frontier_unitOloid_eq_lintegral :
    μHE[2] (frontier unitOloid) =
      2 * ∫⁻ ξ in oloidParamOpenRect,
        ENNReal.ofReal (ParametricSurface.surfaceAreaElement oloidChartPlus ξ) := by
  have hm_plus : MeasurableSet (oloidChartPlus '' oloidParamOpenRect) :=
    measurableSet_oloidParamOpenRect.image_of_continuousOn_injOn
      (fun ξ hξ ↦ (differentiableAt_oloidChartPlus hξ).continuousAt.continuousWithinAt)
      injOn_oloidChartPlus
  have hm_minus : MeasurableSet (oloidChartMinus '' oloidParamOpenRect) :=
    measurableSet_oloidParamOpenRect.image_of_continuousOn_injOn
      (fun ξ hξ ↦ (differentiableAt_oloidChartMinus hξ).continuousAt.continuousWithinAt)
      injOn_oloidChartMinus
  rw [measure_congr frontier_unitOloid_ae_eq_charts,
    measure_union disjoint_oloidChartPlus_oloidChartMinus hm_minus,
    ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
      measurableSet_oloidParamOpenRect (fun _ hξ ↦ differentiableAt_oloidChartPlus hξ)
      (fun _ hξ ↦ surfaceAreaElement_oloidChartPlus_ne_zero hξ) injOn_oloidChartPlus,
    ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
      measurableSet_oloidParamOpenRect (fun _ hξ ↦ differentiableAt_oloidChartMinus hξ)
      (fun _ hξ ↦ surfaceAreaElement_oloidChartMinus_ne_zero hξ) injOn_oloidChartMinus]
  have hminus :
      ∫⁻ ξ in oloidParamOpenRect,
          ENNReal.ofReal (ParametricSurface.surfaceAreaElement oloidChartMinus ξ) =
        ∫⁻ ξ in oloidParamOpenRect,
          ENNReal.ofReal (ParametricSurface.surfaceAreaElement oloidChartPlus ξ) := by
    refine setLIntegral_congr_fun measurableSet_oloidParamOpenRect fun ξ hξ ↦ ?_
    rw [surfaceAreaElement_oloidChartMinus hξ]
  rw [hminus, two_mul]

/-- Reduction of the intrinsic Hausdorff surface area `unitOloidSurfaceArea` to the
`ParametricSurface.surfaceAreaElement` integral over `oloidParamOpenRect`. -/
theorem unitOloidSurfaceArea_eq_parametric_integral :
    unitOloidSurfaceArea =
      ∫ ξ in oloidParamOpenRect, 2 * ParametricSurface.surfaceAreaElement oloidChartPlus ξ := by
  rw [unitOloidSurfaceArea_def, euclideanHausdorffMeasure_frontier_unitOloid_eq_lintegral]
  have hnn : 0 ≤ᵐ[volume.restrict oloidParamOpenRect]
      ParametricSurface.surfaceAreaElement oloidChartPlus :=
    Eventually.of_forall fun ξ ↦ ParametricSurface.surfaceAreaElement_nonneg oloidChartPlus ξ
  have hmul2 :
      (2 : ℝ≥0∞) * ENNReal.ofReal
          (∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement oloidChartPlus ξ) =
        ENNReal.ofReal
          (2 * ∫ ξ in oloidParamOpenRect,
            ParametricSurface.surfaceAreaElement oloidChartPlus ξ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_surfaceAreaElement_oloidChartPlus hnn,
    hmul2, ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_oloidParamOpenRect fun ξ _ ↦
        ParametricSurface.surfaceAreaElement_nonneg oloidChartPlus ξ)),
    integral_const_mul]

/-- Two-chart sum expression for `unitOloidSurfaceArea` via `oloidChart`. -/
theorem unitOloidSurfaceArea_eq_chart_sum :
    unitOloidSurfaceArea =
      ∑ j : Fin 2,
        ∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement (oloidChart j) ξ := by
  rw [unitOloidSurfaceArea_eq_parametric_integral, Fin.sum_univ_two, oloidChart_zero,
    oloidChart_one, integral_const_mul]
  have hminus :
      ∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement oloidChartMinus ξ =
        ∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement oloidChartPlus ξ := by
    refine setIntegral_congr_fun measurableSet_oloidParamOpenRect fun ξ hξ ↦ ?_
    rw [surfaceAreaElement_oloidChartMinus hξ]
  rw [hminus, two_mul]

/-- Conversion from the 2D chart pullback `unitOloidSurfaceArea` to the iterated double integral
of Appendix Eq. (185). -/
theorem unitOloidSurfaceArea_eq_double_integral :
    unitOloidSurfaceArea =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * ∫ m in (0 : ℝ)..1, ‖oloidNormalPlus m t‖ := by
  rw [unitOloidSurfaceArea_eq_parametric_integral, integral_const_mul]
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let G : ℝ → ℝ → ℝ := fun m t ↦
    ParametricSurface.surfaceAreaElement oloidChartPlus (EuclideanGeometry.planarPoint m t)
  have hpre : EuclideanGeometry.planarMeasurableEquiv ⁻¹' (M ×ˢ T) = oloidParamOpenRect := by
    ext ξ
    simp [M, T, mem_oloidParamOpenRect_iff]
  have hcov :
      ∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement oloidChartPlus ξ =
        ∫ q in M ×ˢ T, G q.1 q.2 := by
    have hs := EuclideanGeometry.volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
      EuclideanGeometry.planarMeasurableEquiv.measurableEmbedding
      (fun q : ℝ × ℝ ↦ G q.1 q.2) (M ×ˢ T)
    have hcongr :
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            ParametricSurface.surfaceAreaElement oloidChartPlus ξ) =
          fun ξ ↦ G (EuclideanGeometry.planarMeasurableEquiv ξ).1
            (EuclideanGeometry.planarMeasurableEquiv ξ).2 := by
      ext ξ
      simp [G]
    rw [← hpre, hcongr]
    simpa only [Measure.volume_eq_prod] using hs
  have hint : Integrable (fun q : ℝ × ℝ ↦ G q.1 q.2)
      ((volume.restrict M).prod (volume.restrict T)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integrableOn_norm_oloidNormalPlus_prod
  have hswap : ∫ q in M ×ˢ T, G q.1 q.2 = ∫ t in T, ∫ m in M, G m t := by
    have h1 : ∫ q : ℝ × ℝ, G q.1 q.2 ∂((volume.restrict M).prod (volume.restrict T)) =
        ∫ t in T, ∫ m in M, G m t := integral_prod_symm (fun q : ℝ × ℝ ↦ G q.1 q.2) hint
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using h1
  have hG_eq : ∀ t ∈ T, ∀ m ∈ M, G m t = ‖oloidNormalPlus m t‖ := by
    intro t ht m hm
    dsimp [G]
    rw [ParametricSurface.surfaceAreaElement_def, normalCross_oloidChartPlus (by
      rw [mem_oloidParamOpenRect_iff, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
      exact ⟨hm, ht⟩),
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  rw [hcov, hswap]
  have hle_t : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hle_m : (0 : ℝ) ≤ 1 := zero_le_one
  rw [← integral_const_mul, intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [intervalIntegral.integral_of_le hle_m, integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun m hm ↦ hG_eq t ht m hm

/-- Reduction of `unitOloidSurfaceArea` to a 1D trigonometric integral in $t$. -/
theorem unitOloidSurfaceArea_eq_trig_integral :
    unitOloidSurfaceArea =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        (Real.cos t + 2) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by
  rw [unitOloidSurfaceArea_eq_double_integral]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂volume, t ≠ -2 * Real.pi / 3 ∧ t ≠ 2 * Real.pi / 3 :=
    (Measure.ae_ne volume (-2 * Real.pi / 3)).and (Measure.ae_ne volume (2 * Real.pi / 3))
  filter_upwards [hae] with t ⟨hne1, hne2⟩ ht
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  have ht_ioo : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
    ⟨lt_of_le_of_ne ht.1.le (Ne.symm hne1), lt_of_le_of_ne ht.2 hne2⟩
  rw [← intervalIntegral.integral_const_mul]
  have hcongr : EqOn (fun m ↦ 2 * ‖oloidNormalPlus m t‖)
      (fun m ↦ ((4 - 6 * m) * Real.cos t + 2) /
        (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) (uIcc 0 1) := by
    intro m hm
    rw [uIcc_of_le zero_le_one] at hm
    exact two_mul_norm_oloidNormalPlus hm ht_ioo
  rw [intervalIntegral.integral_congr hcongr]
  set d := Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)
  have hlin : ∀ m : ℝ,
      ((4 - 6 * m) * Real.cos t + 2) / d =
        (4 * Real.cos t + 2) / d + (-6 * Real.cos t / d) * m := by
    intro m; ring
  simp_rw [hlin]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (4 * Real.cos t + 2) / d) volume 0 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun m : ℝ ↦ (-6 * Real.cos t / d) * m) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  have hp1 : ∫ m : ℝ in (0 : ℝ)..1, m = 1 / 2 := by
    rw [integral_id]
    norm_num
  rw [hp1]
  simp only [sub_zero, smul_eq_mul]
  ring

private noncomputable def areaAntiderivRaw (t : ℝ) : ℝ :=
  2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (t / 2)) +
    2 * Real.arctan (Real.sin (t / 2) / Real.sqrt (2 * Real.cos t + 1))

private noncomputable def areaAntideriv (t : ℝ) : ℝ :=
  if t ≤ -2 * Real.pi / 3 then -2 * Real.pi
  else if 2 * Real.pi / 3 ≤ t then 2 * Real.pi
  else areaAntiderivRaw t

private lemma areaAntideriv_eq_raw_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    areaAntideriv t = areaAntiderivRaw t := by
  dsimp only [areaAntideriv]
  split_ifs with h1 h2
  · exfalso; linarith [ht.1]
  · exfalso; linarith [ht.2]
  · rfl

private lemma areaAntideriv_neg (t : ℝ) : areaAntideriv (-t) = -areaAntideriv t := by
  dsimp only [areaAntideriv]
  split_ifs with h1 h2 h3 h4
  · linarith [Real.pi_pos]
  · ring
  · exfalso; linarith [Real.pi_pos]
  · ring
  · exfalso; linarith [Real.pi_pos]
  · exfalso; linarith [Real.pi_pos]
  · exfalso; linarith [Real.pi_pos]
  · exfalso; linarith [Real.pi_pos]
  · simp only [areaAntiderivRaw]
    have hsin : Real.sin (-t / 2) = -Real.sin (t / 2) := by
      have : -t / 2 = -(t / 2) := by ring
      rw [this, Real.sin_neg]
    rw [hsin, Real.cos_neg, mul_neg, neg_div, Real.arcsin_neg, Real.arctan_neg]
    ring

private lemma hasDerivAt_areaAntiderivRaw {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt areaAntiderivRaw
      ((Real.cos t + 2) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) t := by
  have hch : Real.cos (t / 2) ≠ 0 := (cos_half_pos_area (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_area ht
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
  have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
  have hcos_eq : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
    rw [this, Real.cos_two_mul_eq_one_sub]
  have hcos_eq2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    linarith [cos_add_one_eq_two_cos_half_sq_area t]
  have hsin_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have : Real.sin t = Real.sin (2 * (t / 2)) := by ring_nf
    rw [this, Real.sin_two_mul]
  have hsin_cos_sq : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (t / 2)
  have hsin_half : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    change HasDerivAt (Real.sin ∘ (fun s : ℝ ↦ s / 2)) _ t
    exact (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  have ha : HasDerivAt (fun s ↦ 2 / Real.sqrt 3 * Real.sin (s / 2))
      (2 / Real.sqrt 3 * (Real.cos (t / 2) * (1 / 2))) t :=
    hsin_half.const_mul (2 / Real.sqrt 3)
  have h1_sub_a2 : 1 - (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 = (2 * Real.cos t + 1) / 3 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    rw [hcos_eq, mul_pow, div_pow, hs3]
    ring
  have ha_sq_lt : (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 < 1 := by linarith
  have ha_ne1 : 2 / Real.sqrt 3 * Real.sin (t / 2) ≠ 1 := by
    intro h; rw [h] at ha_sq_lt; norm_num at ha_sq_lt
  have ha_ne_neg1 : 2 / Real.sqrt 3 * Real.sin (t / 2) ≠ -1 := by
    intro h; rw [h] at ha_sq_lt; norm_num at ha_sq_lt
  have hterm1 : HasDerivAt (fun s ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2)))
      (2 * ((1 / Real.sqrt (1 - (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2)) *
        (2 / Real.sqrt 3 * (Real.cos (t / 2) * (1 / 2))))) t := by
    have hc : HasDerivAt (Real.arcsin ∘ (fun s ↦ 2 / Real.sqrt 3 * Real.sin (s / 2))) _ t :=
      (Real.hasDerivAt_arcsin ha_ne_neg1 ha_ne1).comp t ha
    exact hc.const_mul 2
  have hd2 : HasDerivAt (fun s ↦ 2 * Real.cos s + 1) (2 * -Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul 2).add_const 1
  have hdsq : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.cos s + 1))
      ((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1))) t :=
    hd2.sqrt h2c.ne'
  have hg : HasDerivAt (fun s ↦ Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1))
      (((Real.cos (t / 2) * (1 / 2)) * Real.sqrt (2 * Real.cos t + 1) -
        Real.sin (t / 2) * ((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1)))) /
        Real.sqrt (2 * Real.cos t + 1) ^ 2) t :=
    hsin_half.div hdsq hsq
  have hterm2 : HasDerivAt
      (fun s ↦ 2 * Real.arctan (Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1)))
      (2 * ((1 / (1 + (Real.sin (t / 2) / Real.sqrt (2 * Real.cos t + 1)) ^ 2)) *
        (((Real.cos (t / 2) * (1 / 2)) * Real.sqrt (2 * Real.cos t + 1) -
          Real.sin (t / 2) * ((2 * -Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1)))) /
          Real.sqrt (2 * Real.cos t + 1) ^ 2))) t := by
    have hc : HasDerivAt
        (Real.arctan ∘ (fun s ↦ Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1))) _ t :=
      (Real.hasDerivAt_arctan _).comp t hg
    exact hc.const_mul 2
  have hadd := hterm1.add hterm2
  refine hadd.congr_deriv ?_
  rw [h1_sub_a2, Real.sqrt_div h2c.le]
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hden_ne : Real.sqrt (2 * Real.cos t + 1) ^ 2 + Real.sin (t / 2) ^ 2 ≠ 0 := by positivity
  have h1_den : 1 + (Real.sin (t / 2) / Real.sqrt (2 * Real.cos t + 1)) ^ 2 =
      (Real.sqrt (2 * Real.cos t + 1) ^ 2 + Real.sin (t / 2) ^ 2) /
        Real.sqrt (2 * Real.cos t + 1) ^ 2 := by
    field_simp
  rw [h1_den]
  have hs2_sub : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by linarith
  have h2c_eq : 2 * Real.cos t + 1 = 4 * Real.cos (t / 2) ^ 2 - 1 := by linarith [hcos_eq2]
  have hden2 : Real.sqrt (2 * Real.cos t + 1) ^ 2 + Real.sin (t / 2) ^ 2 =
      3 * Real.cos (t / 2) ^ 2 := by
    rw [hrt, h2c_eq, hs2_sub]
    ring
  rw [hden2]
  have hnum2 :
      (Real.cos (t / 2) * (1 / 2) * Real.sqrt (2 * Real.cos t + 1) -
        Real.sin (t / 2) * (2 * -Real.sin t / (2 * Real.sqrt (2 * Real.cos t + 1)))) =
      (Real.cos (t / 2) * (1 / 2) * (2 * Real.cos t + 1) +
        2 * Real.sin (t / 2) ^ 2 * Real.cos (t / 2)) / Real.sqrt (2 * Real.cos t + 1) := by
    rw [hsin_eq]
    field_simp
    rw [hrt]
    ring
  rw [hnum2, hrt]
  have hdiv_3ch : 3 * Real.cos (t / 2) ^ 2 ≠ 0 := by positivity
  field_simp
  rw [hs2_sub, hcos_eq2]
  ring

private lemma hasDerivAt_areaAntideriv {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt areaAntideriv
      ((Real.cos t + 2) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) t := by
  refine (hasDerivAt_areaAntiderivRaw ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact areaAntideriv_eq_raw_of_mem_Ioo hs

private lemma tendsto_areaAntiderivRaw_left :
    Tendsto areaAntiderivRaw (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3)))
      (nhds (2 * Real.pi)) := by
  have hb : 2 * Real.pi / 3 / 2 = Real.pi / 3 := by ring
  have h1 : Tendsto (fun s ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2)))
      (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds Real.pi) := by
    have hcont : Continuous (fun s : ℝ ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2))) :=
      by fun_prop
    have hval : 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (2 * Real.pi / 3 / 2)) = Real.pi := by
      rw [hb, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      have harg : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
      rw [harg, Real.arcsin_one]
      ring
    have hlim : Tendsto (fun s : ℝ ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2)))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3)))
        (nhds (2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (2 * Real.pi / 3 / 2)))) :=
      hcont.continuousAt.continuousWithinAt.tendsto
    rwa [hval] at hlim
  have h2 : Tendsto (fun s ↦ 2 * Real.arctan (Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1)))
      (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds Real.pi) := by
    have hnum : Tendsto (fun s ↦ Real.sin (s / 2))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds (Real.sqrt 3 / 2)) := by
      have hval : Real.sin (2 * Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
        rw [hb, Real.sin_pi_div_three]
      rw [← hval]
      exact (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousWithinAt.tendsto
    have hden0 : Tendsto (fun s ↦ Real.sqrt (2 * Real.cos s + 1))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds 0) := by
      have hval : Real.sqrt (2 * Real.cos (2 * Real.pi / 3) + 1) = 0 := by
        rw [cos_two_pi_div_three_area]
        norm_num
      rw [← hval]
      have hcont : Continuous (fun s : ℝ ↦ Real.sqrt (2 * Real.cos s + 1)) := by fun_prop
      exact hcont.continuousWithinAt.tendsto
    have hden_pos : ∀ᶠ s in nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3)),
        0 < Real.sqrt (2 * Real.cos s + 1) := by
      have hlt : -2 * Real.pi / 3 < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
      have hmem : Ioi (-2 * Real.pi / 3) ∈ nhds (2 * Real.pi / 3) := isOpen_Ioi.mem_nhds hlt
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs1 hs2
      exact Real.sqrt_pos.mpr (two_cos_add_one_pos_area ⟨hs1, hs2⟩)
    have hden : Tendsto (fun s ↦ Real.sqrt (2 * Real.cos s + 1))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hden0, hden_pos⟩
    have hinv : Tendsto (fun s ↦ (Real.sqrt (2 * Real.cos s + 1))⁻¹)
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hquot : Tendsto (fun s ↦ Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) atTop := by
      simp_rw [div_eq_mul_inv]
      exact hnum.pos_mul_atTop (by positivity) hinv
    have hatan : Tendsto (fun s ↦ Real.arctan (Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1)))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hquot
    have h2atan : Tendsto
        (fun s ↦ 2 * Real.arctan (Real.sin (s / 2) / Real.sqrt (2 * Real.cos s + 1)))
        (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3))) (nhds (2 * (Real.pi / 2))) :=
      hatan.const_mul 2
    simpa [show 2 * (Real.pi / 2) = Real.pi by ring] using h2atan
  have hsum : Tendsto areaAntiderivRaw (nhdsWithin (2 * Real.pi / 3) (Iio (2 * Real.pi / 3)))
      (nhds (Real.pi + Real.pi)) :=
    h1.add h2
  rwa [show Real.pi + Real.pi = 2 * Real.pi by ring] at hsum

private lemma continuousOn_areaAntideriv :
    ContinuousOn areaAntideriv (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  have hneg_lt_pos : ¬(2 * Real.pi / 3 ≤ -2 * Real.pi / 3) := by linarith [Real.pi_pos]
  have hval_b : areaAntideriv (2 * Real.pi / 3) = 2 * Real.pi := by
    dsimp only [areaAntideriv]
    split_ifs <;> linarith [Real.pi_pos]
  have hb_cwa : ContinuousWithinAt areaAntideriv
      (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) (2 * Real.pi / 3) := by
    rw [ContinuousWithinAt, hval_b, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp tendsto_areaAntiderivRaw_left ε hε with ⟨δ, hδ, hmap⟩
    refine ⟨min δ (4 * Real.pi / 3), lt_min hδ (by linarith [Real.pi_pos]), fun s hs hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simpa [hval_b] using hε
    · have hs_gt : -2 * Real.pi / 3 < s := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hdist
        linarith [(lt_min_iff.mp hdist).2]
      rw [areaAntideriv_eq_raw_of_mem_Ioo ⟨hs_gt, hlt⟩]
      exact hmap hlt (lt_of_lt_of_le hdist (min_le_left _ _))
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hneg : ContinuousWithinAt (fun s : ℝ ↦ -areaAntideriv (-s))
        (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) (-2 * Real.pi / 3) := by
      refine ContinuousWithinAt.neg ?_
      change ContinuousWithinAt (areaAntideriv ∘ Neg.neg)
        (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) (-2 * Real.pi / 3)
      have hneg_b : -(-2 * Real.pi / 3) = 2 * Real.pi / 3 := by ring
      have hb' : ContinuousWithinAt areaAntideriv
          (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) (-(-2 * Real.pi / 3)) := by
        rwa [hneg_b]
      refine hb'.comp continuous_neg.continuousWithinAt ?_
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hfun : (fun s : ℝ ↦ -areaAntideriv (-s)) = areaAntideriv := by
      ext s
      rw [areaAntideriv_neg]
      ring
    rwa [hfun] at hneg
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hb_cwa
    · exact ((hasDerivAt_areaAntideriv ⟨hgt, hlt⟩).continuousAt).continuousWithinAt

/-- Total surface area of the unit oloid equals $4\pi$. -/
theorem unitOloidSurfaceArea_eq_four_pi : unitOloidSurfaceArea = 4 * Real.pi := by
  rw [unitOloidSurfaceArea_eq_trig_integral]
  have hab : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hnonneg : ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      0 ≤ (Real.cos t + 2) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by
    intro t ht
    have hnum : 0 ≤ Real.cos t + 2 := by linarith [Real.neg_one_le_cos t]
    have hch : 0 < Real.cos (t / 2) := cos_half_pos_area (Ioo_subset_Icc_self ht)
    have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) :=
      Real.sqrt_pos.mpr (two_cos_add_one_pos_area ht)
    exact div_nonneg hnum (mul_pos hch hsq).le
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
    continuousOn_areaAntideriv (fun t ht ↦ hasDerivAt_areaAntideriv ht) hnonneg]
  have ha : areaAntideriv (-2 * Real.pi / 3) = -2 * Real.pi := by
    dsimp only [areaAntideriv]
    split_ifs <;> linarith [Real.pi_pos]
  have hb : areaAntideriv (2 * Real.pi / 3) = 2 * Real.pi := by
    dsimp only [areaAntideriv]
    split_ifs <;> linarith [Real.pi_pos]
  rw [hb, ha]
  ring

/-- Exact 2-dimensional Euclidean Hausdorff measure of `frontier unitOloid`. -/
theorem euclideanHausdorffMeasure_frontier_unitOloid :
    μHE[2] (frontier unitOloid) = ENNReal.ofReal (4 * Real.pi) := by
  have hfin : μHE[2] (frontier unitOloid) ≠ ∞ := by
    rw [euclideanHausdorffMeasure_frontier_unitOloid_eq_lintegral]
    have hnn : 0 ≤ᵐ[volume.restrict oloidParamOpenRect]
        ParametricSurface.surfaceAreaElement oloidChartPlus :=
      Eventually.of_forall fun ξ ↦ ParametricSurface.surfaceAreaElement_nonneg oloidChartPlus ξ
    rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_surfaceAreaElement_oloidChartPlus hnn]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ← unitOloidSurfaceArea_def, unitOloidSurfaceArea_eq_four_pi]

private lemma hasDerivAt_arcsin_oloid {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt (fun s ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2)))
      (2 * Real.cos (t / 2) / Real.sqrt (2 * Real.cos t + 1)) t := by
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_area ht
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
  have hcos_eq : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
    rw [this, Real.cos_two_mul_eq_one_sub]
  have h1_sub_a2 : 1 - (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 = (2 * Real.cos t + 1) / 3 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    rw [hcos_eq, mul_pow, div_pow, hs3]
    ring
  have ha_sq_lt : (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 < 1 := by linarith
  have ha_ne1 : 2 / Real.sqrt 3 * Real.sin (t / 2) ≠ 1 := by
    intro h; rw [h] at ha_sq_lt; norm_num at ha_sq_lt
  have ha_ne_neg1 : 2 / Real.sqrt 3 * Real.sin (t / 2) ≠ -1 := by
    intro h; rw [h] at ha_sq_lt; norm_num at ha_sq_lt
  have hsin_half : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    change HasDerivAt (Real.sin ∘ (fun s : ℝ ↦ s / 2)) _ t
    exact (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  have ha : HasDerivAt (fun s ↦ 2 / Real.sqrt 3 * Real.sin (s / 2))
      (2 / Real.sqrt 3 * (Real.cos (t / 2) * (1 / 2))) t :=
    hsin_half.const_mul (2 / Real.sqrt 3)
  have hc : HasDerivAt (Real.arcsin ∘ (fun s ↦ 2 / Real.sqrt 3 * Real.sin (s / 2))) _ t :=
    (Real.hasDerivAt_arcsin ha_ne_neg1 ha_ne1).comp t ha
  refine (hc.const_mul 2).congr_deriv ?_
  rw [h1_sub_a2, Real.sqrt_div h2c.le]
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

/-- Exact value $2\pi$ of the unmultiplied-$+1$ double integral written in the second displayed
equation of the Appendix (`paper.tex:186`). -/
theorem integral_appendix_line186_eq_two_pi :
    (∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1,
      ((4 - 6 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) =
      2 * Real.pi := by
  have heq : EqOn
      (fun t ↦ ∫ m in (0 : ℝ)..1, ((4 - 6 * m) * Real.cos t + 1) /
        (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)))
      (fun t ↦ 2 * Real.cos (t / 2) / Real.sqrt (2 * Real.cos t + 1))
      (uIcc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    dsimp only
    set d := Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)
    have hlin : ∀ m : ℝ,
        ((4 - 6 * m) * Real.cos t + 1) / d =
          (4 * Real.cos t + 1) / d + (-6 * Real.cos t / d) * m := fun m ↦ by ring
    simp_rw [hlin]
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (4 * Real.cos t + 1) / d) volume 0 1 :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun m : ℝ ↦ (-6 * Real.cos t / d) * m) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
    have hch : Real.cos (t / 2) ≠ 0 := (cos_half_pos_area ht).ne'
    have hcos_eq : Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 :=
      cos_add_one_eq_two_cos_half_sq_area t
    by_cases hs : Real.sqrt (2 * Real.cos t + 1) = 0
    · simp [d, hs]
    · dsimp [d]
      calc
        (4 * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) +
            -(6 * Real.cos t) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) * (1 / 2)
          = (Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by ring
        _ = (2 * Real.cos (t / 2) ^ 2) /
              (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) := by rw [hcos_eq]
        _ = 2 * Real.cos (t / 2) / Real.sqrt (2 * Real.cos t + 1) := by field_simp
  rw [intervalIntegral.integral_congr heq]
  have hab : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hcont : ContinuousOn (fun s ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2)))
      (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin (s / 2))) :=
      by fun_prop
    exact hc.continuousOn
  have hnonneg : ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      0 ≤ 2 * Real.cos (t / 2) / Real.sqrt (2 * Real.cos t + 1) := fun t ht ↦
    div_nonneg (by linarith [cos_half_pos_area (Ioo_subset_Icc_self ht)]) (Real.sqrt_nonneg _)
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab hcont
    (fun t ht ↦ hasDerivAt_arcsin_oloid ht) hnonneg]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have ha : 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin ((-2 * Real.pi / 3) / 2)) = -Real.pi := by
    have hpi : (-2 * Real.pi / 3) / 2 = -(Real.pi / 3) := by ring
    rw [hpi, Real.sin_neg, Real.sin_pi_div_three,
      show 2 / Real.sqrt 3 * -(Real.sqrt 3 / 2) = -1 by field_simp, Real.arcsin_neg_one]
    ring
  have hb : 2 * Real.arcsin (2 / Real.sqrt 3 * Real.sin ((2 * Real.pi / 3) / 2)) = Real.pi := by
    have hpi : (2 * Real.pi / 3) / 2 = Real.pi / 3 := by ring
    rw [hpi, Real.sin_pi_div_three,
      show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp, Real.arcsin_one]
    ring
  rw [hb, ha]
  ring

/-- Counterexample confirming that the unmultiplied $+1$ integrand written in `paper.tex:186` does
not equal $4\pi$. -/
theorem integral_appendix_line186_ne_four_pi :
    (∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1,
      ((4 - 6 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) ≠
      4 * Real.pi := by
  rw [integral_appendix_line186_eq_two_pi]
  linarith [Real.pi_pos]

private lemma intervalIntegral_swap_oloid {G : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry G)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)))
    (hbnd : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      ‖G m t‖ ≤ C * (1 / Real.sqrt (2 * Real.cos t + 1))) :
    (∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1, G m t) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let F : ℝ × ℝ → ℝ := Function.uncurry G
  have h1 : Integrable (fun _ : ℝ ↦ C) (volume.restrict M) :=
    integrableOn_const (by simp [M, Real.volume_Ioo])
  have h2 : Integrable (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.cos t + 1)) (volume.restrict T) :=
    integrableOn_inv_sqrt_two_cos_add_one.mono_set Ioo_subset_Ioc_self
  have hdom : Integrable (fun p : ℝ × ℝ ↦ C * (1 / Real.sqrt (2 * Real.cos p.2 + 1)))
      ((volume.restrict M).prod (volume.restrict T)) :=
    h1.mul_prod h2
  have hm_int : Integrable F ((volume.restrict M).prod (volume.restrict T)) := by
    refine hdom.mono' ?_ ?_
    · have hae : AEStronglyMeasurable F (volume.restrict (M ×ˢ T)) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hae
    · have hmem : ∀ᵐ p ∂((volume.restrict M).prod (volume.restrict T)), p ∈ M ×ˢ T := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p hp
      exact hbnd p.1 hp.1 p.2 hp.2
  have hsym : (∫ m in M, ∫ t in T, G m t) = ∫ t in T, ∫ m in M, G m t := by
    have h1' : ∫ z : ℝ × ℝ, F z ∂((volume.restrict M).prod (volume.restrict T)) =
        ∫ m in M, ∫ t in T, G m t := integral_prod F hm_int
    have h2' : ∫ z : ℝ × ℝ, F z ∂((volume.restrict M).prod (volume.restrict T)) =
        ∫ t in T, ∫ m in M, G m t := integral_prod_symm F hm_int
    exact h1'.symm.trans h2'
  have hle_t : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hle_m : (0 : ℝ) ≤ 1 := zero_le_one
  rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le hle_m, integral_Ioc_eq_integral_Ioo]
  have h_lhs : ∫ t in T, ∫ m in (0 : ℝ)..1, G m t = ∫ t in T, ∫ m in M, G m t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [intervalIntegral.integral_of_le hle_m, integral_Ioc_eq_integral_Ioo]
  have h_rhs : ∫ m in M, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t =
      ∫ m in M, ∫ t in T, G m t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
    rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  rw [h_lhs, h_rhs, hsym]

/-- Fubini order swap matching Eq. (185) of the Appendix
($\int_0^1 \int_{-2\pi/3}^{2\pi/3} \cdots\,dt\,dm$). -/
theorem unitOloidSurfaceArea_eq_iterated_dm :
    unitOloidSurfaceArea =
      2 * ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        ‖oloidNormalPlus m t‖ := by
  rw [unitOloidSurfaceArea_eq_parametric_integral, integral_const_mul]
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let G : ℝ → ℝ → ℝ := fun m t ↦
    ParametricSurface.surfaceAreaElement oloidChartPlus (EuclideanGeometry.planarPoint m t)
  have hpre : EuclideanGeometry.planarMeasurableEquiv ⁻¹' (M ×ˢ T) = oloidParamOpenRect := by
    ext ξ
    simp [M, T, mem_oloidParamOpenRect_iff]
  have hcov :
      ∫ ξ in oloidParamOpenRect, ParametricSurface.surfaceAreaElement oloidChartPlus ξ =
        ∫ q in M ×ˢ T, G q.1 q.2 := by
    have hs := EuclideanGeometry.volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
      EuclideanGeometry.planarMeasurableEquiv.measurableEmbedding
      (fun q : ℝ × ℝ ↦ G q.1 q.2) (M ×ˢ T)
    have hcongr :
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            ParametricSurface.surfaceAreaElement oloidChartPlus ξ) =
          fun ξ ↦ G (EuclideanGeometry.planarMeasurableEquiv ξ).1
            (EuclideanGeometry.planarMeasurableEquiv ξ).2 := by
      ext ξ
      simp [G]
    rw [← hpre, hcongr]
    simpa only [Measure.volume_eq_prod] using hs
  have hint : Integrable (fun q : ℝ × ℝ ↦ G q.1 q.2)
      ((volume.restrict M).prod (volume.restrict T)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integrableOn_norm_oloidNormalPlus_prod
  have hswap : ∫ q in M ×ˢ T, G q.1 q.2 = ∫ m in M, ∫ t in T, G m t := by
    have h1 : ∫ q : ℝ × ℝ, G q.1 q.2 ∂((volume.restrict M).prod (volume.restrict T)) =
        ∫ m in M, ∫ t in T, G m t := integral_prod (fun q : ℝ × ℝ ↦ G q.1 q.2) hint
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using h1
  have hG_eq : ∀ m ∈ M, ∀ t ∈ T, G m t = ‖oloidNormalPlus m t‖ := by
    intro m hm t ht
    dsimp [G]
    rw [ParametricSurface.surfaceAreaElement_def, normalCross_oloidChartPlus (by
      rw [mem_oloidParamOpenRect_iff, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
      exact ⟨hm, ht⟩),
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  rw [hcov, hswap]
  have hle_t : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hle_m : (0 : ℝ) ≤ 1 := zero_le_one
  congr 1
  rw [intervalIntegral.integral_of_le hle_m, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun m hm ↦ ?_
  rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  exact hG_eq m hm t ht

/-- Fubini order-swapped form ($\int_0^1 \int_{-2\pi/3}^{2\pi/3} \cdots\,dt\,dm$) of the
unmultiplied-$+1$ integral in `paper.tex:186`, still evaluating to $2\pi$. -/
theorem integral_appendix_line186_iterated_dm_eq_two_pi :
    (∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      ((4 - 6 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) =
      2 * Real.pi := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let G : ℝ → ℝ → ℝ := fun m t ↦
    ((4 - 6 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))
  have hcont : ContinuousOn (Function.uncurry G) (M ×ˢ T) := by
    have hm : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hch : Continuous (fun p : ℝ × ℝ ↦ Real.cos (p.2 / 2)) :=
      Real.continuous_cos.comp (continuous_snd.div_const 2)
    have hsq : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2 + 1)) :=
      Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
    refine (((((continuous_const.sub (continuous_const.mul hm)).mul hc).add
      continuous_const).continuousOn).div (hch.mul hsq).continuousOn ?_)
    intro p hp
    exact mul_ne_zero (cos_half_pos_area (Ioo_subset_Icc_self hp.2)).ne'
      (Real.sqrt_ne_zero'.mpr (two_cos_add_one_pos_area hp.2))
  have hbnd : ∀ m ∈ M, ∀ t ∈ T, ‖G m t‖ ≤ 10 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
    intro m hm t ht
    dsimp [G]
    have hch_pos : 0 < Real.cos (t / 2) := cos_half_pos_area (Ioo_subset_Icc_self ht)
    have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) :=
      Real.sqrt_pos.mpr (two_cos_add_one_pos_area ht)
    rw [abs_div, abs_of_pos (mul_pos hch_pos hsq)]
    have hnum : |(4 - 6 * m) * Real.cos t + 1| ≤ 5 := by
      have h1 : |4 - 6 * m| ≤ 4 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have h2 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      calc
        |(4 - 6 * m) * Real.cos t + 1|
          ≤ |(4 - 6 * m) * Real.cos t| + |1| := abs_add_le _ _
        _ = |4 - 6 * m| * |Real.cos t| + 1 := by rw [abs_mul, abs_one]
        _ ≤ 4 * 1 + 1 := by gcongr
        _ = 5 := by norm_num
    have hch : 1 / 2 ≤ Real.cos (t / 2) := by
      rw [← Real.cos_pi_div_three]
      rcases le_total 0 (t / 2) with ht0 | ht0
      · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
          (by linarith [ht.2])
      · rw [← Real.cos_neg (t / 2)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
          (by linarith [ht.1])
    have hinv : 1 / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) ≤
        2 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by
      calc
        1 / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))
          ≤ 1 / ((1 / 2) * Real.sqrt (2 * Real.cos t + 1)) := by gcongr
        _ = 2 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by ring
    calc
      |(4 - 6 * m) * Real.cos t + 1| / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))
        ≤ 5 / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1)) :=
          div_le_div_of_nonneg_right hnum (mul_pos hch_pos hsq).le
      _ = 5 * (1 / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) := by ring
      _ ≤ 5 * (2 * (1 / Real.sqrt (2 * Real.cos t + 1))) := by gcongr
      _ = 10 * (1 / Real.sqrt (2 * Real.cos t + 1)) := by ring
  rw [← intervalIntegral_swap_oloid hcont hbnd]
  exact integral_appendix_line186_eq_two_pi

theorem integral_appendix_line186_iterated_dm_ne_four_pi :
    (∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      ((4 - 6 * m) * Real.cos t + 1) / (Real.cos (t / 2) * Real.sqrt (2 * Real.cos t + 1))) ≠
      4 * Real.pi := by
  rw [integral_appendix_line186_iterated_dm_eq_two_pi]
  linarith [Real.pi_pos]

end Papers.arxiv_2603_15145
