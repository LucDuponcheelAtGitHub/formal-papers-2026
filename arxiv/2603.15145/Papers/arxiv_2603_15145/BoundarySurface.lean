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
public import Papers.arxiv_2603_15145.SurfaceArea

import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2603_15145.EllipticIntegrals

/-!
# Geometric Outward Normal and Intrinsic Boundary Surface Integrals of the Unit Oloid

This module defines the convex-body outward unit normal predicate `IsOloidOutwardNormal` and
canonical outward normal field `oloidOutwardNormal` on `frontier unitOloid`, proves that
`oloidOutwardNormal` coincides with `ParametricSurface.unitNormal oloidChartPlus` on the upper
sheet and its $z$-reflection `reflectZ ∘ ParametricSurface.unitNormal oloidChartPlus` on the lower
sheet, and bridges intrinsic 2-dimensional Hausdorff boundary integrals $\oiint_{\partial V}
\langle F(p), \nu(p) \rangle\,\mathrm{d}\mu_{HE}[2](p)$ to the iterated parametric surface
integrals via `ParametricSurface.Area`.

## Main declarations

* `Papers.arxiv_2603_15145.IsOloidOutwardNormal`,
  `Papers.arxiv_2603_15145.oloidOutwardNormal`: supporting-hyperplane outward unit normal to the
  convex body `unitOloid`.
* `Papers.arxiv_2603_15145.isOloidOutwardNormal_unitNormal_oloidChartPlus`,
  `Papers.arxiv_2603_15145.oloidOutwardNormal_oloidChartPlus`,
  `Papers.arxiv_2603_15145.oloidOutwardNormal_oloidChartMinus`: proof that the geometric outward
  unit normal is uniquely determined on both open chart images and agrees with
  `ParametricSurface.unitNormal` (up to `reflectZ` on the lower sheet).
* `Papers.arxiv_2603_15145.integral_frontier_unitOloid_eq_chart_integral`,
  `Papers.arxiv_2603_15145.integral_frontier_unitOloid_eq_iterated`: conversion of the intrinsic
  boundary surface flux integral over `frontier unitOloid` into the 2D parametric double integral
  over $[0, 1] \times [-2\pi/3, 2\pi/3]$ for $z$-reflection-equivariant vector fields.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\eqref{eq:intixx}`, `\eqref{eq:intiyy}`, lines 81--91): intrinsic boundary flux
    integrals $\oiint_S F \cdot \mathrm{d}\vec{S}$ and conversion to
    $2 \int_0^1 \int_{-2\pi/3}^{2\pi/3} F \cdot (\mathrm{d}P/\mathrm{d}m \times
    \mathrm{d}P/\mathrm{d}t)\,\mathrm{d}t\,\mathrm{d}m$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory Set Topology

/-! ### Geometric outward unit normal on `frontier unitOloid` -/

/-- Outward unit normal predicate for the convex body `unitOloid` at `p`: `‖ν‖ = 1` and
`unitOloid` lies in the closed half-space `{q | inner ℝ ν (q - p) ≤ 0}`. -/
def IsOloidOutwardNormal (p ν : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖ν‖ = 1 ∧ ∀ q ∈ unitOloid, inner ℝ ν (q - p) ≤ 0

theorem isOloidOutwardNormal_iff (p ν : EuclideanSpace ℝ (Fin 3)) :
    IsOloidOutwardNormal p ν ↔ ‖ν‖ = 1 ∧ ∀ q ∈ unitOloid, inner ℝ ν (q - p) ≤ 0 := by
  unfold IsOloidOutwardNormal; rfl

/-- Geometric outward unit normal vector to `unitOloid` at `p`, equal to the unique outward unit
normal wherever a supporting normal exists uniquely and `0` otherwise. -/
noncomputable def oloidOutwardNormal (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃ ν, IsOloidOutwardNormal p ν then Classical.choose h else 0

private lemma cos_two_pi_div_three_bs : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma cos_ge_neg_half_bs {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : -1 / 2 ≤ Real.cos t := by
  rw [← cos_two_pi_div_three_bs]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2
  · rw [← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma cos_add_one_pos_bs {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < Real.cos t + 1 := by
  linarith [cos_ge_neg_half_bs ht]

private lemma two_cos_add_one_pos_bs {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < 2 * Real.cos t + 1 := by
  have hpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi0 : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi / 3) < Real.cos t := by
    rcases le_total 0 t with ht0 | ht0
    · exact Real.strictAntiOn_cos ⟨ht0, ht.2.le.trans hpi⟩ ⟨hpi0, hpi⟩ ht.2
    · rw [← Real.cos_neg t]
      exact Real.strictAntiOn_cos ⟨neg_nonneg.mpr ht0, by linarith [ht.1, Real.pi_pos]⟩
        ⟨hpi0, hpi⟩ (by linarith [ht.1])
  linarith [cos_two_pi_div_three_bs]

private lemma cos_add_one_eq_two_cos_half_sq_bs (t : ℝ) :
    Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 := by
  have h : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
  rw [h, Real.cos_two_mul]
  ring

private noncomputable def supportingNormalVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (-Real.cos t) (Real.sin t) (Real.sqrt (2 * Real.cos t + 1))

private lemma oloidNormalPlus_eq_smul_supporting (m : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    oloidNormalPlus m t =
      (((2 - 3 * m) * Real.cos t + 1) / ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1))) •
        supportingNormalVec t := by
  have hc1 : Real.cos t + 1 ≠ 0 := (cos_add_one_pos_bs (Ioo_subset_Icc_self ht)).ne'
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_bs ht
  have hsq : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h2c
  ext i
  fin_cases i
  · dsimp only
    change oloidNormalPlus m t 0 =
      (((2 - 3 * m) * Real.cos t + 1) / ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1))) *
        supportingNormalVec t 0
    rw [oloidNormalPlus_apply_zero m ht, ← cos_add_one_eq_two_cos_half_sq_bs t]
    simp only [supportingNormalVec, mkVec3_apply_zero]
    ring
  · dsimp only
    change oloidNormalPlus m t 1 =
      (((2 - 3 * m) * Real.cos t + 1) / ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1))) *
        supportingNormalVec t 1
    rw [oloidNormalPlus_apply_one m ht]
    simp only [supportingNormalVec, mkVec3_apply_one]
    ring
  · dsimp only
    change oloidNormalPlus m t 2 =
      (((2 - 3 * m) * Real.cos t + 1) / ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1))) *
        supportingNormalVec t 2
    rw [oloidNormalPlus_apply_two m ht]
    simp only [supportingNormalVec, mkVec3_apply_two]
    field_simp

private lemma supporting_factor_pos {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < ((2 - 3 * m) * Real.cos t + 1) /
      ((Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) := by
  have hc1 : 0 < Real.cos t + 1 := cos_add_one_pos_bs (Ioo_subset_Icc_self ht)
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_bs ht
  have hsq : 0 < Real.sqrt (2 * Real.cos t + 1) := Real.sqrt_pos.mpr h2c
  have hnum : 0 < (2 - 3 * m) * Real.cos t + 1 := by
    have hc_le : Real.cos t ≤ 1 := Real.cos_le_one t
    rcases le_total 0 (Real.cos t) with hc0 | hc0
    · rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
      · rw [← hc_eq]; norm_num
      · have hprod : 0 < 3 * (1 - m) * Real.cos t :=
          mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm.2)) hc_pos
        linarith
    · nlinarith [hm.1]
  exact div_pos hnum (mul_pos hc1 hsq)

private lemma supportingNormalVec_ne_zero {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    supportingNormalVec t ≠ 0 := by
  intro h0
  have hc1 : 0 < Real.cos t + 1 := cos_add_one_pos_bs ht
  have h2c : 0 ≤ 2 * Real.cos t + 1 := by linarith [cos_ge_neg_half_bs ht]
  have hsq : ‖supportingNormalVec t‖ ^ 2 = 2 * (Real.cos t + 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, supportingNormalVec, mkVec3_apply_zero, mkVec3_apply_one,
      mkVec3_apply_two, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h2c]
    linarith [Real.cos_sq_add_sin_sq t]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

private lemma unitNormal_oloidChartPlus_eq {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.unitNormal oloidChartPlus ξ =
      ‖supportingNormalVec (ξ 1)‖⁻¹ • supportingNormalVec (ξ 1) := by
  rw [mem_oloidParamOpenRect_iff] at hξ
  have hfac := supporting_factor_pos hξ.1 hξ.2
  have hnc : ParametricSurface.normalCross oloidChartPlus ξ =
      (((2 - 3 * ξ 0) * Real.cos (ξ 1) + 1) /
        ((Real.cos (ξ 1) + 1) * Real.sqrt (2 * Real.cos (ξ 1) + 1))) •
        supportingNormalVec (ξ 1) := by
    rw [normalCross_oloidChartPlus ((mem_oloidParamOpenRect_iff ξ).mpr hξ)]
    exact oloidNormalPlus_eq_smul_supporting (ξ 0) hξ.2
  set c := ((2 - 3 * ξ 0) * Real.cos (ξ 1) + 1) /
    ((Real.cos (ξ 1) + 1) * Real.sqrt (2 * Real.cos (ξ 1) + 1))
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hfac.le, mul_inv,
    smul_smul, mul_right_comm, inv_mul_cancel₀ hfac.ne', one_mul]

/-- The parametric unit normal `ParametricSurface.unitNormal oloidChartPlus ξ` satisfies
`IsOloidOutwardNormal (oloidChartPlus ξ)` at every regular upper-sheet point `ξ ∈
oloidParamOpenRect`. -/
theorem isOloidOutwardNormal_unitNormal_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    IsOloidOutwardNormal (oloidChartPlus ξ)
      (ParametricSurface.unitNormal oloidChartPlus ξ) := by
  have hξ_mem := hξ
  rw [mem_oloidParamOpenRect_iff] at hξ
  have hnc_ne : ParametricSurface.normalCross oloidChartPlus ξ ≠ 0 :=
    (ParametricSurface.surfaceAreaElement_ne_zero_iff oloidChartPlus ξ).mp
      (surfaceAreaElement_oloidChartPlus_ne_zero hξ_mem)
  refine ⟨ParametricSurface.norm_unitNormal_of_ne_zero hnc_ne, fun q hq ↦ ?_⟩
  rw [unitNormal_oloidChartPlus_eq hξ_mem, real_inner_smul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
  have ht_icc : ξ 1 ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) := Ioo_subset_Icc_self hξ.2
  have hc1 : Real.cos (ξ 1) + 1 ≠ 0 := (cos_add_one_pos_bs ht_icc).ne'
  have h2c : 0 ≤ 2 * Real.cos (ξ 1) + 1 := by linarith [cos_ge_neg_half_bs ht_icc]
  have hrt : Real.sqrt (2 * Real.cos (ξ 1) + 1) ^ 2 = 2 * Real.cos (ξ 1) + 1 :=
    Real.sq_sqrt h2c
  have hsin : Real.sin (ξ 1) ^ 2 = 1 - Real.cos (ξ 1) ^ 2 := Real.sin_sq (ξ 1)
  have hhyp := unitOloid_supporting_hyperplane hq ht_icc
  have hwq : inner ℝ (supportingNormalVec (ξ 1)) q ≤ 1 + (1 / 2) * Real.cos (ξ 1) := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, supportingNormalVec, mkVec3_apply_zero, mkVec3_apply_one,
      mkVec3_apply_two]
    have hq2 : q 2 * Real.sqrt (2 * Real.cos (ξ 1) + 1) ≤
        |q 2| * Real.sqrt (2 * Real.cos (ξ 1) + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    linarith
  have hwp :
      inner ℝ (supportingNormalVec (ξ 1)) (oloidChartPlus ξ) = 1 + (1 / 2) * Real.cos (ξ 1) := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, supportingNormalVec, mkVec3_apply_zero, mkVec3_apply_one,
      mkVec3_apply_two, oloidChartPlus_def, oloidParamPlus_apply_zero, oloidParamPlus_apply_one,
      oloidParamPlus_apply_two, oloidParamX_def, oloidParamY_def, oloidParamZ_def]
    field_simp
    rw [show Real.cos (ξ 1) * 2 + 1 = 2 * Real.cos (ξ 1) + 1 by ring, hrt, hsin]
    ring
  rw [inner_sub_right]
  linarith

private lemma oloidParamPlus_one_sub_zero (m t : ℝ) :
    oloidParamPlus 1 t - oloidParamPlus 0 t = oloidDerivM m t := by
  ext i
  fin_cases i
  · change oloidParamPlus 1 t 0 - oloidParamPlus 0 t 0 = oloidDerivM m t 0
    simp only [oloidParamPlus_apply_zero, oloidParamX_def, oloidDerivM_def, mkVec3_apply_zero]
    ring
  · change oloidParamPlus 1 t 1 - oloidParamPlus 0 t 1 = oloidDerivM m t 1
    simp only [oloidParamPlus_apply_one, oloidParamY_def, oloidDerivM_def, mkVec3_apply_one]
    ring
  · change oloidParamPlus 1 t 2 - oloidParamPlus 0 t 2 = oloidDerivM m t 2
    simp only [oloidParamPlus_apply_two, oloidParamZ_def, oloidDerivM_def, mkVec3_apply_two]
    ring

/-- Uniqueness of the outward unit normal at every regular upper-sheet point
`ξ ∈ oloidParamOpenRect`. -/
theorem eq_unitNormal_oloidChartPlus_of_isOloidOutwardNormal
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ oloidParamOpenRect)
    {ν : EuclideanSpace ℝ (Fin 3)} (hν : IsOloidOutwardNormal (oloidChartPlus ξ) ν) :
    ν = ParametricSurface.unitNormal oloidChartPlus ξ := by
  have hξ_mem := hξ
  rw [mem_oloidParamOpenRect_iff] at hξ
  set m := ξ 0
  set t := ξ 1
  have ht_icc : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) := Ioo_subset_Icc_self hξ.2
  have h0_mem : oloidParamPlus 0 t ∈ unitOloid :=
    oloidParamPlus_mem_unitOloid ⟨le_rfl, zero_le_one⟩ ht_icc
  have h1_mem : oloidParamPlus 1 t ∈ unitOloid :=
    oloidParamPlus_mem_unitOloid ⟨zero_le_one, le_rfl⟩ ht_icc
  have hsub1 : oloidParamPlus 1 t - oloidChartPlus ξ = (1 - m) • oloidDerivM m t := by
    rw [← oloidParamPlus_one_sub_zero m t, oloidChartPlus_def, oloidParamPlus_eq_line m t]
    module
  have hsub0 : oloidParamPlus 0 t - oloidChartPlus ξ = (-m) • oloidDerivM m t := by
    rw [← oloidParamPlus_one_sub_zero m t, oloidChartPlus_def, oloidParamPlus_eq_line m t]
    module
  have hdm_le : inner ℝ ν (oloidDerivM m t) ≤ 0 := by
    have hle := hν.2 (oloidParamPlus 1 t) h1_mem
    rw [hsub1, real_inner_smul_right] at hle
    exact nonpos_of_mul_nonpos_right hle (sub_pos.mpr hξ.1.2)
  have hdm_ge : 0 ≤ inner ℝ ν (oloidDerivM m t) := by
    have hle := hν.2 (oloidParamPlus 0 t) h0_mem
    rw [hsub0, real_inner_smul_right] at hle
    linarith [nonpos_of_mul_nonpos_right (by linarith : m * (-inner ℝ ν (oloidDerivM m t)) ≤ 0)
      hξ.1.1]
  have hdm_zero : inner ℝ ν (oloidDerivM m t) = 0 := le_antisymm hdm_le hdm_ge
  have hdt_zero : inner ℝ ν (oloidDerivT m t) = 0 := by
    let g : ℝ → ℝ := fun t' ↦ inner ℝ ν (oloidParamPlus m t')
    have hg_max : IsLocalMax g t := by
      rw [IsLocalMax]
      filter_upwards [isOpen_Ioo.mem_nhds hξ.2] with t' ht'
      have hp_mem : oloidParamPlus m t' ∈ unitOloid :=
        oloidParamPlus_mem_unitOloid (Ioo_subset_Icc_self hξ.1) (Ioo_subset_Icc_self ht')
      have hle := hν.2 (oloidParamPlus m t') hp_mem
      rw [oloidChartPlus_def, inner_sub_right] at hle
      exact sub_nonpos.mp hle
    have hg_deriv : HasDerivAt g (inner ℝ ν (oloidDerivT m t)) t := by
      have h := (hasDerivAt_const t ν).inner ℝ (hasDerivAt_oloidParamPlus_t m hξ.2)
      simpa only [inner_zero_left, add_zero] using h
    exact hg_max.hasDerivAt_eq_zero hg_deriv
  have horth : ν ∈ (fderiv ℝ oloidChartPlus ξ).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, ParametricSurface.fderiv_apply_fin_two,
      paramTangent_oloidChartPlus_zero hξ_mem, paramTangent_oloidChartPlus_one hξ_mem]
    change inner ℝ ν (v 0 • oloidDerivM m t + v 1 • oloidDerivT m t) = 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hdm_zero, hdt_zero]
    ring
  have hnc_ne : ParametricSurface.normalCross oloidChartPlus ξ ≠ 0 :=
    (ParametricSurface.surfaceAreaElement_ne_zero_iff oloidChartPlus ξ).mp
      (surfaceAreaElement_oloidChartPlus_ne_zero hξ_mem)
  set N := ParametricSurface.unitNormal oloidChartPlus ξ
  have hsmul : ν = inner ℝ N ν • N :=
    ParametricSurface.eq_smul_unitNormal_of_mem_orthogonal hnc_ne horth
  have hN_norm : ‖N‖ = 1 := ParametricSurface.norm_unitNormal_of_ne_zero hnc_ne
  have hc_abs : |inner ℝ N ν| = 1 := by
    have hnorm := congrArg norm hsmul
    rw [hν.1, norm_smul, Real.norm_eq_abs, hN_norm, mul_one] at hnorm
    exact hnorm.symm
  have hmid_mem : oloidSolidParam 0 m t ∈ unitOloid :=
    oloidSolidParam_mem_unitOloid ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hξ.1) ht_icc
  have hsub_mid : oloidSolidParam 0 m t - oloidChartPlus ξ =
      mkVec3 0 0 (-oloidParamZ m t) := by
    ext i
    fin_cases i
    · change oloidSolidParam 0 m t 0 - oloidChartPlus ξ 0 = 0
      simp [m, t, oloidChartPlus_def, oloidParamPlus_apply_zero, oloidParamX_def]
    · change oloidSolidParam 0 m t 1 - oloidChartPlus ξ 1 = 0
      simp [m, t, oloidChartPlus_def, oloidParamPlus_apply_one, oloidParamY_def]
    · change oloidSolidParam 0 m t 2 - oloidChartPlus ξ 2 = -oloidParamZ m t
      simp [m, t, oloidChartPlus_def, oloidParamPlus_apply_two]
  have hz_pos : 0 < oloidParamZ m t := by
    rw [oloidParamZ_def]
    exact div_pos (mul_pos hξ.1.1 (Real.sqrt_pos.mpr (two_cos_add_one_pos_bs hξ.2)))
      (cos_add_one_pos_bs ht_icc)
  have hN2_pos : 0 < N 2 := by
    dsimp [N]
    rw [unitNormal_oloidChartPlus_eq hξ_mem]
    change 0 < ‖supportingNormalVec t‖⁻¹ * supportingNormalVec t 2
    have hw_pos : 0 < ‖supportingNormalVec t‖ :=
      norm_pos_iff.mpr (supportingNormalVec_ne_zero ht_icc)
    refine mul_pos (inv_pos.mpr hw_pos) ?_
    simp only [supportingNormalVec, mkVec3_apply_two]
    exact Real.sqrt_pos.mpr (two_cos_add_one_pos_bs hξ.2)
  have hN_mid_neg : inner ℝ N (oloidSolidParam 0 m t - oloidChartPlus ξ) < 0 := by
    rw [hsub_mid, real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    nlinarith
  have hν_mid : inner ℝ ν (oloidSolidParam 0 m t - oloidChartPlus ξ) ≤ 0 :=
    hν.2 (oloidSolidParam 0 m t) hmid_mem
  rw [hsmul, real_inner_smul_left] at hν_mid
  rcases abs_eq zero_le_one |>.mp hc_abs with hc1 | hcm1
  · rw [hc1, one_smul] at hsmul
    exact hsmul
  · exfalso
    rw [hcm1] at hν_mid
    linarith

/-- On `oloidParamOpenRect`, `oloidOutwardNormal (oloidChartPlus ξ)` agrees with
`ParametricSurface.unitNormal oloidChartPlus ξ`. -/
theorem oloidOutwardNormal_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    oloidOutwardNormal (oloidChartPlus ξ) = ParametricSurface.unitNormal oloidChartPlus ξ := by
  classical
  have hex : ∃ ν, IsOloidOutwardNormal (oloidChartPlus ξ) ν :=
    ⟨ParametricSurface.unitNormal oloidChartPlus ξ,
      isOloidOutwardNormal_unitNormal_oloidChartPlus hξ⟩
  dsimp only [oloidOutwardNormal]
  split_ifs
  exact eq_unitNormal_oloidChartPlus_of_isOloidOutwardNormal hξ (Classical.choose_spec hex)

private lemma reflectZ_involutive (p : EuclideanSpace ℝ (Fin 3)) :
    reflectZ (reflectZ p) = p := by
  ext i
  fin_cases i <;> simp

theorem isOloidOutwardNormal_reflectZ_iff (p ν : EuclideanSpace ℝ (Fin 3)) :
    IsOloidOutwardNormal (reflectZ p) (reflectZ ν) ↔ IsOloidOutwardNormal p ν := by
  simp only [IsOloidOutwardNormal, reflectZ.norm_map]
  refine and_congr Iff.rfl ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have hq' : reflectZ q ∈ unitOloid := by
      rw [← image_reflectZ_unitOloid]
      exact Set.mem_image_of_mem _ hq
    have hle := h (reflectZ q) hq'
    rwa [← reflectZ.map_sub, reflectZ.inner_map_map] at hle
  · have hq' : reflectZ q ∈ unitOloid := by
      rw [← image_reflectZ_unitOloid]
      exact Set.mem_image_of_mem _ hq
    have hle := h (reflectZ q) hq'
    have heq : q - reflectZ p = reflectZ (reflectZ q - p) := by
      rw [reflectZ.map_sub, reflectZ_involutive]
    rw [heq, reflectZ.inner_map_map]
    exact hle

/-- On `oloidParamOpenRect`, `oloidOutwardNormal (oloidChartMinus ξ)` equals
`reflectZ (ParametricSurface.unitNormal oloidChartPlus ξ)`. -/
theorem oloidOutwardNormal_oloidChartMinus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    oloidOutwardNormal (oloidChartMinus ξ) =
      reflectZ (ParametricSurface.unitNormal oloidChartPlus ξ) := by
  classical
  have hchart : oloidChartMinus ξ = reflectZ (oloidChartPlus ξ) := by
    rw [oloidChartMinus_eq_reflectZ_comp, Function.comp_apply]
  rw [hchart]
  have hex : ∃ ν, IsOloidOutwardNormal (reflectZ (oloidChartPlus ξ)) ν :=
    ⟨reflectZ (ParametricSurface.unitNormal oloidChartPlus ξ),
      (isOloidOutwardNormal_reflectZ_iff _ _).mpr
        (isOloidOutwardNormal_unitNormal_oloidChartPlus hξ)⟩
  dsimp only [oloidOutwardNormal]
  split_ifs
  set ν₀ := Classical.choose hex
  have hspec : IsOloidOutwardNormal (reflectZ (oloidChartPlus ξ)) ν₀ := Classical.choose_spec hex
  have hspec' : IsOloidOutwardNormal (oloidChartPlus ξ) (reflectZ ν₀) := by
    rw [← isOloidOutwardNormal_reflectZ_iff, reflectZ_involutive]
    exact hspec
  have heq := eq_unitNormal_oloidChartPlus_of_isOloidOutwardNormal hξ hspec'
  have hres := congrArg reflectZ heq
  rwa [reflectZ_involutive] at hres

/-! ### Intrinsic boundary flux integral via `ParametricSurface.Area` -/

theorem surfaceAreaElement_smul_unitNormal_oloidChartPlus {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ oloidParamOpenRect) :
    ParametricSurface.surfaceAreaElement oloidChartPlus ξ •
        ParametricSurface.unitNormal oloidChartPlus ξ =
      oloidNormalPlus (ξ 0) (ξ 1) := by
  have hnc_ne : ParametricSurface.normalCross oloidChartPlus ξ ≠ 0 :=
    (ParametricSurface.surfaceAreaElement_ne_zero_iff oloidChartPlus ξ).mp
      (surfaceAreaElement_oloidChartPlus_ne_zero hξ)
  rw [ParametricSurface.surfaceAreaElement_def, ParametricSurface.unitNormal_def, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnc_ne), one_smul, normalCross_oloidChartPlus hξ]

theorem integrableOn_oloidProd_of_bound {G : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry G)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)))
    (hbnd : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      |G m t| ≤ C * (1 / Real.sqrt (2 * Real.cos t + 1))) :
    IntegrableOn (fun q : ℝ × ℝ ↦ G q.1 q.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let F : ℝ × ℝ → ℝ := fun q ↦ G q.1 q.2
  have h1 : Integrable (fun _ : ℝ ↦ C) (volume.restrict M) :=
    integrableOn_const (by simp [M, Real.volume_Ioo])
  have h2 : Integrable (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.cos t + 1)) (volume.restrict T) :=
    integrableOn_inv_sqrt_two_cos_add_one.mono_set Ioo_subset_Ioc_self
  have hdom : Integrable (fun q : ℝ × ℝ ↦ C * (1 / Real.sqrt (2 * Real.cos q.2 + 1)))
      ((volume.restrict M).prod (volume.restrict T)) :=
    h1.mul_prod h2
  have hcontF : ContinuousOn F (M ×ˢ T) := hcont
  have hm_int : Integrable F ((volume.restrict M).prod (volume.restrict T)) := by
    refine hdom.mono' ?_ ?_
    · have hae : AEStronglyMeasurable F (volume.restrict (M ×ˢ T)) :=
        hcontF.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hae
    · have hmem : ∀ᵐ q ∂((volume.restrict M).prod (volume.restrict T)), q ∈ M ×ˢ T := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with q hq
      exact hbnd q.1 hq.1 q.2 hq.2
  simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hm_int

/-- Reduction of the intrinsic 2D Hausdorff boundary surface integral over `frontier unitOloid`
for a `reflectZ`-equivariant vector field `F` to the 2D chart integral over `oloidParamOpenRect`. -/
theorem integral_frontier_unitOloid_eq_chart_integral
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (href : ∀ p, F (reflectZ p) = reflectZ (F p))
    (hInt : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        2 * inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)))
      oloidParamOpenRect) :
    (∫ p in frontier unitOloid, inner ℝ (F p) (oloidOutwardNormal p) ∂μHE[2]) =
      ∫ ξ in oloidParamOpenRect,
        2 * inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ inner ℝ (F p) (oloidOutwardNormal p)
  have hsingle : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)))
      oloidParamOpenRect := by
    have hsmul : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) •
            (2 * inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1))))
        oloidParamOpenRect :=
      hInt.smul (1 / 2 : ℝ)
    refine hsmul.congr_fun (fun ξ _ ↦ ?_) measurableSet_oloidParamOpenRect
    simp only [smul_eq_mul]
    ring
  have hpoint0 : ∀ ξ ∈ oloidParamOpenRect,
      g (oloidChart 0 ξ) * ParametricSurface.surfaceAreaElement (oloidChart 0) ξ =
        inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) := by
    intro ξ hξ
    rw [oloidChart_zero]
    dsimp only [g]
    rw [oloidOutwardNormal_oloidChartPlus hξ, mul_comm, ← real_inner_smul_right,
      surfaceAreaElement_smul_unitNormal_oloidChartPlus hξ, oloidChartPlus_def]
  have hpoint1 : ∀ ξ ∈ oloidParamOpenRect,
      g (oloidChart 1 ξ) * ParametricSurface.surfaceAreaElement (oloidChart 1) ξ =
        inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) := by
    intro ξ hξ
    rw [oloidChart_one]
    dsimp only [g]
    have hchart : oloidChartMinus ξ = reflectZ (oloidChartPlus ξ) := by
      rw [oloidChartMinus_eq_reflectZ_comp, Function.comp_apply]
    rw [oloidOutwardNormal_oloidChartMinus hξ, hchart, href, reflectZ.inner_map_map,
      surfaceAreaElement_oloidChartMinus hξ, mul_comm, ← real_inner_smul_right,
      surfaceAreaElement_smul_unitNormal_oloidChartPlus hξ, oloidChartPlus_def]
  have hpoint : ∀ j : Fin 2, ∀ ξ ∈ oloidParamOpenRect,
      g (oloidChart j ξ) * ParametricSurface.surfaceAreaElement (oloidChart j) ξ =
        inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) := by
    intro j
    fin_cases j
    · exact hpoint0
    · exact hpoint1
  have hj_diff : ∀ j : Fin 2, ∀ ξ ∈ oloidParamOpenRect,
      DifferentiableAt ℝ (oloidChart j) ξ := by
    intro j ξ hξ
    fin_cases j
    · change DifferentiableAt ℝ (oloidChart 0) ξ
      rw [oloidChart_zero]
      exact differentiableAt_oloidChartPlus hξ
    · change DifferentiableAt ℝ (oloidChart 1) ξ
      rw [oloidChart_one]
      exact differentiableAt_oloidChartMinus hξ
  have hj_ne : ∀ j : Fin 2, ∀ ξ ∈ oloidParamOpenRect,
      ParametricSurface.surfaceAreaElement (oloidChart j) ξ ≠ 0 := by
    intro j ξ hξ
    fin_cases j
    · change ParametricSurface.surfaceAreaElement (oloidChart 0) ξ ≠ 0
      rw [oloidChart_zero]
      exact surfaceAreaElement_oloidChartPlus_ne_zero hξ
    · change ParametricSurface.surfaceAreaElement (oloidChart 1) ξ ≠ 0
      rw [oloidChart_one]
      exact surfaceAreaElement_oloidChartMinus_ne_zero hξ
  have hj_inj : ∀ j : Fin 2, Set.InjOn (oloidChart j) oloidParamOpenRect := by
    intro j
    fin_cases j
    · change Set.InjOn (oloidChart 0) oloidParamOpenRect
      rw [oloidChart_zero]
      exact injOn_oloidChartPlus
    · change Set.InjOn (oloidChart 1) oloidParamOpenRect
      rw [oloidChart_one]
      exact injOn_oloidChartMinus
  have hj_int : ∀ j : Fin 2, IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ParametricSurface.surfaceAreaElement (oloidChart j) ξ • g (oloidChart j ξ))
      oloidParamOpenRect := by
    intro j
    refine hsingle.congr_fun (fun ξ hξ ↦ ?_) measurableSet_oloidParamOpenRect
    rw [smul_eq_mul, mul_comm]
    exact (hpoint j ξ hξ).symm
  have hg_int : IntegrableOn g (frontier unitOloid) μHE[2] :=
    (ParametricSurface.integrableOn_biUnion_iff_forall_integrableOn_surfaceAreaElement
      (fun _ ↦ measurableSet_oloidParamOpenRect) hj_diff hj_ne hj_inj
      frontier_unitOloid_ae_eq_iUnion).mpr hj_int
  have hdisj : Pairwise (Function.onFun (AEDisjoint (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))))
      fun j : Fin 2 ↦ oloidChart j '' oloidParamOpenRect) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change AEDisjoint μHE[2]
        (oloidChart 0 '' oloidParamOpenRect) (oloidChart 1 '' oloidParamOpenRect)
      rw [oloidChart_zero, oloidChart_one]
      exact disjoint_oloidChartPlus_oloidChartMinus.aedisjoint
    · change AEDisjoint μHE[2]
        (oloidChart 1 '' oloidParamOpenRect) (oloidChart 0 '' oloidParamOpenRect)
      rw [oloidChart_zero, oloidChart_one]
      exact disjoint_oloidChartPlus_oloidChartMinus.symm.aedisjoint
    · exact absurd rfl hij
  have hsum := ParametricSurface.integral_biUnion_eq_sum_integral_surfaceAreaElement
    (fun _ ↦ measurableSet_oloidParamOpenRect) hj_diff hj_ne hj_inj
    hdisj frontier_unitOloid_ae_eq_iUnion hg_int
  change ∫ x in frontier unitOloid, g x ∂μHE[2] = _
  rw [hsum, Fin.sum_univ_two]
  have h0 :
      ∫ ξ in oloidParamOpenRect,
          g (oloidChart 0 ξ) * ParametricSurface.surfaceAreaElement (oloidChart 0) ξ =
        ∫ ξ in oloidParamOpenRect,
          inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) :=
    setIntegral_congr_fun measurableSet_oloidParamOpenRect hpoint0
  have h1 :
      ∫ ξ in oloidParamOpenRect,
          g (oloidChart 1 ξ) * ParametricSurface.surfaceAreaElement (oloidChart 1) ξ =
        ∫ ξ in oloidParamOpenRect,
          inner ℝ (F (oloidParamPlus (ξ 0) (ξ 1))) (oloidNormalPlus (ξ 0) (ξ 1)) :=
    setIntegral_congr_fun measurableSet_oloidParamOpenRect hpoint1
  rw [h0, h1, ← two_mul, ← integral_const_mul]

/-- Conversion of the intrinsic boundary flux integral over `frontier unitOloid` into the iterated
double integral $\int_0^1 \int_{-2\pi/3}^{2\pi/3} 2 \langle F(P_+(m,t)), N_+(m,t) \rangle
\,\mathrm{d}t\,\mathrm{d}m$ matching `\eqref{eq:intixx}` and `\eqref{eq:intiyy}`. -/
theorem integral_frontier_unitOloid_eq_iterated
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (href : ∀ p, F (reflectZ p) = reflectZ (F p))
    (hInt : IntegrableOn
      (fun q : ℝ × ℝ ↦
        2 * inner ℝ (F (oloidParamPlus q.1 q.2)) (oloidNormalPlus q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3))) :
    (∫ p in frontier unitOloid, inner ℝ (F p) (oloidOutwardNormal p) ∂μHE[2]) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        2 * inner ℝ (F (oloidParamPlus m t)) (oloidNormalPlus m t) := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let G : ℝ → ℝ → ℝ := fun m t ↦
    2 * inner ℝ (F (oloidParamPlus m t)) (oloidNormalPlus m t)
  have hpre : EuclideanGeometry.planarMeasurableEquiv ⁻¹' (M ×ˢ T) = oloidParamOpenRect := by
    ext ξ
    simp [M, T, mem_oloidParamOpenRect_iff]
  have hcomp :
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ G (ξ 0) (ξ 1)) =
        fun ξ ↦ G (EuclideanGeometry.planarMeasurableEquiv ξ).1
          (EuclideanGeometry.planarMeasurableEquiv ξ).2 := by
    ext ξ
    simp [G]
  have hInt_rect : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ G (ξ 0) (ξ 1))
      oloidParamOpenRect := by
    rw [← hpre, hcomp]
    exact (EuclideanGeometry.volume_preserving_planarMeasurableEquiv.integrableOn_comp_preimage
      EuclideanGeometry.planarMeasurableEquiv.measurableEmbedding).mpr
      (by simpa only [Measure.volume_eq_prod] using hInt)
  rw [integral_frontier_unitOloid_eq_chart_integral href hInt_rect]
  have hs := EuclideanGeometry.volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
    EuclideanGeometry.planarMeasurableEquiv.measurableEmbedding
    (fun q : ℝ × ℝ ↦ G q.1 q.2) (M ×ˢ T)
  have hcov : ∫ ξ in oloidParamOpenRect, G (ξ 0) (ξ 1) = ∫ q in M ×ˢ T, G q.1 q.2 := by
    rw [← hpre, hcomp]
    simpa only [Measure.volume_eq_prod] using hs
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ G q.1 q.2)
      ((volume.restrict M).prod (volume.restrict T)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hInt
  have hprod : ∫ q in M ×ˢ T, G q.1 q.2 = ∫ m in M, ∫ t in T, G m t := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integral_prod (fun q : ℝ × ℝ ↦ G q.1 q.2) hint_prod
  rw [hcov, hprod]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

end Papers.arxiv_2603_15145
