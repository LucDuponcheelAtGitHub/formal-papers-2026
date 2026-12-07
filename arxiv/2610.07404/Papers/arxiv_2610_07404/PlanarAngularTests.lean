module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_07404.ProjectedOrders

import Papers.arxiv_2610_07404.PlanarAngularDistribution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Planar Angular Representation and Homogeneous Test Functions

This module formalizes Section 2.2 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`), building on
`Papers.«arxiv-2610.07404».ProjectedOrders`:

1. **Planar angular representation** (`angular_representation_smooth`,
   `angular_representation_even_posHom`): every even, convex, positively homogeneous degree-`1`
   function `φ : ℝ² → ℝ` admits a finite nonnegative Borel measure `μ` on `[0, π)` (given by
   `(h + h'') dθ` when `φ` is `C²` away from `0`) satisfying
   `φ(x) = (1 / 2) ∫_{[0, π)} |⟪v_θ, x⟫| dμ(θ)` for all `x : ℝ²`, whose `π`-periodic extension
   `μ_per` satisfies `μ_per = h + h''` in the sense of Schwartz distributions.
2. **Homogeneous and translated homogeneous test functions**
   (`IsSymmetricRV.integral_even_posHom_le_of_projectedConvexOrderRV`,
   `IsSymmetricRV.integral_posHom_le_of_projectedConvexOrderRV`,
   `IsSymmetricRV.integral_gauge_le_of_projectedConvexOrderRV`,
   `projectedConvexOrderRV_iff_forall_translate_even_posHom`): for symmetric planar `L¹` laws,
   `ProjectedConvexOrderRV` implies comparison against all positively homogeneous degree-`1` convex
   functions (including gauges of open convex sets containing `0`), and for general planar `L¹`
   laws `ProjectedConvexOrderRV` is equivalent to comparison against all translates of even
   positively homogeneous degree-`1` convex functions.

## Main declarations

* `Papers.arxiv_2610_07404.planarDirVec` and `Papers.arxiv_2610_07404.planarNormalVec`:
  planar unit frame `u_θ = (cos θ, sin θ)` and `v_θ = (-sin θ, cos θ)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2610_07404.angular_representation_smooth`: explicit `(h + h'') dθ` angular
  integral representation for `C²(ℝ² \ {0})` even convex positively homogeneous degree-`1`
  functions.
* `Papers.arxiv_2610_07404.angular_representation_even_posHom`: general Borel measure angular
  representation on `[0, π)` and `π`-periodic distributional identity `μ_per = h + h''` for any
  even convex positively homogeneous degree-`1` function on `ℝ²`.
* `Papers.«arxiv-2610.07404».IsSymmetricRV.integral_even_posHom_le_of_projectedConvexOrderRV`:
  homogeneous test-function inequality for symmetric planar laws.
* `Papers.«arxiv-2610.07404».IsSymmetricRV.integral_posHom_le_of_projectedConvexOrderRV` and
  `Papers.«arxiv-2610.07404».IsSymmetricRV.integral_gauge_le_of_projectedConvexOrderRV`:
  extensions to non-even positively homogeneous convex functions and Minkowski gauges.
* `Papers.«arxiv-2610.07404».projectedConvexOrderRV_iff_forall_translate_even_posHom`:
  equivalence between `ProjectedConvexOrderRV` and comparison against all translates of even
  convex positively homogeneous degree-`1` functions on `ℝ²`.

## Source correspondence

* Section 2.2, Lemma 2: `angular_representation_smooth`, `angular_representation_even_posHom`.
* Section 2.2, Proposition 1 and Remark 7:
  `IsSymmetricRV.integral_even_posHom_le_of_projectedConvexOrderRV`,
  `IsSymmetricRV.integral_posHom_le_of_projectedConvexOrderRV`,
  `IsSymmetricRV.integral_gauge_le_of_projectedConvexOrderRV`.
* Section 2.2, Proposition 2: `projectedConvexOrderRV_iff_forall_translate_even_posHom`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Planar frame and angular representation of even 1-homogeneous convex functions -/

section AngularRepresentation

/-- Planar unit direction vector `u_θ = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarDirVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Planar orthogonal unit vector `v_θ = (-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarNormalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

@[simp, grind =]
lemma planarDirVec_zero_coord (θ : ℝ) : (planarDirVec θ).ofLp 0 = Real.cos θ := by rfl

@[simp, grind =]
lemma planarDirVec_one_coord (θ : ℝ) : (planarDirVec θ).ofLp 1 = Real.sin θ := by rfl

@[simp, grind =]
lemma planarNormalVec_zero_coord (θ : ℝ) : (planarNormalVec θ).ofLp 0 = -Real.sin θ := by rfl

@[simp, grind =]
lemma planarNormalVec_one_coord (θ : ℝ) : (planarNormalVec θ).ofLp 1 = Real.cos θ := by rfl

lemma norm_planarDirVec (θ : ℝ) : ‖planarDirVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

lemma norm_planarNormalVec (θ : ℝ) : ‖planarNormalVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sin_sq_add_cos_sq]

lemma planarDirVec_ne_zero (θ : ℝ) : planarDirVec θ ≠ 0 := by
  intro h
  have h1 := norm_planarDirVec θ
  rw [h, norm_zero] at h1
  norm_num at h1

lemma planarNormalVec_mem_sphere (θ : ℝ) :
    planarNormalVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_planarNormalVec]

lemma planarDirVec_add_pi (θ : ℝ) : planarDirVec (θ + Real.pi) = -planarDirVec θ := by
  ext i
  fin_cases i <;> simp [planarDirVec, Real.cos_add_pi, Real.sin_add_pi]

lemma planarDirVec_periodic : Function.Periodic planarDirVec (2 * Real.pi) := fun θ ↦ by
  ext i
  fin_cases i <;> simp [planarDirVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma planarNormalVec_add_pi (θ : ℝ) : planarNormalVec (θ + Real.pi) = -planarNormalVec θ := by
  ext i
  fin_cases i <;> simp [planarNormalVec, Real.cos_add_pi, Real.sin_add_pi]

lemma inner_planarNormalVec_planarDirVec (θ t : ℝ) :
    ⟪planarNormalVec θ, planarDirVec t⟫ = Real.sin (t - θ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarDirVec_zero_coord, planarDirVec_one_coord,
    planarNormalVec_zero_coord, planarNormalVec_one_coord, Real.sin_sub]
  ring

lemma hasDerivAt_planarDirVec (θ : ℝ) : HasDerivAt planarDirVec (planarNormalVec θ) θ := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hvec : HasDerivAt (fun t : ℝ ↦ ![Real.cos t, Real.sin t])
      ![-Real.sin θ, Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  have hcomp := L.hasFDerivAt.comp_hasDerivAt θ hvec
  change HasDerivAt (fun t ↦ L ![Real.cos t, Real.sin t]) (L ![-Real.sin θ, Real.cos θ]) θ at hcomp
  exact hcomp

lemma hasDerivAt_planarNormalVec (θ : ℝ) : HasDerivAt planarNormalVec (-planarDirVec θ) θ := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hvec : HasDerivAt (fun t : ℝ ↦ ![-Real.sin t, Real.cos t])
      ![-Real.cos θ, -Real.sin θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · simpa using Real.hasDerivAt_cos θ
  have hcomp := L.hasFDerivAt.comp_hasDerivAt θ hvec
  have heq : L ![-Real.cos θ, -Real.sin θ] = -planarDirVec θ := by
    ext i; fin_cases i <;> simp [L, planarDirVec]
  change HasDerivAt (fun t ↦ L ![-Real.sin t, Real.cos t])
    (L ![-Real.cos θ, -Real.sin θ]) θ at hcomp
  rw [heq] at hcomp
  exact hcomp

lemma contDiff_planarDirVec {n : WithTop ℕ∞} : ContDiff ℝ n planarDirVec := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hvec : ContDiff ℝ n (fun t : ℝ ↦ ![Real.cos t, Real.sin t]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  exact L.contDiff.comp hvec

private lemma continuous_planarNormalVec : Continuous planarNormalVec := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  change Continuous fun θ ↦ L ![-Real.sin θ, Real.cos θ]
  refine L.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

private lemma hasDerivAt_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have h'c1 : ContDiff ℝ 1 (deriv f) := by
    rw [show deriv f = fun s ↦ fderiv ℝ f s 1 from
      funext fun s ↦ by rw [fderiv_apply_one_eq_deriv]]
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd := (h'c1.differentiable one_ne_zero t).hasDerivAt
  rwa [← iteratedDeriv_one (f := deriv f), ← iteratedDeriv_succ' (n := 1)] at hd

private lemma continuous_iteratedDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (iteratedDeriv 2 f) := by
  have : iteratedDeriv 2 f = deriv (deriv f) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [this, show deriv f = fun t ↦ fderiv ℝ f t 1 from
    funext fun t ↦ by rw [fderiv_apply_one_eq_deriv]]
  have h'c1 : ContDiff ℝ 1 (fun t ↦ fderiv ℝ f t 1) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [show deriv (fun t ↦ fderiv ℝ f t 1) = fun t ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t 1) t 1 from
    funext fun t ↦ by rw [fderiv_apply_one_eq_deriv]]
  exact (h'c1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Polar representation of any point `x : ℝ²` as `‖x‖ • planarDirVec θ`. -/
lemma exists_polar_planarDirVec (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), x = ‖x‖ • planarDirVec θ := by
  by_cases hx : x = 0
  · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, by simp [hx]⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let z : ℂ := ⟨x.ofLp 0 / ‖x‖, x.ofLp 1 / ‖x‖⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
      have hsq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      dsimp [z, Complex.normSq_apply]
      field_simp [hpos.ne']
      linarith
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
    have hcos_sin : Real.cos (Complex.arg z) = x.ofLp 0 / ‖x‖ ∧
        Real.sin (Complex.arg z) = x.ofLp 1 / ‖x‖ := by
      have h1 := Complex.cos_arg hz_ne
      have h2 := Complex.sin_arg z
      rw [hz_norm, div_one] at h1 h2
      exact ⟨h1, h2⟩
    let α : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hα_mem : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
      have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
      dsimp [α]
      split_ifs with h
      · exact ⟨h, hle.trans_lt (by linarith [Real.pi_pos])⟩
      · constructor <;> linarith
    refine ⟨α, hα_mem, ?_⟩
    have hcs : Real.cos α = x.ofLp 0 / ‖x‖ ∧ Real.sin α = x.ofLp 1 / ‖x‖ := by
      dsimp [α]
      split_ifs
      · exact hcos_sin
      · simp [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos_sin.1, hcos_sin.2]
    ext i
    fin_cases i
    · simp [planarDirVec, hcs.1, mul_div_cancel₀ _ hpos.ne']
    · simp [planarDirVec, hcs.2, mul_div_cancel₀ _ hpos.ne']

/-- Uniform continuity on `ℝ` of a continuous `π`-periodic function. -/
private lemma uniformContinuous_of_continuous_periodic {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h Real.pi) : UniformContinuous h := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have huc :=
    (isCompact_Icc (a := (-Real.pi : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
      hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨min δ (Real.pi / 2), lt_min hδ_pos (half_pos Real.pi_pos), fun x y hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos x 0
  have hx' : x + k • Real.pi ∈ Set.Icc (-Real.pi) (2 * Real.pi) := by
    rcases hk.1 with ⟨h0, hpi⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy' : y + k • Real.pi ∈ Set.Icc (-Real.pi) (2 * Real.pi) := by
    rcases hk.1 with ⟨h0, hpi⟩
    have hd : |y - x| < Real.pi / 2 := by
      rw [Real.dist_eq, abs_sub_comm] at hxy
      exact hxy.trans_le (min_le_right _ _)
    rw [abs_lt] at hd
    rw [zero_add] at hpi
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hxy' : dist (x + k • Real.pi) (y + k • Real.pi) < δ := by
    rw [Real.dist_eq] at hxy ⊢
    simpa [add_sub_add_right_eq_sub] using hxy.trans_le (min_le_left _ _)
  rw [← hper.zsmul k x, ← hper.zsmul k y]
  exact hδ _ hx' _ hy' hxy'

/-- Subadditive / positively homogeneous degree-`1` convex functions on `ℝ²` are Lipschitz. -/
private lemma lipschitzWith_of_convex_posHom
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hcont : Continuous φ := by
    rw [← continuousOn_univ]
    exact ConvexOn.continuousOn isOpen_univ hφ_conv
  have hsubadd : ∀ x y : EuclideanSpace ℝ (Fin 2), φ (x + y) ≤ φ x + φ y := by
    intro x y
    have hmid := hφ_conv.2 (mem_univ ((2 : ℝ) • x)) (mem_univ ((2 : ℝ) • y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h1 : (1 / 2 : ℝ) • (2 : ℝ) • x + (1 / 2 : ℝ) • (2 : ℝ) • y = x + y := by
      simp only [smul_smul]; norm_num
    rw [h1, hφ_hom 2 x (by norm_num), hφ_hom 2 y (by norm_num)] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hS_comp : IsCompact S := isCompact_sphere _ _
  have hS_ne : S.Nonempty := ⟨planarDirVec 0, by
    rw [Metric.mem_sphere, dist_zero_right, norm_planarDirVec]⟩
  obtain ⟨u, _, hu_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 2), φ x ≤ max (φ u) 0 * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · have h0 : φ 0 = 0 := by simpa using hφ_hom 0 0 le_rfl
      simp [hx, h0]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hw : w ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      have hxw : x = ‖x‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hpos.ne']
      conv_lhs => rw [hxw, hφ_hom ‖x‖ w hpos.le]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hu_max hw).trans (le_max_left _ _)) hpos.le
  set K₀ : ℝ := max (φ u) 0
  have hK₀_nn : 0 ≤ K₀ := le_max_right _ _
  refine ⟨⟨K₀, hK₀_nn⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : φ x - φ y ≤ φ (x - y) := by
    have := hsubadd y (x - y)
    rw [add_sub_cancel] at this
    linarith
  have h2 : φ y - φ x ≤ φ (y - x) := by
    have := hsubadd x (y - x)
    rw [add_sub_cancel] at this
    linarith
  have hle1 : φ (x - y) ≤ K₀ * ‖x - y‖ := hbound (x - y)
  have hle2 : φ (y - x) ≤ K₀ * ‖x - y‖ := by
    simpa only [norm_sub_rev] using hbound (y - x)
  change -(K₀ * ‖x - y‖) ≤ φ x - φ y ∧ φ x - φ y ≤ K₀ * ‖x - y‖
  exact ⟨by linarith, by linarith⟩

/-- **Smooth angular representation (Lemma 2, smooth case)**:
let `φ : ℝ² → ℝ` be even, convex, positively homogeneous of degree `1`, and `C²` on `ℝ² \ {0}`.
Setting `h(θ) = φ(u_θ)`, we have `h` `π`-periodic and `C²`, `0 ≤ h(θ) + h''(θ)` everywhere,
`h(θ) = (1/2) ∫_θ^{θ+π} sin(t - θ) (h(t) + h''(t)) dt`, and
`φ(x) = (1/2) ∫ θ in 0..π, |⟪v_θ, x⟫| * (h(θ) + h''(θ))` for all `x : ℝ²`. -/
theorem angular_representation_smooth
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_even : ∀ x, φ (-x) = φ x)
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x)
    (hφ_c2 : ContDiffOn ℝ 2 φ ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ)) :
    let h : ℝ → ℝ := fun θ ↦ φ (planarDirVec θ)
    Function.Periodic h Real.pi ∧ ContDiff ℝ 2 h ∧
      (∀ θ : ℝ, 0 ≤ h θ + iteratedDeriv 2 h θ) ∧
      (∀ θ : ℝ, h θ = (1 / 2 : ℝ) *
        ∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * (h t + iteratedDeriv 2 h t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), φ x = (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, |⟪planarNormalVec θ, x⟫| * (h θ + iteratedDeriv 2 h θ)) := by
  intro h
  have hper : Function.Periodic h Real.pi := fun θ ↦ by
    dsimp only [h]
    rw [planarDirVec_add_pi, hφ_even]
  have hc2 : ContDiff ℝ 2 h := by
    refine hφ_c2.comp_contDiff (contDiff_planarDirVec) fun θ ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact planarDirVec_ne_zero θ
  have hpos : ∀ θ : ℝ, 0 ≤ h θ + iteratedDeriv 2 h θ := by
    intro θ
    have hφ_at : ContDiffAt ℝ 2 φ (planarDirVec θ) :=
      hφ_c2.contDiffAt (isOpen_compl_singleton.mem_nhds (planarDirVec_ne_zero θ))
    have hcurve : iteratedDeriv 2 h θ =
        fderiv ℝ (fderiv ℝ φ) (planarDirVec θ) (planarNormalVec θ) (planarNormalVec θ) +
          fderiv ℝ φ (planarDirVec θ) (-planarDirVec θ) := by
      have h1 := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) (f := φ) (γ := planarDirVec) (t := θ)
        hφ_at (contDiff_planarDirVec.contDiffAt)
      have hd1 : deriv planarDirVec θ = planarNormalVec θ := (hasDerivAt_planarDirVec θ).deriv
      have hd2 : iteratedDeriv 2 planarDirVec θ = -planarDirVec θ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have heq : deriv planarDirVec = planarNormalVec :=
          funext fun t ↦ (hasDerivAt_planarDirVec t).deriv
        rw [heq]
        exact (hasDerivAt_planarNormalVec θ).deriv
      rw [hd1, hd2] at h1
      exact h1
    have heuler : fderiv ℝ φ (planarDirVec θ) (planarDirVec θ) = h θ := by
      have hray : HasDerivAt (fun r : ℝ ↦ φ (r • planarDirVec θ))
          (fderiv ℝ φ (planarDirVec θ) (planarDirVec θ)) 1 := by
        have hsmul : HasDerivAt (fun r : ℝ ↦ r • planarDirVec θ) (planarDirVec θ) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const (planarDirVec θ)
        have hφ_1 : DifferentiableAt ℝ φ ((1 : ℝ) • planarDirVec θ) := by
          rw [one_smul]; exact hφ_at.differentiableAt (by norm_num)
        have hcomp := hφ_1.hasFDerivAt.comp_hasDerivAt 1 hsmul
        rw [one_smul] at hcomp
        exact hcomp
      have hray2 : HasDerivAt (fun r : ℝ ↦ r * h θ) (h θ) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (h θ)
      have hev : (fun r : ℝ ↦ φ (r • planarDirVec θ)) =ᶠ[𝓝 (1 : ℝ)] fun r ↦ r * h θ :=
        eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun r hr ↦ hφ_hom r _ hr.le
      exact (hray.congr_of_eventuallyEq hev.symm).unique hray2
    have hhess_nn : 0 ≤ fderiv ℝ (fderiv ℝ φ) (planarDirVec θ)
        (planarNormalVec θ) (planarNormalVec θ) := by
      let g : ℝ → ℝ := fun t ↦ φ (planarDirVec θ + t • planarNormalVec θ)
      have hg_conv : ConvexOn ℝ Set.univ g := by
        refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
        dsimp only [g]
        have harg : planarDirVec θ + (a • s + b • t) • planarNormalVec θ =
            a • (planarDirVec θ + s • planarNormalVec θ) +
              b • (planarDirVec θ + t • planarNormalVec θ) := by
          simp only [smul_eq_mul, smul_add, smul_smul]
          calc planarDirVec θ + (a * s + b * t) • planarNormalVec θ
              = (a + b) • planarDirVec θ + (a * s + b * t) • planarNormalVec θ := by
                  rw [hab, one_smul]
            _ = _ := by module
        rw [harg]
        exact hφ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
      have hne_line : ∀ t : ℝ, planarDirVec θ + t • planarNormalVec θ ≠ 0 := by
        intro t hzero
        have hnorm_sq : ‖planarDirVec θ + t • planarNormalVec θ‖ ^ 2 = 1 + t ^ 2 := by
          rw [norm_add_sq_real, norm_planarDirVec, norm_smul, Real.norm_eq_abs,
            norm_planarNormalVec, mul_one, real_inner_smul_right,
            show ⟪planarDirVec θ, planarNormalVec θ⟫ = 0 by
              rw [real_inner_comm, inner_planarNormalVec_planarDirVec, sub_self, Real.sin_zero]]
          ring_nf; rw [sq_abs]
        rw [hzero, norm_zero] at hnorm_sq
        nlinarith [sq_nonneg t]
      have hg_c2 : ContDiff ℝ 2 g := by
        refine hφ_c2.comp_contDiff (contDiff_const.add (contDiff_id.smul contDiff_const))
          fun t ↦ ?_
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact hne_line t
      have hg_deriv : deriv g = fun t ↦ fderiv ℝ φ (planarDirVec θ + t • planarNormalVec θ)
          (planarNormalVec θ) := funext fun t ↦ by
        have hφ_t : ContDiffAt ℝ 2 φ (planarDirVec θ + t • planarNormalVec θ) :=
          hφ_c2.contDiffAt (isOpen_compl_singleton.mem_nhds (hne_line t))
        have hline : HasDerivAt (fun s : ℝ ↦ planarDirVec θ + s • planarNormalVec θ)
            (planarNormalVec θ) t := by
          simpa using ((hasDerivAt_id t).smul_const (planarNormalVec θ)).const_add
            (planarDirVec θ)
        exact ((hφ_t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline).deriv
      have hg_mono : Monotone (deriv g) := fun x y hxy ↦
        ConvexOn.monotoneOn_deriv hg_conv
          (fun t _ ↦ hg_c2.differentiable (by decide) t)
          (mem_univ x) (mem_univ y) hxy
      have hg_deriv2 : HasDerivAt (deriv g)
          (fderiv ℝ (fderiv ℝ φ) (planarDirVec θ) (planarNormalVec θ) (planarNormalVec θ)) 0 := by
        rw [hg_deriv]
        have hline : HasDerivAt (fun s : ℝ ↦ planarDirVec θ + s • planarNormalVec θ)
            (planarNormalVec θ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planarNormalVec θ)).const_add
            (planarDirVec θ)
        have happly : HasFDerivAt (fun y ↦ fderiv ℝ φ y (planarNormalVec θ))
            ((fderiv ℝ (fderiv ℝ φ) (planarDirVec θ)).flip (planarNormalVec θ))
            (planarDirVec θ + (0 : ℝ) • planarNormalVec θ) := by
          rw [zero_smul, add_zero]
          exact hφ_at.hasFDerivAt_fderiv_apply (by norm_num) (planarNormalVec θ)
        have hcomp_d2 := happly.comp_hasDerivAt 0 hline
        rw [ContinuousLinearMap.flip_apply] at hcomp_d2
        exact hcomp_d2
      rw [← hg_deriv2.deriv]
      exact hg_mono.deriv_nonneg
    have hlin : fderiv ℝ φ (planarDirVec θ) (-planarDirVec θ) = -h θ := by
      rw [map_neg, heuler]
    linarith [hcurve, hhess_nn, hlin]
  have hint_ibp : ∀ θ : ℝ,
      h θ = (1 / 2 : ℝ) *
        ∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * (h t + iteratedDeriv 2 h t) := by
    intro θ
    have hc1 : ContDiff ℝ 1 h := hc2.of_le (by norm_num)
    have h_diff : ∀ t, HasDerivAt h (deriv h t) t := fun t ↦
      (hc1.differentiable one_ne_zero t).hasDerivAt
    have h'_diff : ∀ t, HasDerivAt (deriv h) (iteratedDeriv 2 h t) t :=
      hasDerivAt_deriv_of_contDiff2 hc2
    have hsin_deriv : ∀ t, HasDerivAt (fun t ↦ Real.sin (t - θ)) (Real.cos (t - θ)) t := fun t ↦ by
      have hc := (Real.hasDerivAt_sin (t - θ)).comp t ((hasDerivAt_id t).sub_const θ)
      rw [mul_one] at hc
      exact hc
    have hcos_deriv : ∀ t, HasDerivAt (fun t ↦ Real.cos (t - θ)) (-Real.sin (t - θ)) t := fun t ↦ by
      have hc := (Real.hasDerivAt_cos (t - θ)).comp t ((hasDerivAt_id t).sub_const θ)
      rw [mul_one] at hc
      exact hc
    have hcont_h'' : Continuous (iteratedDeriv 2 h) := continuous_iteratedDeriv_two hc2
    have h_int1 : ∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * iteratedDeriv 2 h t =
        2 * h θ - ∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * h t := by
      have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := θ) (b := θ + Real.pi)
        (u := fun t ↦ Real.sin (t - θ)) (u' := fun t ↦ Real.cos (t - θ))
        (v := deriv h) (v' := iteratedDeriv 2 h)
        (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
        (hc1.continuous_deriv le_rfl).continuousOn
        (fun t _ ↦ hsin_deriv t) (fun t _ ↦ h'_diff t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hcont_h''.intervalIntegrable θ (θ + Real.pi))
      have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := θ) (b := θ + Real.pi)
        (u := fun t ↦ Real.cos (t - θ)) (u' := fun t ↦ -Real.sin (t - θ))
        (v := h) (v' := deriv h)
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn
        hc2.continuous.continuousOn
        (fun t _ ↦ hcos_deriv t) (fun t _ ↦ h_diff t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((hc1.continuous_deriv le_rfl).intervalIntegrable θ (θ + Real.pi))
      have hsin_end1 : Real.sin (θ + Real.pi - θ) = 0 := by
        rw [add_sub_cancel_left]; exact Real.sin_pi
      have hsin_end2 : Real.sin (θ - θ) = 0 := by
        rw [sub_self]; exact Real.sin_zero
      have hcos_end1 : Real.cos (θ + Real.pi - θ) = -1 := by
        rw [add_sub_cancel_left]; exact Real.cos_pi
      have hcos_end2 : Real.cos (θ - θ) = 1 := by
        rw [sub_self]; exact Real.cos_zero
      rw [hsin_end1, hsin_end2, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
      rw [hcos_end1, hcos_end2, hper θ] at hibp2
      have hneg_int : ∫ x in θ..(θ + Real.pi), -Real.sin (x - θ) * h x =
          -∫ x in θ..(θ + Real.pi), Real.sin (x - θ) * h x := by
        simp_rw [neg_mul, intervalIntegral.integral_neg]
      rw [hneg_int] at hibp2
      linarith
    have hint_add : ∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * (h t + iteratedDeriv 2 h t) =
        (∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * h t) +
          (∫ t in θ..(θ + Real.pi), Real.sin (t - θ) * iteratedDeriv 2 h t) := by
      simp_rw [mul_add]
      exact intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (((Real.continuous_sin.comp (continuous_id.sub continuous_const)).mul
          hcont_h'').intervalIntegrable θ (θ + Real.pi))
    linarith
  refine ⟨hper, hc2, hpos, hint_ibp, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · have h0 : φ 0 = 0 := by simpa using hφ_hom 0 0 le_rfl
    simp [hx, h0]
  · have hpos_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨θ₀, _, hx_pol⟩ := exists_polar_planarDirVec x
    have hh_per2 : Function.Periodic (fun t ↦ h t + iteratedDeriv 2 h t) Real.pi :=
      Function.Periodic.add hper (Function.Periodic.iteratedDeriv hper 2)
    have hint_shift : ∫ t in θ₀..(θ₀ + Real.pi),
        Real.sin (t - θ₀) * (h t + iteratedDeriv 2 h t) =
        ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (θ₀ - θ)| * (h θ + iteratedDeriv 2 h θ) := by
      have habs_sin : ∫ t in θ₀..(θ₀ + Real.pi),
          Real.sin (t - θ₀) * (h t + iteratedDeriv 2 h t) =
          ∫ t in θ₀..(θ₀ + Real.pi),
            |Real.sin (θ₀ - t)| * (h t + iteratedDeriv 2 h t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have hsin_nn : 0 ≤ Real.sin (t - θ₀) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
        rw [show θ₀ - t = -(t - θ₀) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
      rw [habs_sin]
      have hper_full : Function.Periodic
          (fun θ ↦ |Real.sin (θ₀ - θ)| * (h θ + iteratedDeriv 2 h θ)) Real.pi := by
        intro θ
        dsimp only
        have hsin_pi : |Real.sin (θ₀ - (θ + Real.pi))| = |Real.sin (θ₀ - θ)| := by
          rw [show θ₀ - (θ + Real.pi) = (θ₀ - θ) - Real.pi by ring, Real.sin_sub_pi, abs_neg]
        have hper_at : h (θ + Real.pi) + iteratedDeriv 2 h (θ + Real.pi) =
            h θ + iteratedDeriv 2 h θ := hh_per2 θ
        rw [hsin_pi, hper_at]
      simpa only [zero_add] using Function.Periodic.intervalIntegral_add_eq hper_full θ₀ 0
    have hinner_abs : ∀ θ : ℝ, |⟪planarNormalVec θ, x⟫| = ‖x‖ * |Real.sin (θ₀ - θ)| := by
      intro θ
      conv_lhs => rw [hx_pol, real_inner_smul_right, abs_mul, abs_of_nonneg hpos_norm.le,
        inner_planarNormalVec_planarDirVec]
    calc φ x = ‖x‖ * h θ₀ := by
          conv_lhs => rw [hx_pol, hφ_hom ‖x‖ (planarDirVec θ₀) hpos_norm.le]
      _ = ‖x‖ * ((1 / 2 : ℝ) *
            ∫ t in θ₀..(θ₀ + Real.pi), Real.sin (t - θ₀) * (h t + iteratedDeriv 2 h t)) := by
          rw [← hint_ibp θ₀]
      _ = (1 / 2 : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi, (‖x‖ * |Real.sin (θ₀ - θ)|) * (h θ + iteratedDeriv 2 h θ) := by
          rw [hint_shift, mul_left_comm, ← intervalIntegral.integral_const_mul]
          simp_rw [mul_assoc]
      _ = (1 / 2 : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi, |⟪planarNormalVec θ, x⟫| * (h θ + iteratedDeriv 2 h θ) := by
          simp_rw [hinner_abs]

/-- **General angular representation (Lemma 2)**: every even,
convex, positively homogeneous degree-`1` function `φ : ℝ² → ℝ` admits a finite nonnegative Borel
measure `μ` on `[0, π)` (stored as a Borel measure on `ℝ` supported on `Ico 0 Real.pi`)
representing `φ(x) = (1 / 2) ∫ θ in Ico 0 Real.pi, |⟪v_θ, x⟫| ∂μ` for all `x : ℝ²`. Moreover,
setting `h(θ) = φ(u_θ)`, `h` is continuous and `π`-periodic with `φ(r • u_θ) = r * h(θ)` for
`r ≥ 0`, and the `π`-periodic extension `μ_per = ∑_{k ∈ ℤ} μ(· - k π)` on `ℝ` is a locally
finite `π`-periodic measure restricting to `μ` on `[0, π)` and equal to `h + h''` in the sense
of Schwartz distributions (and on `π`-periodic `C²` test functions on `[0, π)`). -/
theorem angular_representation_even_posHom
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_even : ∀ x, φ (-x) = φ x)
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Ico 0 Real.pi)ᶜ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        φ x = (1 / 2 : ℝ) * ∫ θ, |⟪planarNormalVec θ, x⟫| ∂μ) ∧
      (Continuous (fun θ ↦ φ (planarDirVec θ)) ∧
        Function.Periodic (fun θ ↦ φ (planarDirVec θ)) Real.pi ∧
        (∀ (r : ℝ) (θ : ℝ), 0 ≤ r → φ (r • planarDirVec θ) = r * φ (planarDirVec θ))) ∧
      (let μ_per : Measure ℝ := Measure.sum fun k : ℤ ↦ μ.map (· + (k : ℝ) * Real.pi)
      IsLocallyFiniteMeasure μ_per ∧
      μ_per.map (· + Real.pi) = μ_per ∧
      μ_per.restrict (Set.Ico 0 Real.pi) = μ ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        ∫ θ, ψ θ ∂μ_per =
          ∫ θ, φ (planarDirVec θ) * (ψ θ + iteratedDeriv 2 ψ θ)) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → Function.Periodic ψ Real.pi →
        ∫ θ, ψ θ ∂μ =
          ∫ θ in (0 : ℝ)..Real.pi, φ (planarDirVec θ) * (ψ θ + iteratedDeriv 2 ψ θ))) := by
  have hφ_cont : Continuous φ := by
    rw [← continuousOn_univ]
    exact ConvexOn.continuousOn isOpen_univ hφ_conv
  let h : ℝ → ℝ := fun θ ↦ φ (planarDirVec θ)
  have hh_cont : Continuous h := hφ_cont.comp (contDiff_planarDirVec (n := 1)).continuous
  have hh_per : Function.Periodic h Real.pi := fun θ ↦ by
    dsimp only [h]; rw [planarDirVec_add_pi, hφ_even]
  have hh_uc : UniformContinuous h := uniformContinuous_of_continuous_periodic hh_cont hh_per
  let R : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ α x ↦
    WithLp.toLp 2 ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
      Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1]
  let ρm : ℕ → ContDiffBump (0 : ℝ) := fun m ↦ ContDiffBump.shrinking (one_pos) m
  let η : ℕ → ℝ → ℝ := fun m ↦ (ρm m).normed (volume : Measure ℝ)
  have hη_supp (m : ℕ) (α : ℝ) (hα : η m α ≠ 0) : |α| ≤ (ρm m).rOut := by
    have hmem : α ∈ tsupport (η m) := subset_tsupport _ (Function.mem_support.mpr hα)
    rw [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hη_smooth (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (η m) := (ρm m).contDiff_normed
  have hη_comp (m : ℕ) : HasCompactSupport (η m) := (ρm m).hasCompactSupport_normed
  have hη_nn (m : ℕ) (α : ℝ) : 0 ≤ η m α := (ρm m).nonneg_normed α
  have hη_int (m : ℕ) : ∫ α, η m α = 1 := (ρm m).integral_normed
  let rotLin (α : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := R 0 α
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [R] <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [R] <;> ring }
  have hrot_dir (θ α : ℝ) : rotLin α (planarDirVec θ) = planarDirVec (θ + α) := by
    ext i
    fin_cases i
    · simp [rotLin, R, planarDirVec, Real.cos_add]; ring
    · simp [rotLin, R, planarDirVec, Real.sin_add]; ring
  have hrot_smul (r : ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      rotLin α (r • x) = r • rotLin α x := map_smul _ _ _
  have hrot_norm (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rotLin α x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotLin, LinearMap.coe_mk, AddHom.coe_mk, R, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  let φm (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ∫ α, φ (rotLin α x) * η m α
  let hm (m : ℕ) (θ : ℝ) : ℝ := φm m (planarDirVec θ)
  have hrot_cont (x : EuclideanSpace ℝ (Fin 2)) : Continuous fun α ↦ rotLin α x := by
    let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    change Continuous fun α ↦ L ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
      Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1]
    refine L.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact (Real.continuous_cos.mul continuous_const).sub
        (Real.continuous_sin.mul continuous_const)
    · exact (Real.continuous_sin.mul continuous_const).add
        (Real.continuous_cos.mul continuous_const)
  have hint_m (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun α ↦ φ (rotLin α x) * η m α) := by
    refine (ContinuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℝ) (ρm m).rOut) ?_).integrable_of_forall_notMem_eq_zero ?_
    · exact ((hφ_cont.comp (hrot_cont x)).mul (hη_smooth m).continuous).continuousOn
    · intro α hα
      have h0 : η m α = 0 := by
        by_contra hne
        exact hα (Metric.mem_closedBall.mpr
          (by rw [Real.dist_eq, sub_zero]; exact hη_supp m α hne))
      simp [h0]
  have hφm_even (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : φm m (-x) = φm m x := by
    dsimp only [φm]
    refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
    dsimp only
    rw [map_neg, hφ_even]
  have hφm_hom (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hr : 0 ≤ r) :
      φm m (r • x) = r * φm m x := by
    dsimp only [φm]
    have hpt : (fun α ↦ φ (rotLin α (r • x)) * η m α) =
        fun α ↦ r * (φ (rotLin α x) * η m α) := funext fun α ↦ by
      rw [hrot_smul, hφ_hom r _ hr, mul_assoc]
    rw [hpt, integral_const_mul]
  have hφm_conv (m : ℕ) : ConvexOn ℝ Set.univ (φm m) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : (fun α ↦ φ (rotLin α (a • x + b • y)) * η m α) ≤
        fun α ↦ a * (φ (rotLin α x) * η m α) + b * (φ (rotLin α y) * η m α) := fun α ↦ by
      dsimp only
      rw [map_add, hrot_smul, hrot_smul]
      have hcv := hφ_conv.2 (mem_univ (rotLin α x)) (mem_univ (rotLin α y)) ha hb hab
      simp only [smul_eq_mul] at hcv
      have hle := mul_le_mul_of_nonneg_right hcv (hη_nn m α)
      linarith
    have hint_lhs := hint_m m (a • x + b • y)
    have hint_rhs : Integrable
        (fun α ↦ a * (φ (rotLin α x) * η m α) + b * (φ (rotLin α y) * η m α)) volume :=
      ((hint_m m x).const_mul a).add ((hint_m m y).const_mul b)
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add ((hint_m m x).const_mul a) ((hint_m m y).const_mul b),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hhm_c2 (m : ℕ) : ContDiff ℝ 2 (hm m) := by
    have hconv : hm m =
        MeasureTheory.convolution (fun α ↦ η m (-α)) h (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      ext θ
      dsimp only [hm, φm]
      simp_rw [hrot_dir]
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_neg_eq_self (fun s ↦ η m (-s) * h (θ - s))]
      refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
      dsimp only [h]
      simp [sub_neg_eq_add, mul_comm]
    rw [hconv]
    have hcomp_neg : HasCompactSupport (fun α ↦ η m (-α)) :=
      (hη_comp m).comp_homeomorph (Homeomorph.neg ℝ)
    have hc_neg : ContDiff ℝ (2 : ℕ∞) (fun α ↦ η m (-α)) :=
      ((hη_smooth m).comp contDiff_neg).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hcomp_neg.contDiff_convolution_left _ hc_neg hh_cont.locallyIntegrable
  have hφm_c2 (m : ℕ) : ContDiffOn ℝ 2 (φm m) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
    rw [isOpen_compl_singleton.contDiffOn_iff]
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    obtain ⟨θ₀, _, hx_pol⟩ := exists_polar_planarDirVec x
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < ⟪planarDirVec θ₀, y⟫}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hxU : x ∈ U := by
      dsimp [U]
      rw [hx_pol, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_planarDirVec]
      simpa using norm_pos_iff.mpr hx
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      ‖y‖ * hm m (θ₀ + Real.arctan (⟪planarNormalVec θ₀, y⟫ / ⟪planarDirVec θ₀, y⟫))
    have hψ_c2 : ContDiffAt ℝ 2 ψ x := by
      have hnorm_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
        contDiffAt_norm ℝ hx
      have hnum_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪planarNormalVec θ₀, y⟫) x := (innerSL ℝ (planarNormalVec θ₀)).contDiff.contDiffAt
      have hden_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪planarDirVec θ₀, y⟫) x := (innerSL ℝ (planarDirVec θ₀)).contDiff.contDiffAt
      have hden_ne : ⟪planarDirVec θ₀, x⟫ ≠ 0 := hxU.ne'
      have harc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          θ₀ + Real.arctan (⟪planarNormalVec θ₀, y⟫ / ⟪planarDirVec θ₀, y⟫)) x :=
        contDiffAt_const.add (ContDiffAt.arctan (hnum_c2.div hden_c2 hden_ne))
      exact hnorm_c2.mul ((hhm_c2 m).contDiffAt.comp x harc)
    have hev : ψ =ᶠ[𝓝 x] φm m := by
      refine eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
      have hy0 : 0 < ⟪planarDirVec θ₀, y⟫ := hy
      have hy_ne : y ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hy0; exact lt_irrefl _ hy0
      have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let a : ℝ := ⟪planarDirVec θ₀, y⟫ / ‖y‖
      let b : ℝ := ⟪planarNormalVec θ₀, y⟫ / ‖y‖
      have ha_pos : 0 < a := div_pos hy0 hy_norm
      have hab_sq : a ^ 2 + b ^ 2 = 1 := by
        have horth : ‖y‖ ^ 2 = ⟪planarDirVec θ₀, y⟫ ^ 2 + ⟪planarNormalVec θ₀, y⟫ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
            planarDirVec_zero_coord, planarDirVec_one_coord, planarNormalVec_zero_coord,
            planarNormalVec_one_coord, Real.norm_eq_abs, sq_abs]
          have h1 := Real.sin_sq_add_cos_sq θ₀
          nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
        dsimp [a, b]
        field_simp [hy_norm.ne']
        linarith
      let δ : ℝ := Real.arctan (b / a)
      have hsq_sum : 1 + (b / a) ^ 2 = 1 / a ^ 2 := by
        field_simp [ha_pos.ne']
        linarith [hab_sq]
      have hsqrt_eq : Real.sqrt (1 + (b / a) ^ 2) = 1 / a := by
        rw [hsq_sum, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ha_pos.le]
      have hcos_δ : Real.cos δ = a := by
        rw [Real.cos_arctan, hsqrt_eq, one_div_one_div]
      have hsin_δ : Real.sin δ = b := by
        rw [Real.sin_arctan, hsqrt_eq, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ ha_pos.ne']
      have hy_eq : y = ‖y‖ • planarDirVec (θ₀ + δ) := by
        have horth_basis : y = ⟪planarDirVec θ₀, y⟫ • planarDirVec θ₀ +
            ⟪planarNormalVec θ₀, y⟫ • planarNormalVec θ₀ := by
          ext i
          fin_cases i
          · simp [planarDirVec, planarNormalVec, PiLp.inner_apply, Fin.sum_univ_two]
            have h1 := Real.sin_sq_add_cos_sq θ₀
            linear_combination -y.ofLp 0 * h1
          · simp [planarDirVec, planarNormalVec, PiLp.inner_apply, Fin.sum_univ_two]
            have h1 := Real.sin_sq_add_cos_sq θ₀
            linear_combination -y.ofLp 1 * h1
        have hdir_add : planarDirVec (θ₀ + δ) = a • planarDirVec θ₀ + b • planarNormalVec θ₀ := by
          ext i
          fin_cases i
          · simp [planarDirVec, planarNormalVec, Real.cos_add, hcos_δ, hsin_δ]; ring
          · simp [planarDirVec, planarNormalVec, Real.sin_add, hcos_δ, hsin_δ]; ring
        rw [hdir_add, smul_add, smul_smul, smul_smul]
        have hmul_a : ‖y‖ * a = ⟪planarDirVec θ₀, y⟫ := by
          dsimp [a]; exact mul_div_cancel₀ _ hy_norm.ne'
        have hmul_b : ‖y‖ * b = ⟪planarNormalVec θ₀, y⟫ := by
          dsimp [b]; exact mul_div_cancel₀ _ hy_norm.ne'
        rw [hmul_a, hmul_b]
        exact horth_basis
      have hdiv_eq : ⟪planarNormalVec θ₀, y⟫ / ⟪planarDirVec θ₀, y⟫ = b / a := by
        dsimp [a, b]; field_simp [hy_norm.ne']
      dsimp only [ψ]
      rw [hdiv_eq]
      conv_rhs => rw [hy_eq, hφm_hom m ‖y‖ _ hy_norm.le]
    exact hψ_c2.congr_of_eventuallyEq hev.symm
  -- Smooth representation for each `m`
  have hm_repr (m : ℕ) := angular_representation_smooth (hφm_even m) (hφm_conv m)
    (hφm_hom m) (hφm_c2 m)
  -- Uniform convergence `hm m → h` and `φm m → φ`
  have hhm_tendsto : TendstoUniformly hm h atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hh_uc (ε / 2) (by positivity)
    filter_upwards [ContDiffBump.tendsto_rOut_shrinking one_pos |>.eventually
      (gt_mem_nhds hδ_pos)] with m hm_rOut θ
    have h1 : hm m θ - h θ = ∫ α, (h (θ + α) - h θ) * η m α := by
      have hint1 : Integrable (fun α ↦ h (θ + α) * η m α) := by
        have := hint_m m (planarDirVec θ)
        simpa [hrot_dir] using this
      have hint2 : Integrable (fun α ↦ h θ * η m α) :=
        (ρm m).integrable_normed.const_mul (h θ)
      dsimp only [hm, φm]
      simp_rw [hrot_dir]
      have hconst : h θ = ∫ α, h θ * η m α := by
        rw [integral_const_mul, hη_int m, mul_one]
      conv_lhs => rw [hconst]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun α ↦ by ring)
    rw [Real.dist_eq, abs_sub_comm, h1]
    have hnorm_le : ‖∫ α, (h (θ + α) - h θ) * η m α‖ ≤ ∫ α, (ε / 2) * η m α := by
      refine norm_integral_le_of_norm_le ((ρm m).integrable_normed.const_mul _)
        (ae_of_all _ fun α ↦ ?_)
      by_cases hα : η m α = 0
      · simp [hα]
      · have hdist : dist (θ + α) θ < δ := by
          rw [Real.dist_eq, add_sub_cancel_left]
          exact (hη_supp m α hα).trans_lt hm_rOut
        have hdiff : |h (θ + α) - h θ| ≤ ε / 2 := (hδ hdist).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn m α)]
        exact mul_le_mul_of_nonneg_right hdiff (hη_nn m α)
    have hconst_int : ∫ α, (ε / 2) * η m α = ε / 2 := by
      rw [integral_const_mul, hη_int m, mul_one]
    rw [hconst_int, Real.norm_eq_abs] at hnorm_le
    exact hnorm_le.trans_lt (half_lt_self hε)
  have hφm_tendsto (x : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun m ↦ φm m x) atTop (𝓝 (φ x)) := by
    by_cases hx : x = 0
    · have h0 : φ 0 = 0 := by simpa using hφ_hom 0 0 le_rfl
      have hm0 : ∀ m, φm m 0 = 0 := fun m ↦ by simpa using hφm_hom m 0 0 le_rfl
      simp [hx, h0, hm0]
    · have hpos_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨θ₀, _, hx_pol⟩ := exists_polar_planarDirVec x
      have hrew : (fun m ↦ φm m x) = fun m ↦ ‖x‖ * hm m θ₀ := funext fun m ↦ by
        conv_lhs => rw [hx_pol, hφm_hom m ‖x‖ (planarDirVec θ₀) hpos_norm.le]
      have hlim_h := (Metric.tendstoUniformly_iff.mp hhm_tendsto)
      have hpt : Tendsto (fun m ↦ hm m θ₀) atTop (𝓝 (h θ₀)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (hlim_h ε hε).exists_forall_of_atTop
        exact ⟨N, fun m hmN ↦ by rw [dist_comm]; exact hN m hmN θ₀⟩
      rw [hrew]
      conv_rhs => rw [hx_pol, hφ_hom ‖x‖ (planarDirVec θ₀) hpos_norm.le]
      exact tendsto_const_nhds.mul hpt
  -- Construct measures `σ m` on the compact space `Icc 0 Real.pi` with density `(hm m + (hm m)'')`
  let K : Set ℝ := Set.Icc 0 Real.pi
  let w : ℕ → ℝ → ℝ := fun m θ ↦ hm m θ + iteratedDeriv 2 (hm m) θ
  have hw_nn (m : ℕ) (θ : ℝ) : 0 ≤ w m θ := (hm_repr m).2.2.1 θ
  have hw_cont (m : ℕ) : Continuous (w m) :=
    (hm_repr m).2.1.continuous.add (continuous_iteratedDeriv_two (hm_repr m).2.1)
  let σ : ℕ → Measure ℝ := fun m ↦
    (volume.restrict K).withDensity fun θ ↦ ENNReal.ofReal (w m θ)
  have hσ_compl (m : ℕ) : σ m Kᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hres : (volume.restrict K).restrict Kᶜ = 0 := by
      rw [Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
        Measure.restrict_empty]
    rw [hres]
    simp
  have hw_int_eq (m : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, w m θ = ∫ θ in (0 : ℝ)..Real.pi, hm m θ := by
    have hc2 := (hm_repr m).2.1
    have hh''_cont : Continuous (iteratedDeriv 2 (hm m)) := continuous_iteratedDeriv_two hc2
    have hh''_int : ∫ θ in (0 : ℝ)..Real.pi, iteratedDeriv 2 (hm m) θ = 0 := by
      have hderiv_per : Function.Periodic (deriv (hm m)) Real.pi := (hm_repr m).1.deriv
      have hftc : ∫ θ in (0 : ℝ)..Real.pi, iteratedDeriv 2 (hm m) θ =
          deriv (hm m) Real.pi - deriv (hm m) 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv (hm m))
          (fun θ _ ↦ hasDerivAt_deriv_of_contDiff2 hc2 θ)
          (hh''_cont.intervalIntegrable 0 Real.pi)
      rw [hftc, show deriv (hm m) Real.pi = deriv (hm m) (0 + Real.pi) by rw [zero_add],
        hderiv_per 0, sub_self]
    have hsplit : (fun θ ↦ w m θ) = fun θ ↦ hm m θ + iteratedDeriv 2 (hm m) θ := rfl
    rw [hsplit, intervalIntegral.integral_add (hc2.continuous.intervalIntegrable 0 Real.pi)
      (hh''_cont.intervalIntegrable 0 Real.pi), hh''_int, add_zero]
  have hhm_unif_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ m θ, hm m θ ≤ C₀ := by
    obtain ⟨θ₁, _, hθ₁_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_isMaxOn
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩ hh_cont.continuousOn
    refine ⟨max (h θ₁) 0, le_max_right _ _, fun m θ ↦ ?_⟩
    dsimp only [hm, φm]
    have hconst : max (h θ₁) 0 = ∫ α, max (h θ₁) 0 * η m α := by
      rw [integral_const_mul, hη_int m, mul_one]
    have hpt : ∀ α, φ (rotLin α (planarDirVec θ)) * η m α ≤ max (h θ₁) 0 * η m α := fun α ↦ by
      rw [hrot_dir]
      have hmem : ∃ ψ ∈ Set.Ico (0 : ℝ) Real.pi, h (θ + α) = h ψ :=
        hh_per.exists_mem_Ico₀ Real.pi_pos (θ + α)
      obtain ⟨ψ, hψ_mem, hψ_eq⟩ := hmem
      have hle : h (θ + α) ≤ max (h θ₁) 0 := by
        rw [hψ_eq]
        exact (hθ₁_max (Ico_subset_Icc_self hψ_mem)).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (hη_nn m α)
    have hint1 : Integrable (fun α ↦ h (θ + α) * η m α) := by
      simpa [hrot_dir] using hint_m m (planarDirVec θ)
    have hint2 : Integrable (fun α ↦ max (h θ₁) 0 * η m α) :=
      (ρm m).integrable_normed.const_mul _
    calc ∫ α, φ (rotLin α (planarDirVec θ)) * η m α
        = ∫ α, h (θ + α) * η m α := by simp_rw [hrot_dir]; rfl
      _ ≤ ∫ α, max (h θ₁) 0 * η m α :=
          integral_mono hint1 hint2 fun α ↦ by simpa only [hrot_dir] using hpt α
      _ = max (h θ₁) 0 := hconst.symm
  obtain ⟨C₀, hC₀_nn, hhm_le⟩ := hhm_unif_bound
  let C : ℝ≥0 := ⟨Real.pi * C₀, mul_nonneg Real.pi_pos.le hC₀_nn⟩
  have hσ_integral (m : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ θ, g θ ∂(σ m) = ∫ θ in (0 : ℝ)..Real.pi, g θ * w m θ := by
    have hint_w : IntegrableOn (fun θ ↦ (ENNReal.ofReal (w m θ)).toReal * ‖g θ‖) K := by
      refine ContinuousOn.integrableOn_Icc ?_
      have heq : (fun θ ↦ (ENNReal.ofReal (w m θ)).toReal * ‖g θ‖) =
          fun θ ↦ w m θ * |g θ| := funext fun θ ↦ by
        rw [ENNReal.toReal_ofReal (hw_nn m θ), Real.norm_eq_abs]
      rw [heq]
      exact ((hw_cont m).mul hg.abs).continuousOn
    have hint_prod : Integrable (fun θ ↦ g θ) (σ m) := by
      dsimp only [σ]
      rw [integrable_withDensity_iff (hw_cont m).measurable.ennreal_ofReal (ae_of_all _ fun _ ↦
        ENNReal.ofReal_lt_top)]
      refine IntegrableOn.integrable ?_
      refine ContinuousOn.integrableOn_Icc ?_
      have heq : (fun θ ↦ g θ * (ENNReal.ofReal (w m θ)).toReal) =
          fun θ ↦ g θ * w m θ := funext fun θ ↦ by
        rw [ENNReal.toReal_ofReal (hw_nn m θ)]
      rw [heq]
      exact (hg.mul (hw_cont m)).continuousOn
    dsimp only [σ]
    rw [integral_withDensity_eq_integral_toReal_smul (hw_cont m).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq_fn : (fun θ ↦ (ENNReal.ofReal (w m θ)).toReal • g θ) = fun θ ↦ g θ * w m θ :=
      funext fun θ ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn m θ), mul_comm]
    rw [heq_fn, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  have hσ_mass (m : ℕ) : (σ m) Set.univ ≤ (C : ENNReal) := by
    have hint_w : IntegrableOn (w m) K := (hw_cont m).continuousOn.integrableOn_Icc
    have hmass_eq : (σ m) Set.univ = ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, w m θ) := by
      dsimp only [σ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun θ ↦ hw_nn m θ)]
      congr 1
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
    rw [hmass_eq, hw_int_eq m]
    have hle_int : ∫ θ in (0 : ℝ)..Real.pi, hm m θ ≤ Real.pi * C₀ := by
      have h1 := intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hm_repr m).2.1.continuous.intervalIntegrable 0 Real.pi)
        (intervalIntegrable_const (μ := volume))
        fun θ _ ↦ hhm_le m θ
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    calc ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, hm m θ)
        ≤ ENNReal.ofReal (Real.pi * C₀) := ENNReal.ofReal_le_ofReal hle_int
      _ = (C : ENNReal) := (ENNReal.coe_nnreal_eq C).symm
  have hσ_tight : IsTightMeasureSet (Set.range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨K, isCompact_Icc, fun μ hμ ↦ ?_⟩
    rcases hμ with ⟨m, rfl⟩
    simp [hσ_compl m]
  obtain ⟨ν₀, φs, hν₀_fin, hφs_mono, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit σ C hσ_mass hσ_tight
  have hν₀_compl : ν₀ Kᶜ = 0 := by
    let g_dist : BoundedContinuousFunction ℝ ℝ :=
      { toFun := fun θ ↦ min (Metric.infDist θ K) 1
        continuous_toFun := (Metric.continuous_infDist_pt K).min continuous_const
        map_bounded' := ⟨1, fun x y ↦ by
          rw [Real.dist_eq]
          have h1 : 0 ≤ min (Metric.infDist x K) 1 :=
            le_min Metric.infDist_nonneg zero_le_one
          have h2 : min (Metric.infDist x K) 1 ≤ 1 := min_le_right _ _
          have h3 : 0 ≤ min (Metric.infDist y K) 1 :=
            le_min Metric.infDist_nonneg zero_le_one
          have h4 : min (Metric.infDist y K) 1 ≤ 1 := min_le_right _ _
          rw [abs_le]; constructor <;> linarith⟩ }
    have hg_zero_on_K : ∀ θ ∈ K, g_dist θ = 0 := fun θ hθ ↦ by
      dsimp [g_dist]
      rw [Metric.infDist_zero_of_mem hθ, min_eq_left zero_le_one]
    have hg_nonneg : ∀ θ, 0 ≤ g_dist θ := fun θ ↦ le_min Metric.infDist_nonneg zero_le_one
    have hg_int_zero : ∀ m, ∫ θ, g_dist θ ∂(σ m) = 0 := fun m ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr (hσ_compl m)] with θ hθ
      exact hg_zero_on_K θ hθ
    have hlim_zero : ∫ θ, g_dist θ ∂ν₀ = 0 := by
      have ht := hweak g_dist
      simp_rw [hg_int_zero] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hg_ae_zero : ∀ᵐ θ ∂ν₀, g_dist θ = 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg (g_dist.integrable ν₀)).mp hlim_zero
    refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hg_ae_zero)
    intro hzero
    have hinf_zero : Metric.infDist θ K = 0 := by
      dsimp [g_dist] at hzero
      rcases min_eq_iff.mp hzero with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · norm_num at h1
    have hmem : θ ∈ closure K :=
      (Metric.mem_closure_iff_infDist_zero ⟨0, show (0 : ℝ) ∈ K from ⟨le_rfl, Real.pi_pos.le⟩⟩).mpr
        hinf_zero
    rw [isClosed_Icc.closure_eq] at hmem
    exact hθ hmem
  let μ : Measure ℝ := ν₀.restrict (Set.Ico 0 Real.pi) + (ν₀ {Real.pi}) • Measure.dirac 0
  have hμ_fin : IsFiniteMeasure μ := by
    have h1 : IsFiniteMeasure (ν₀.restrict (Set.Ico 0 Real.pi)) := inferInstance
    have h2 : IsFiniteMeasure ((ν₀ {Real.pi}) • Measure.dirac (0 : ℝ)) :=
      ⟨by
        rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
        exact measure_lt_top ν₀ {Real.pi}⟩
    infer_instance
  have hμ_supp : μ (Set.Ico 0 Real.pi)ᶜ = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
    have ha : (ν₀.restrict (Set.Ico 0 Real.pi)) (Set.Ico 0 Real.pi)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
    have hb : Measure.dirac (0 : ℝ) (Set.Ico 0 Real.pi)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ico.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0)]
    simp [μ, ha, hb]
  have hμ_eq_ν₀ (g : BoundedContinuousFunction ℝ ℝ) (hg_per : g Real.pi = g 0) :
      ∫ θ, g θ ∂μ = ∫ θ, g θ ∂ν₀ := by
    have hint_res : Integrable g (ν₀.restrict (Set.Ico 0 Real.pi)) := g.integrable _
    have hint_dir : Integrable g ((ν₀ {Real.pi}) • Measure.dirac (0 : ℝ)) :=
      (g.integrable _).smul_measure (measure_ne_top _ _)
    rw [show μ = ν₀.restrict (Set.Ico 0 Real.pi) + (ν₀ {Real.pi}) • Measure.dirac 0 from rfl]
    rw [integral_add_measure hint_res hint_dir, integral_smul_measure, integral_dirac, smul_eq_mul]
    have hK_split : K = Set.Ico 0 Real.pi ∪ {Real.pi} := by
      ext θ
      simp only [K, Set.mem_Icc, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨h0, hpi⟩ ↦ hpi.lt_or_eq.elim (fun hlt ↦ Or.inl ⟨h0, hlt⟩) (fun h ↦ Or.inr h),
        fun h ↦ h.elim (fun ⟨h0, hlt⟩ ↦ ⟨h0, hlt.le⟩)
          (fun h ↦ by rw [h]; exact ⟨Real.pi_pos.le, le_rfl⟩)⟩
    have hdisj : Disjoint (Set.Ico 0 Real.pi) {Real.pi} :=
      Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl _ h.2)
    have hν₀_K : ∫ θ, g θ ∂ν₀ = ∫ θ in K, g θ ∂ν₀ := by
      have hres_eq : ν₀.restrict K = ν₀ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_compl)
      calc ∫ θ, g θ ∂ν₀ = ∫ θ, g θ ∂(ν₀.restrict K) := by rw [hres_eq]
        _ = ∫ θ in Set.univ, g θ ∂(ν₀.restrict K) := setIntegral_univ.symm
        _ = ∫ θ in K, g θ ∂ν₀ := by
              rw [Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
    rw [hν₀_K, hK_split, setIntegral_union hdisj (measurableSet_singleton Real.pi)
      (g.integrable _).integrableOn (g.integrable _).integrableOn,
      integral_singleton, smul_eq_mul, hg_per, Measure.real]
  refine ⟨μ, hμ_fin, hμ_supp, fun x ↦ ?_, ⟨hh_cont, hh_per, fun r θ hr ↦ hφ_hom r _ hr⟩, ?_⟩
  · let gx : BoundedContinuousFunction ℝ ℝ :=
      { toFun := fun θ ↦ |⟪planarNormalVec θ, x⟫|
        continuous_toFun := continuous_abs.comp (continuous_planarNormalVec.inner continuous_const)
        map_bounded' := ⟨2 * ‖x‖, fun θ₁ θ₂ ↦ by
          rw [Real.dist_eq]
          have hb (θ : ℝ) : |⟪planarNormalVec θ, x⟫| ≤ ‖x‖ := by
            calc |⟪planarNormalVec θ, x⟫| ≤ ‖planarNormalVec θ‖ * ‖x‖ := abs_real_inner_le_norm _ _
              _ = 1 * ‖x‖ := by rw [norm_planarNormalVec]
              _ = ‖x‖ := one_mul _
          rw [abs_le]
          constructor <;> linarith [hb θ₁, hb θ₂, abs_nonneg ⟪planarNormalVec θ₁, x⟫,
            abs_nonneg ⟪planarNormalVec θ₂, x⟫]⟩ }
    have hgx_per : gx Real.pi = gx 0 := by
      dsimp [gx]
      rw [show Real.pi = 0 + Real.pi by ring, planarNormalVec_add_pi, inner_neg_left, abs_neg]
    have hσ_gx (m : ℕ) : ∫ θ, gx θ ∂(σ m) = 2 * φm m x := by
      rw [hσ_integral m gx gx.continuous]
      have hsm := (hm_repr m).2.2.2.2 x
      dsimp [gx, w]
      linarith [hsm]
    have hν₀_gx : ∫ θ, gx θ ∂ν₀ = 2 * φ x := by
      have ht1 : Tendsto (fun k ↦ ∫ θ, gx θ ∂(σ (φs k))) atTop (𝓝 (∫ θ, gx θ ∂ν₀)) := hweak gx
      have ht2 : Tendsto (fun k ↦ ∫ θ, gx θ ∂(σ (φs k))) atTop (𝓝 (2 * φ x)) := by
        simp_rw [hσ_gx]
        exact tendsto_const_nhds.mul ((hφm_tendsto x).comp hφs_mono.tendsto_atTop)
      exact tendsto_nhds_unique ht1 ht2
    have hμ_gx := hμ_eq_ν₀ gx hgx_per
    dsimp [gx] at hμ_gx hν₀_gx
    linarith
  · exact periodic_sum_ibp_eq_of_weak_limit hh_cont hh_per (fun m ↦ (hm_repr m).1)
      (fun m ↦ (hm_repr m).2.1) hhm_tendsto hσ_integral hμ_supp hμ_eq_ν₀ hφs_mono hweak

end AngularRepresentation

/-! ### 2. Homogeneous and translated homogeneous tests in the plane
(Propositions 1 and 2) -/

section PlanarTests

private lemma integrable_prod_abs_inner_sub {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {Z : Ω → EuclideanSpace ℝ (Fin 2)} (hZ : Integrable Z ℙ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun p : Ω × ℝ ↦ |⟪planarNormalVec p.2, Z p.1⟫ - ⟪planarNormalVec p.2, z⟫|)
      (ℙ.prod μ) := by
  have hZ_sub : Integrable (fun ω ↦ Z ω - z) ℙ := hZ.sub (integrable_const z)
  have hm : AEStronglyMeasurable
      (fun p : Ω × ℝ ↦ |⟪planarNormalVec p.2, Z p.1⟫ - ⟪planarNormalVec p.2, z⟫|) (ℙ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : Ω × ℝ ↦ Z p.1 - z) (ℙ.prod μ) :=
      hZ_sub.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : Ω × ℝ ↦ planarNormalVec p.2) (ℙ.prod μ) :=
      (continuous_planarNormalVec.measurable.comp measurable_snd).aestronglyMeasurable
    simpa only [inner_sub_right] using continuous_abs.comp_aestronglyMeasurable (h2.inner h1)
  refine (hZ_sub.norm.comp_fst μ).mono' hm (ae_of_all _ fun ⟨ω, θ⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, ← inner_sub_right]
  calc |⟪planarNormalVec θ, Z ω - z⟫| ≤ ‖planarNormalVec θ‖ * ‖Z ω - z‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖Z ω - z‖ := by rw [norm_planarNormalVec, one_mul]

private lemma integrable_comp_lipschitz_eucl {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → EuclideanSpace ℝ (Fin 2)}
    (hZ : Integrable Z ℙ) {K : ℝ≥0} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : LipschitzWith K g) :
    Integrable (fun ω ↦ g (Z ω)) ℙ := by
  refine ((integrable_const ‖g 0‖).add (hZ.norm.const_mul (K : ℝ))).mono'
    (hg.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hd := hg.dist_le_mul (Z ω) 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
  calc ‖g (Z ω)‖ = ‖g 0 + (g (Z ω) - g 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g 0‖ + ‖g (Z ω) - g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + (K : ℝ) * ‖Z ω‖ := add_le_add_right hd _

/-- **Homogeneous test functions for symmetric planar distributions (Proposition 1)**:
let `X` and `Y` be `ℝ²`-valued `L¹` random vectors with
symmetric distributions. If `X ≲_{proj-cx} Y`, then `𝔼[φ(X)] ≤ 𝔼[φ(Y)]` for every even convex
positively homogeneous degree-`1` function `φ : ℝ² → ℝ`. -/
theorem IsSymmetricRV.integral_even_posHom_le_of_projectedConvexOrderRV {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hX_sym : IsSymmetricRV ℙ₁ X) (hY_sym : IsSymmetricRV ℙ₂ Y)
    (hproj : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_even : ∀ x, φ (-x) = φ x)
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x) :
    ∫ ω, φ (X ω) ∂ℙ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ := by
  have _ := hX_sym
  have _ := hY_sym
  obtain ⟨μ, hμ_fin, _, hμ_repr, _⟩ := angular_representation_even_posHom hφ_even hφ_conv hφ_hom
  have hprodX : Integrable (fun p : Ω₁ × ℝ ↦ |⟪planarNormalVec p.2, X p.1⟫|) (ℙ₁.prod μ) := by
    simpa [inner_zero_right, sub_zero] using
      integrable_prod_abs_inner_sub hproj.integrable_left μ 0
  have hprodY : Integrable (fun p : Ω₂ × ℝ ↦ |⟪planarNormalVec p.2, Y p.1⟫|) (ℙ₂.prod μ) := by
    simpa [inner_zero_right, sub_zero] using
      integrable_prod_abs_inner_sub hproj.integrable_right μ 0
  have hX_fub : ∫ ω, φ (X ω) ∂ℙ₁ =
      (1 / 2 : ℝ) * ∫ θ, (∫ ω, |⟪planarNormalVec θ, X ω⟫| ∂ℙ₁) ∂μ := by
    simp_rw [hμ_repr, integral_const_mul]; congr 1; exact integral_integral_swap hprodX
  have hY_fub : ∫ ω, φ (Y ω) ∂ℙ₂ =
      (1 / 2 : ℝ) * ∫ θ, (∫ ω, |⟪planarNormalVec θ, Y ω⟫| ∂ℙ₂) ∂μ := by
    simp_rw [hμ_repr, integral_const_mul]; congr 1; exact integral_integral_swap hprodY
  rw [hX_fub, hY_fub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono hprodX.integral_prod_right hprodY.integral_prod_right fun θ ↦ ?_
  have hξ_cx := hproj.convexOrderRV_inner (planarNormalVec θ)
  have h14 := (tfae_convexOrderRV_real hξ_cx.integrable_left hξ_cx.integrable_right).out 1 4
  simpa [sub_zero] using h14.mp hξ_cx 0

/-- **Remark following Proposition 1**: for symmetric planar `L¹` random vectors `X` and `Y`,
`X ≲_{proj-cx} Y` implies `𝔼[φ(X)] ≤ 𝔼[φ(Y)]` for *every* (not necessarily even) convex
positively homogeneous degree-`1` function `φ : ℝ² → ℝ`, by passing to the even part
`x ↦ (φ x + φ (-x)) / 2`. -/
theorem IsSymmetricRV.integral_posHom_le_of_projectedConvexOrderRV {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hX_sym : IsSymmetricRV ℙ₁ X) (hY_sym : IsSymmetricRV ℙ₂ Y)
    (hproj : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x) :
    ∫ ω, φ (X ω) ∂ℙ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (φ x + φ (-x)) / 2
  have hψ_even : ∀ x, ψ (-x) = ψ x := fun x ↦ by dsimp [ψ]; rw [neg_neg, add_comm]
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := hφ_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    have h2 := hφ_conv.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    have hneg : -(a • x + b • y) = a • (-x) + b • (-y) := by module
    dsimp [ψ]; rw [hneg]; simp only [smul_eq_mul] at h1 h2 ⊢; linarith
  have hψ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → ψ (r • x) = r * ψ x := by
    intro r x hr; dsimp [ψ]; rw [← smul_neg, hφ_hom r x hr, hφ_hom r (-x) hr]; ring
  have hψ_le := hX_sym.integral_even_posHom_le_of_projectedConvexOrderRV hY_sym hproj
    hψ_even hψ_conv hψ_hom
  obtain ⟨K, hφ_lip⟩ := lipschitzWith_of_convex_posHom hφ_conv hφ_hom
  have hφ_lip_neg : LipschitzWith K (fun x ↦ φ (-x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_neg_neg] using hφ_lip.dist_le_mul (-x) (-y)
  have hX_int := integrable_comp_lipschitz_eucl hproj.integrable_left hφ_lip
  have hX_int_neg := integrable_comp_lipschitz_eucl hproj.integrable_left hφ_lip_neg
  have hY_int := integrable_comp_lipschitz_eucl hproj.integrable_right hφ_lip
  have hY_int_neg := integrable_comp_lipschitz_eucl hproj.integrable_right hφ_lip_neg
  have heqX : ∫ ω, ψ (X ω) ∂ℙ₁ = ∫ ω, φ (X ω) ∂ℙ₁ := by
    simp only [ψ, div_eq_mul_inv]
    rw [integral_mul_const, integral_add hX_int hX_int_neg,
      hX_sym.integral_neg_eq hproj.integrable_left.aemeasurable hφ_lip.continuous.measurable]
    ring
  have heqY : ∫ ω, ψ (Y ω) ∂ℙ₂ = ∫ ω, φ (Y ω) ∂ℙ₂ := by
    simp only [ψ, div_eq_mul_inv]
    rw [integral_mul_const, integral_add hY_int hY_int_neg,
      hY_sym.integral_neg_eq hproj.integrable_right.aemeasurable hφ_lip.continuous.measurable]
    ring
  rwa [heqX, heqY] at hψ_le

/-- **Gauge corollary of Proposition 1**: for symmetric planar `L¹` random vectors `X` and `Y` with
`X ≲_{proj-cx} Y`, `𝔼[gauge C (X)] ≤ 𝔼[gauge C (Y)]` for every open convex set `C ⊆ ℝ²`
containing `0` (not necessarily origin-symmetric). -/
theorem IsSymmetricRV.integral_gauge_le_of_projectedConvexOrderRV {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hX_sym : IsSymmetricRV ℙ₁ X) (hY_sym : IsSymmetricRV ℙ₂ Y)
    (hproj : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hC_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C) :
    ∫ ω, gauge C (X ω) ∂ℙ₁ ≤ ∫ ω, gauge C (Y ω) ∂ℙ₂ := by
  have hC_abs : Absorbent ℝ C := absorbent_nhds_zero (hC_open.mem_nhds hC_zero)
  have hconv : ConvexOn ℝ Set.univ (gauge C) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
      (gauge_add_le hC_conv hC_abs (a • x) (b • y)).trans (by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb])⟩
  have hhom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r →
      gauge C (r • x) = r * gauge C x := fun r x hr ↦ gauge_smul_of_nonneg hr x
  exact hX_sym.integral_posHom_le_of_projectedConvexOrderRV hY_sym hproj hconv hhom

/-- **Translated homogeneous test functions (Proposition 2)**:
for general `L¹` random vectors `X` and `Y` in `ℝ²`, `X ≲_{proj-cx} Y` holds if and only if
`𝔼[φ(X - z)] ≤ 𝔼[φ(Y - z)]` for every `z : ℝ²` and every even convex positively homogeneous
degree-`1` function `φ : ℝ² → ℝ`. -/
theorem projectedConvexOrderRV_iff_forall_translate_even_posHom {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hY : Integrable Y ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ (z : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ x, φ (-x) = φ x) → ConvexOn ℝ Set.univ φ →
        (∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φ (r • x) = r * φ x) →
        ∫ ω, φ (X ω - z) ∂ℙ₁ ≤ ∫ ω, φ (Y ω - z) ∂ℙ₂ := by
  refine ⟨fun hproj z φ hφ_even hφ_conv hφ_hom ↦ ?_, fun htest ↦ ?_⟩
  · obtain ⟨μ, hμ_fin, _, hμ_repr, _⟩ := angular_representation_even_posHom hφ_even hφ_conv hφ_hom
    have hprodX := integrable_prod_abs_inner_sub hX μ z
    have hprodY := integrable_prod_abs_inner_sub hY μ z
    have hX_fub : ∫ ω, φ (X ω - z) ∂ℙ₁ =
        (1 / 2 : ℝ) * ∫ θ, (∫ ω, |⟪planarNormalVec θ, X ω⟫ - ⟪planarNormalVec θ, z⟫| ∂ℙ₁) ∂μ := by
      simp_rw [hμ_repr, integral_const_mul, inner_sub_right]
      congr 1
      exact integral_integral_swap hprodX
    have hY_fub : ∫ ω, φ (Y ω - z) ∂ℙ₂ =
        (1 / 2 : ℝ) * ∫ θ, (∫ ω, |⟪planarNormalVec θ, Y ω⟫ - ⟪planarNormalVec θ, z⟫| ∂ℙ₂) ∂μ := by
      simp_rw [hμ_repr, integral_const_mul, inner_sub_right]
      congr 1
      exact integral_integral_swap hprodY
    rw [hX_fub, hY_fub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono hprodX.integral_prod_right hprodY.integral_prod_right fun θ ↦ ?_
    have hξ_cx := hproj.convexOrderRV_inner (planarNormalVec θ)
    have h14 := (tfae_convexOrderRV_real hξ_cx.integrable_left hξ_cx.integrable_right).out 1 4
    exact h14.mp hξ_cx ⟪planarNormalVec θ, z⟫
  · rw [projectedConvexOrderRV_iff_sphere_abs_sub hX hY]
    intro ξ hξ t
    have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
    let φξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |⟪ξ, x⟫|
    have hφξ_even : ∀ x, φξ (-x) = φξ x := fun x ↦ by
      dsimp [φξ]; rw [inner_neg_right, abs_neg]
    have hφξ_conv : ConvexOn ℝ Set.univ φξ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      dsimp [φξ]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc |a * ⟪ξ, x⟫ + b * ⟪ξ, y⟫| ≤ |a * ⟪ξ, x⟫| + |b * ⟪ξ, y⟫| := abs_add_le _ _
        _ = a • |⟪ξ, x⟫| + b • |⟪ξ, y⟫| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]
    have hφξ_hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → φξ (r • x) = r * φξ x :=
      fun r x hr ↦ by dsimp [φξ]; rw [real_inner_smul_right, abs_mul, abs_of_nonneg hr]
    have htest_tz := htest (t • ξ) φξ hφξ_even hφξ_conv hφξ_hom
    have heqX : (fun ω ↦ φξ (X ω - t • ξ)) = fun ω ↦ |⟪ξ, X ω⟫ - t| := funext fun ω ↦ by
      dsimp [φξ]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow,
        mul_one]
    have heqY : (fun ω ↦ φξ (Y ω - t • ξ)) = fun ω ↦ |⟪ξ, Y ω⟫ - t| := funext fun ω ↦ by
      dsimp [φξ]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow,
        mul_one]
    rwa [heqX, heqY] at htest_tz

end PlanarTests

end Papers.arxiv_2610_07404
