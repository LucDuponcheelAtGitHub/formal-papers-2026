module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.Smoothness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Smooth Geodesic Minimizers, Steepness Bounds, and Polyak-Łojasiewicz Conditions

First-order optimality for geodesically smooth functions and sufficient conditions for the
Polyak-Łojasiewicz inequality from Sections 3.2 and 3.3 of `arXiv:2607.20677v1` (*First-Order
Analysis of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic
Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under standard Lean axioms
inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Proposition 3.7**: `prop37_dirDeriv_eq_zero_of_mem_argminOn`,
  `prop37_dirDeriv_eq_zero_of_mem_argmin`, `prop37_mem_argminOn_of_dirDeriv_eq_zero`,
  `prop37_mem_argmin_of_dirDeriv_eq_zero_nhds`,
  `prop37_mem_argmin_of_dirDeriv_eq_zero_argmin_subset`,
  `prop37_mem_argmin_of_dirDeriv_eq_zero_interior`.
- **Lemma 3.10 & boundary counterexample**:
  `lemma310_abs_dirDeriv_le_steepness_mul_dist`,
  `lemma310_abs_dirDeriv_le_steepnessReal_mul_dist`,
  `lemma310_abs_dirDeriv_le_steepness_mul_dist_nhds`, `cuspFn`, `cuspFn_def`,
  `lemma310_boundary_counterexample`.
- **Proposition 3.11 & boundary witness**: `prop311_dist_rpow_le_steepness`,
  `prop311_dist_rpow_le_steepness_of_mem_geodesicInterior`, `prop311_isPolyakLojasiewiczOn`,
  `prop311_closedBall_boundary_witness`.
- **Eq. (6) geodesic interior counterexample**: `geodesicInterior_literal_counterexample`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Eq. (6) (lines 181–183): `geodesicInterior_literal_counterexample` refutes
  Proposition 3.7 under literal Eq. (6) without `η(1) ∈ V` (matching `Metric.geodesicInterior`).
- Proposition 3.7, Eq. (27) (lines 640–651):
  `prop37_dirDeriv_eq_zero_of_mem_argminOn`, `prop37_dirDeriv_eq_zero_of_mem_argmin`,
  `prop37_mem_argminOn_of_dirDeriv_eq_zero`, `prop37_mem_argmin_of_dirDeriv_eq_zero_nhds`,
  `prop37_mem_argmin_of_dirDeriv_eq_zero_argmin_subset`,
  `prop37_mem_argmin_of_dirDeriv_eq_zero_interior`.
- Lemma 3.10, Eq. (30) (lines 684–689):
  `lemma310_abs_dirDeriv_le_steepness_mul_dist`,
  `lemma310_abs_dirDeriv_le_steepnessReal_mul_dist`,
  `lemma310_abs_dirDeriv_le_steepness_mul_dist_nhds`; boundary counterexample when
  `x ∈ U \ geodesicInterior U` and `U ∉ 𝓝 x`: `lemma310_boundary_counterexample`.
- Proposition 3.11, Eq. (31) (lines 691–723):
  `prop311_dist_rpow_le_steepness`,
  `prop311_dist_rpow_le_steepness_of_mem_geodesicInterior`, `prop311_isPolyakLojasiewiczOn`,
  `prop311_closedBall_boundary_witness`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Euc2Helpers

private lemma euc2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma euc2_abs_fst_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ dist u v := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

end Euc2Helpers

/-! ### 4. Proposition 3.7: First-Order Characterization of Smooth Geodesic Minimizers -/

section Prop37

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Under `HasRadialDirDerivAt` and `IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f)`,
`df(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)` for `x, y ∈ U`. -/
theorem HasRadialDirDerivAt.dirDeriv_add_strongConvex_le {U : Set G} {p μ : ℝ} {f : G → ℝ}
    {x y : G} (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y))
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f)) (hx : x ∈ U) (hy : y ∈ U) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + μ / 2 * dist x y ^ p ≤
      f y - f x := by
  rw [ofRealFn_def] at hf_scvx
  have hscvx := isStronglyGeodesicallyConvexOn_ofReal_iff.1 hf_scvx
  have hcont : Continuous (fun t : ℝ ↦
      ((f y - f x - μ / 2 * (1 - t) * dist x y ^ p : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      (continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        continuous_const))
  have htend : Tendsto (fun t : ℝ ↦ ((f y - f x - μ / 2 * (1 - t) * dist x y ^ p : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((f y - f x - μ / 2 * dist x y ^ p : ℝ) : EReal)) := by
    simpa only [sub_zero, mul_one] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hle_ev : diffQuotient (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ ((f y - f x - μ / 2 * (1 - t) * dist x y ^ p : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [diffQuotient_ofRealFn, CenteredGeodesic.ofEndpoint_apply, EReal.coe_le_coe_iff,
      div_le_iff₀ ht.1]
    have h := hscvx x hx y hy t ⟨ht.1.le, ht.2.le⟩
    linarith [show (f y - f x - μ / 2 * (1 - t) * dist x y ^ p) * t =
      t * (f y - f x) - μ / 2 * t * (1 - t) * dist x y ^ p by ring,
      show (1 - t) * f x + t * f y - f x = t * (f y - f x) by ring]
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim : geodesicSubslope (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
      ((f y - f x - μ / 2 * dist x y ^ p : ℝ) : EReal) := by
    rw [geodesicSubslope_def, ← htend.limsup_eq]
    exact liminf_le_limsup_of_frequently_le hle_ev.frequently
      ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩ ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
  rw [hrad.geodesicSubslope_eq, EReal.coe_le_coe_iff] at hlim
  linarith

/-- Under `HasRadialDirDerivAt` and `IsGeodesicallyConvexOn U (ofRealFn f)`,
`df(x)[γ_{[x,y]}] ≤ f(y) - f(x)` for `x, y ∈ U`. -/
theorem HasRadialDirDerivAt.dirDeriv_le_sub_of_geodesicallyConvexOn {U : Set G} {f : G → ℝ}
    {x y : G} (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y))
    (hf_cvx : IsGeodesicallyConvexOn U (ofRealFn f)) (hx : x ∈ U) (hy : y ∈ U) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤ f y - f x := by
  have hscvx : IsStronglyGeodesicallyConvexOn U 2 0 (ofRealFn f) := by
    rw [ofRealFn_def] at hf_cvx ⊢
    rw [isStronglyGeodesicallyConvexOn_ofReal_iff]
    intro x₀ hx₀ x₁ hx₁ t ht
    simpa using (isGeodesicallyConvexOn_ofReal_iff.1 hf_cvx) x₀ hx₀ x₁ hx₁ t ht
  have h := hrad.dirDeriv_add_strongConvex_le hscvx hx hy
  linarith [show (0 : ℝ) / 2 * dist x y ^ (2 : ℝ) = 0 by ring]

/-- Constrained forward direction of **Proposition 3.7** under `IsGeodesicallyC1On U f`: if `U` is
geodesically convex and `xBar ∈ argminOn U (ofRealFn f) ∩ geodesicInterior U`, then
`df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U`. -/
theorem IsGeodesicallyC1On.dirDeriv_eq_zero_of_mem_argminOn {U : Set G} {f : G → ℝ}
    (hU : IsGeodesicallyConvex U) (hf : IsGeodesicallyC1On U f) {xBar : G}
    (hxBar : xBar ∈ argminOn U (ofRealFn f)) (hxBar_gi : xBar ∈ geodesicInterior U)
    {y : G} (hy : y ∈ U) :
    dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0 := by
  rcases eq_or_ne y xBar with rfl | hyx
  · exact dirDeriv_ofEndpoint_self f y
  obtain ⟨z, hzU, t₀, ht₀, _, hzy, hxt⟩ :=
    exists_extension_of_mem_geodesicInterior hxBar_gi hy hyx
  have hseg := (isGeodesicallyC1On_iff.1 hf).2 z hzU y hy hzy
  have hlmin : IsLocalMin (fun t ↦ f (uniqueGeodesic z y t)) t₀ := by
    refine Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ ?_
    dsimp only
    rw [hxt]
    exact (mem_argminOn_ofRealFn_iff.1 hxBar).2 _
      ((isGeodesicallyConvex_iff_uniqueGeodesic.1 hU) z hzU y hy t ht)
  have hform := hseg.deriv_uniqueGeodesic_eq ht₀
  rw [hlmin.deriv_eq_zero, hxt] at hform
  exact (div_eq_zero_iff.1 hform.symm).resolve_right (sub_pos.2 ht₀.2).ne'

/-- Constrained forward direction of **Proposition 3.7** (Eq. (27)): under
`HasLocalUniformLipschitzGradOn U L f` on geodesically convex `U`, any
`xBar ∈ argminOn U (ofRealFn f)` in `geodesicInterior U` has zero `dirDeriv`. -/
theorem prop37_dirDeriv_eq_zero_of_mem_argminOn {U : Set G} {L : ℝ} {f : G → ℝ}
    (hU : IsGeodesicallyConvex U) (hf : HasLocalUniformLipschitzGradOn U L f) {xBar : G}
    (hxBar : xBar ∈ argminOn U (ofRealFn f)) (hxBar_gi : xBar ∈ geodesicInterior U)
    {y : G} (hy : y ∈ U) :
    dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0 :=
  (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1.dirDeriv_eq_zero_of_mem_argminOn hU hxBar
    hxBar_gi hy

/-- Global forward direction of **Proposition 3.7**: if
`argmin (ofRealFn f) ⊆ geodesicInterior U` and `xBar ∈ argmin (ofRealFn f)`, then
`df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U`. -/
theorem prop37_dirDeriv_eq_zero_of_mem_argmin {U : Set G} {L : ℝ} {f : G → ℝ}
    (hU : IsGeodesicallyConvex U) (hf : HasLocalUniformLipschitzGradOn U L f)
    (harg : argmin (ofRealFn f) ⊆ geodesicInterior U) {xBar : G}
    (hxBar : xBar ∈ argmin (ofRealFn f)) {y : G} (hy : y ∈ U) :
    dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0 :=
  prop37_dirDeriv_eq_zero_of_mem_argminOn hU hf (mem_argminOn_ofRealFn_iff.2
    ⟨geodesicInterior_subset U (harg hxBar), fun z _ ↦ (mem_argmin_ofRealFn_iff.1 hxBar) z⟩)
    (harg hxBar) hy

/-- Constrained converse of **Proposition 3.7**: if `f` is geodesically convex on `U` with
`HasLocalUniformLipschitzGradOn U L f` and `df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U` at
`xBar ∈ U`, then `xBar ∈ argminOn U (ofRealFn f)`. -/
theorem prop37_mem_argminOn_of_dirDeriv_eq_zero {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hcvx : IsGeodesicallyConvexOn U (ofRealFn f))
    {xBar : G} (hxBar : xBar ∈ U)
    (hzero : ∀ y ∈ U, dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0) :
    xBar ∈ argminOn U (ofRealFn f) := by
  rw [mem_argminOn_ofRealFn_iff]
  refine ⟨hxBar, fun y hy ↦ ?_⟩
  have hle := ((hasLocalUniformLipschitzGradOn_iff.1 hf).2.1.hasRadialDirDerivAt hxBar
    hy).dirDeriv_le_sub_of_geodesicallyConvexOn hcvx hxBar hy
  rw [hzero y hy] at hle
  linarith

/-- Global converse of **Proposition 3.7** (topological interior case `U ∈ 𝓝 xBar`): if `f` is
globally geodesically convex, `U ∈ 𝓝 xBar`, and `df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U`,
then `xBar ∈ argmin (ofRealFn f)`. -/
theorem prop37_mem_argmin_of_dirDeriv_eq_zero_nhds {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hcvx : IsGeodesicallyConvexOn univ (ofRealFn f)) {xBar : G} (hU_nhds : U ∈ 𝓝 xBar)
    (hzero : ∀ y ∈ U, dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0) :
    xBar ∈ argmin (ofRealFn f) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU_nhds
  have hcvx_U : IsGeodesicallyConvexOn U (ofRealFn f) := by
    rw [isGeodesicallyConvexOn_iff] at hcvx ⊢
    exact fun x₀ _ x₁ _ t ht ↦ hcvx x₀ (mem_univ _) x₁ (mem_univ _) t ht
  have hon := prop37_mem_argminOn_of_dirDeriv_eq_zero hf hcvx_U (mem_of_mem_nhds hU_nhds) hzero
  rw [mem_argmin_ofRealFn_iff]
  intro y
  set M : ℝ := dist xBar y + 1; have hM : 0 < M := by positivity
  set lam : ℝ := min (1 / 2) (r / (2 * M))
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hr (by positivity))
  have hlam1 : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hwU : uniqueGeodesic xBar y lam ∈ U := hball <| by
    rw [mem_ball, dist_comm, dist_left_uniqueGeodesic xBar y ⟨hlam0.le, hlam1⟩]
    have hyM : dist xBar y ≤ M := by dsimp only [M]; linarith
    have hle := mul_le_mul (min_le_right (1 / 2) (r / (2 * M))) hyM dist_nonneg
      (div_pos hr (by positivity)).le
    have hsimp : (r / (2 * M)) * M = r / 2 := by field_simp [hM.ne']
    linarith [half_lt_self hr]
  have hfx_le_fw := (mem_argminOn_ofRealFn_iff.1 hon).2 (uniqueGeodesic xBar y lam) hwU
  rw [ofRealFn_def] at hcvx
  have hfw_le := (isGeodesicallyConvexOn_ofReal_iff.1 hcvx) xBar (mem_univ _) y (mem_univ _) lam
    ⟨hlam0.le, hlam1⟩
  exact le_of_mul_le_mul_left (by linarith) hlam0

/-- Global converse of **Proposition 3.7** (nonempty `argmin` case): if `f` is geodesically convex
on `U`, `(argmin (ofRealFn f)).Nonempty`, `argmin (ofRealFn f) ⊆ U`, and
`df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U` at `xBar ∈ U`, then `xBar ∈ argmin (ofRealFn f)`. -/
theorem prop37_mem_argmin_of_dirDeriv_eq_zero_argmin_subset {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hcvx : IsGeodesicallyConvexOn U (ofRealFn f))
    {xBar : G} (hxBar : xBar ∈ U) (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_sub : argmin (ofRealFn f) ⊆ U)
    (hzero : ∀ y ∈ U, dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0) :
    xBar ∈ argmin (ofRealFn f) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have hle_star := (mem_argminOn_ofRealFn_iff.1
    (prop37_mem_argminOn_of_dirDeriv_eq_zero hf hcvx hxBar hzero)).2 xStar (harg_sub hxStar)
  rw [mem_argmin_ofRealFn_iff]
  exact fun y ↦ hle_star.trans ((mem_argmin_ofRealFn_iff.1 hxStar) y)

end Prop37

section Prop37Normed

private lemma tendsto_slope_eq_dirDeriv_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [IsUniquelyGeodesicSpace E] {f : E → ℝ}
    (hcvx : IsGeodesicallyConvexOn univ (ofRealFn f)) (xBar u : E) :
    Tendsto (fun t : ℝ ↦ (f (xBar + t • (u - xBar)) - f xBar) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar u))) := by
  rw [ofRealFn_def] at hcvx
  have hcvx_real := isGeodesicallyConvexOn_ofReal_iff.1 hcvx
  let φ : ℝ → ℝ := fun t ↦ f (xBar + t • (u - xBar))
  have hφ0 : φ 0 = f xBar := by simp [φ]
  have hline_pt (a b α : ℝ) :
      (1 - α) • (xBar + a • (u - xBar)) + α • (xBar + b • (u - xBar)) =
        xBar + ((1 - α) * a + α * b) • (u - xBar) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
      sub_add_cancel, one_smul]
  have hφ_cvx (a b α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
      φ ((1 - α) * a + α * b) ≤ (1 - α) * φ a + α * φ b := by
    have hseg := hcvx_real (xBar + a • (u - xBar)) (mem_univ _)
      (xBar + b • (u - xBar)) (mem_univ _) α hα
    rw [uniqueGeodesic_eq_lineMap _ _ hα, hline_pt] at hseg
    exact hseg
  have hmono : ∀ {s t : ℝ}, 0 < s → s ≤ t → (φ s - φ 0) / s ≤ (φ t - φ 0) / t := by
    intro s t hs hst
    have ht : 0 < t := hs.trans_le hst
    have hα : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.le ht.le, (div_le_one ht).2 hst⟩
    have hcomb := hφ_cvx 0 t (s / t) hα
    rw [mul_zero, zero_add, div_mul_cancel₀ s ht.ne'] at hcomb
    have hsub : φ s - φ 0 ≤ (s / t) * (φ t - φ 0) := by
      linarith [show (1 - s / t) * φ 0 + (s / t) * φ t - φ 0 = (s / t) * (φ t - φ 0) by ring]
    exact (div_le_iff₀ hs).2 (by
      rw [show (φ t - φ 0) / t * s = (s / t) * (φ t - φ 0) by ring]
      exact hsub)
  have hbdd : ∀ s : ℝ, 0 < s → φ 0 - φ (-1) ≤ (φ s - φ 0) / s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    have hα : 1 / (1 + s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one h1s.le, (div_le_one h1s).2 (by linarith)⟩
    have hcomb := hφ_cvx (-1) s (1 / (1 + s)) hα
    have hzero : (1 - 1 / (1 + s)) * (-1) + 1 / (1 + s) * s = 0 := by
      field_simp [h1s.ne']; ring
    rw [hzero] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb h1s.le
    have hrhs : (1 + s) * ((1 - 1 / (1 + s)) * φ (-1) + 1 / (1 + s) * φ s) =
        s * φ (-1) + φ s := by
      field_simp [h1s.ne']; ring
    have hlhs_eq : (1 + s) * φ 0 = φ 0 + s * φ 0 := by ring
    have hmul_eq : (φ 0 - φ (-1)) * s = s * φ 0 - s * φ (-1) := by ring
    rw [hrhs, hlhs_eq] at hmul
    exact (le_div_iff₀ hs).2 (by rw [hmul_eq]; linarith)
  let q : ℝ → ℝ := fun t ↦ (φ t - φ 0) / t
  let S : Set ℝ := q '' Ioc (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨q 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨φ 0 - φ (-1), by rintro _ ⟨s, hs, rfl⟩; exact hbdd s hs.1⟩
  set L : ℝ := sInf S
  have htend_q : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right L hε)
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
    have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    have hL_le : L ≤ q t := csInf_le hS_bdd ⟨t, hmem, rfl⟩
    have hqt_le : q t ≤ q t₀ := hmono ht.1 ht.2.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have htend_slope :
      Tendsto (fun t : ℝ ↦ (f (xBar + t • (u - xBar)) - f xBar) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine htend_q.congr fun t ↦ ?_
    dsimp only [q]
    rw [hφ0]
  have hdiff_tend :
      Tendsto (diffQuotient (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar u))
        (𝓝[>] (0 : ℝ)) (𝓝 (L : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto L).comp htend_slope).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hline_t : (1 - t) • xBar + t • u = xBar + t • (u - xBar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    dsimp only [Function.comp_apply]
    rw [diffQuotient_ofRealFn, CenteredGeodesic.ofEndpoint_apply,
      uniqueGeodesic_eq_lineMap xBar u ⟨ht.1.le, ht.2.le⟩, hline_t]
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hdir_eq :
      dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar u) = L := by
    rw [dirDeriv_def, geodesicSubslope_def, hdiff_tend.liminf_eq, EReal.toReal_coe]
  exact hdir_eq ▸ htend_slope

/-- Global converse of **Proposition 3.7** on a strictly convex real
normed space when `U` has nonempty interior: if `f` is globally geodesically convex and
`df(xBar)[γ_{[xBar, y]}] = 0` for all `y ∈ U`, then `xBar ∈ argmin (ofRealFn f)` unconditionally,
without assuming `xBar ∈ U` or `(argmin (ofRealFn f)).Nonempty`. -/
theorem prop37_mem_argmin_of_dirDeriv_eq_zero_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [IsUniquelyGeodesicSpace E] {U : Set E} (hU_int : (interior U).Nonempty) {f : E → ℝ}
    (hcvx : IsGeodesicallyConvexOn univ (ofRealFn f)) {xBar : E}
    (hzero : ∀ y ∈ U, dirDeriv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y) = 0) :
    xBar ∈ argmin (ofRealFn f) := by
  obtain ⟨z, hz_int⟩ := hU_int
  have hzU : z ∈ U := interior_subset hz_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
  have hcvx' := hcvx
  rw [ofRealFn_def] at hcvx'
  have hcvx_real := isGeodesicallyConvexOn_ofReal_iff.1 hcvx'
  rw [mem_argmin_ofRealFn_iff]
  intro w
  rcases eq_or_ne w xBar with rfl | hne
  · exact le_rfl
  have hnorm_pos : 0 < ‖w - xBar‖ := norm_sub_pos_iff.2 hne
  set ε : ℝ := r / (2 * ‖w - xBar‖)
  have hε : 0 < ε := div_pos hr (by positivity)
  have h1ε : 1 + ε ≠ 0 := by linarith
  set y₁ : E := z - ε • (w - xBar)
  have hy₁U : y₁ ∈ U := hball <| by
    rw [mem_ball, dist_eq_norm, show y₁ - z = -(ε • (w - xBar)) by dsimp only [y₁]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖w - xBar‖ = r / 2 := by dsimp only [ε]; field_simp [hnorm_pos.ne']
      _ < r := half_lt_self hr
  set θ : ℝ := ε / (1 + ε)
  have hθ0 : 0 < θ := div_pos hε (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1θ : 1 - θ = 1 / (1 + ε) := by dsimp only [θ]; field_simp [h1ε]; ring
  have hcomb (t : ℝ) :
      (1 - θ) • (xBar + t • (y₁ - xBar)) + θ • (xBar + t • (w - xBar)) =
        xBar + (t / (1 + ε)) • (z - xBar) := by
    have hy₁_sub : y₁ - xBar = (z - xBar) - ε • (w - xBar) := by dsimp only [y₁]; abel
    have c1 : (1 - θ) * t = t / (1 + ε) := by rw [h1θ]; ring
    have c2 : (t / (1 + ε)) * ε = θ * t := by dsimp only [θ]; field_simp [h1ε]
    rw [hy₁_sub, smul_sub, smul_add, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      smul_smul, c1, c2]
    have hsum :
        (1 - θ) • xBar + ((t / (1 + ε)) • (z - xBar) - (θ * t) • (w - xBar)) +
          (θ • xBar + (θ * t) • (w - xBar)) =
        ((1 - θ) • xBar + θ • xBar) + (t / (1 + ε)) • (z - xBar) := by abel
    rw [hsum, ← add_smul, sub_add_cancel, one_smul]
  have h_ev :
      (fun t : ℝ ↦ (1 / (1 + ε)) * ((f (xBar + (t / (1 + ε)) • (z - xBar)) - f xBar) /
        (t / (1 + ε)))) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ (1 - θ) * ((f (xBar + t • (y₁ - xBar)) - f xBar) / t) +
        θ * (f w - f xBar)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hseg1 := hcvx_real (xBar + t • (y₁ - xBar)) (mem_univ _)
      (xBar + t • (w - xBar)) (mem_univ _) θ ⟨hθ0.le, hθ1.le⟩
    rw [uniqueGeodesic_eq_lineMap _ _ ⟨hθ0.le, hθ1.le⟩, hcomb t] at hseg1
    have hseg2 := hcvx_real xBar (mem_univ _) w (mem_univ _) t ⟨ht.1.le, ht.2.le⟩
    have hline_w : (1 - t) • xBar + t • w = xBar + t • (w - xBar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [uniqueGeodesic_eq_lineMap xBar w ⟨ht.1.le, ht.2.le⟩, hline_w] at hseg2
    have hθ_seg2 : θ * f (xBar + t • (w - xBar)) ≤ θ * ((1 - t) * f xBar + t * f w) :=
      mul_le_mul_of_nonneg_left hseg2 hθ0.le
    have hdiff_le : f (xBar + (t / (1 + ε)) • (z - xBar)) - f xBar ≤
        (1 - θ) * (f (xBar + t • (y₁ - xBar)) - f xBar) + θ * t * (f w - f xBar) := by
      linarith [show (1 - θ) * f (xBar + t • (y₁ - xBar)) + θ * ((1 - t) * f xBar + t * f w) -
        f xBar = (1 - θ) * (f (xBar + t • (y₁ - xBar)) - f xBar) + θ * t * (f w - f xBar) by
        ring]
    have hdiv := div_le_div_of_nonneg_right hdiff_le ht.1.le
    have hlhs : (f (xBar + (t / (1 + ε)) • (z - xBar)) - f xBar) / t =
        1 / (1 + ε) * ((f (xBar + (t / (1 + ε)) • (z - xBar)) - f xBar) / (t / (1 + ε))) := by
      field_simp [ht.1.ne', h1ε]
    have hrhs :
        ((1 - θ) * (f (xBar + t • (y₁ - xBar)) - f xBar) + θ * t * (f w - f xBar)) / t =
          (1 - θ) * ((f (xBar + t • (y₁ - xBar)) - f xBar) / t) + θ * (f w - f xBar) := by
      field_simp [ht.1.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have htend_z :
      Tendsto (fun t : ℝ ↦ (f (xBar + t • (z - xBar)) - f xBar) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_slope_eq_dirDeriv_of_convex hcvx xBar z
    rwa [hzero z hzU] at h
  have htend_y₁ :
      Tendsto (fun t : ℝ ↦ (f (xBar + t • (y₁ - xBar)) - f xBar) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_slope_eq_dirDeriv_of_convex hcvx xBar y₁
    rwa [hzero y₁ hy₁U] at h
  have htend_div : Tendsto (fun t : ℝ ↦ t / (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦ div_pos ht (by linarith)⟩
    have hcont : Continuous (fun t : ℝ ↦ t / (1 + ε)) := continuous_id.div_const (1 + ε)
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_div] at h
  have htend_lhs :
      Tendsto (fun t : ℝ ↦ (1 / (1 + ε)) * ((f (xBar + (t / (1 + ε)) • (z - xBar)) - f xBar) /
        (t / (1 + ε)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (htend_z.comp htend_div).const_mul (1 / (1 + ε))
    rwa [mul_zero] at h
  have htend_rhs :
      Tendsto (fun t : ℝ ↦ (1 - θ) * ((f (xBar + t • (y₁ - xBar)) - f xBar) / t) +
        θ * (f w - f xBar)) (𝓝[>] (0 : ℝ)) (𝓝 (θ * (f w - f xBar))) := by
    have h := (htend_y₁.const_mul (1 - θ)).add (tendsto_const_nhds (x := θ * (f w - f xBar)))
    rwa [mul_zero, zero_add] at h
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim : 0 ≤ θ * (f w - f xBar) := le_of_tendsto_of_tendsto htend_lhs htend_rhs h_ev
  linarith [(mul_nonneg_iff_of_pos_left hθ0).1 hlim]

end Prop37Normed

/-! ### 5. Lemma 3.10 and Proposition 3.11: Steepness Bounds and Polyak-Łojasiewicz Conditions -/

section Lemma310AndProp311

variable {G : Type*} [MetricSpace G]

section UniquelyGeodesic

variable [IsUniquelyGeodesicSpace G]

private lemma ofReal_le_ereal_abs_of_coe_le {r : ℝ} {S : EReal} (_hr : 0 ≤ r)
    (hle : (r : EReal) ≤ S) : ENNReal.ofReal r ≤ S.abs := by
  induction S using EReal.rec with
  | bot => exact absurd hle (not_le_of_gt (EReal.bot_lt_coe r))
  | coe s =>
    rw [EReal.abs_def]
    exact ENNReal.ofReal_le_ofReal ((EReal.coe_le_coe_iff.1 hle).trans (le_abs_self s))
  | top => exact le_top

private lemma ofReal_normDirDeriv_le_steepness_of_nonneg {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hnonneg : 0 ≤ normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    ENNReal.ofReal (normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) ≤
      steepness f x := by
  set γ := CenteredGeodesic.ofEndpoint x y
  have hγ_ne : γ ∈ CenteredGeodesic.nontrivialSet x := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    exact fun heq ↦ hxy (by
      simpa only [γ, CenteredGeodesic.endpoint_ofEndpoint, CenteredGeodesic.endpoint_trivial]
        using (congrArg CenteredGeodesic.endpoint heq).symm)
  have hle_sup : ((dirDeriv (ofRealFn f) x γ : ℝ) : EReal) ≤ dirSuperderiv (ofRealFn f) x γ := by
    rw [← (hf.hasRadialDirDerivAt hx hy).geodesicSuperslope_eq]
    exact geodesicSuperslope_le_dirSuperderiv (ofRealFn f) x γ
  have hd_pos : 0 < dist (γ 0) (γ 1) := by
    rw [γ.apply_zero, γ.apply_one, CenteredGeodesic.endpoint_ofEndpoint]; exact dist_pos.2 hxy
  have hle_norm : ((normDirDeriv (ofRealFn f) x γ : ℝ) : EReal) ≤
      normDirSuperderiv (ofRealFn f) x γ := by
    rw [normDirDeriv_def, normDirSuperderiv_def, EReal.coe_div]
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hd_pos.le) hle_sup
  refine (ofReal_le_ereal_abs_of_coe_le hnonneg hle_norm).trans ?_
  rw [steepness_def]
  exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) x η).abs) hγ_ne

/-- At any `x ∈ geodesicInterior U` and `y ∈ U` with `x ≠ y`, `|Df(x)[γ_{[x,y]}]| ≤ |D|f(x)` in
`ℝ≥0∞` under `IsGeodesicallyC1On U f`. -/
theorem IsGeodesicallyC1On.abs_normDirDeriv_le_steepness {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ geodesicInterior U) (hy : y ∈ U)
    (hxy : x ≠ y) :
    ENNReal.ofReal |normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      steepness f x := by
  have hxU : x ∈ U := geodesicInterior_subset U hx
  rcases le_or_gt 0 (normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) with hge | hlt
  · rw [abs_of_nonneg hge]; exact ofReal_normDirDeriv_le_steepness_of_nonneg hf hxU hy hxy hge
  · obtain ⟨z, hzU, hzx, hrev⟩ :=
      hf.exists_normDirDeriv_neg_of_mem_geodesicInterior hx hy hxy.symm
    rw [abs_of_neg hlt, ← hrev]
    exact ofReal_normDirDeriv_le_steepness_of_nonneg hf hxU hzU hzx.symm (by linarith)

private lemma abs_dirDeriv_eq_abs_normDirDeriv_mul_dist (f : G → ℝ) {x y : G} (hxy : x ≠ y) :
    |dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| =
      |normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| * dist x y := by
  rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint, abs_div, abs_of_nonneg dist_nonneg,
    div_mul_cancel₀ _ (dist_ne_zero.2 hxy)]

/-- **Lemma 3.10** (Eq. (30)): under
`HasLocalUniformLipschitzGradOn U L f`, for every `x ∈ geodesicInterior U` and `y ∈ U` with
`x ≠ y`, `|df(x)[γ_{[x,y]}]| ≤ |D|f(x) d(x, y)` in `ℝ≥0∞`. -/
theorem lemma310_abs_dirDeriv_le_steepness_mul_dist {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) {x y : G} (hx : x ∈ geodesicInterior U)
    (hy : y ∈ U) (hxy : x ≠ y) :
    ENNReal.ofReal |dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      steepness f x * ENNReal.ofReal (dist x y) := by
  rw [abs_dirDeriv_eq_abs_normDirDeriv_mul_dist f hxy, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    ((hasLocalUniformLipschitzGradOn_iff.1 hf).2.1.abs_normDirDeriv_le_steepness hx hy hxy)
    bot_le

/-- Real-valued form of **Lemma 3.10** when `steepness f x ≠ ⊤`. -/
theorem lemma310_abs_dirDeriv_le_steepnessReal_mul_dist {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) {x y : G} (hx : x ∈ geodesicInterior U)
    (hy : y ∈ U) (hxy : x ≠ y) (hfin : steepness f x ≠ ⊤) :
    |dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      steepnessReal f x * dist x y := by
  have hreal : |normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      steepnessReal f x := by
    rw [steepnessReal_def, ← ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ENNReal.toReal_mono hfin
      ((hasLocalUniformLipschitzGradOn_iff.1 hf).2.1.abs_normDirDeriv_le_steepness hx hy hxy)
  rw [abs_dirDeriv_eq_abs_normDirDeriv_mul_dist f hxy]
  exact mul_le_mul_of_nonneg_right hreal dist_nonneg

/-- Strong-convexity lower bound under `HasLocalUniformLipschitzGradOn U L f`: for all `x, y ∈ U`,
`df(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)`. -/
theorem HasLocalUniformLipschitzGradOn.dirDeriv_add_strongConvex_le_sub {U : Set G} {p μ L : ℝ}
    {f : G → ℝ} (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f)) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + μ / 2 * dist x y ^ p ≤
      f y - f x :=
  ((hasLocalUniformLipschitzGradOn_iff.1 hf_lip).2.1.hasRadialDirDerivAt hx
    hy).dirDeriv_add_strongConvex_le hf_scvx hx hy

end UniquelyGeodesic

section PUniformlyConvexPL

variable {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

private lemma ofReal_le_ereal_abs_of_le_neg_coe {r : ℝ} {S : EReal}
    (hle : S ≤ ((-r : ℝ) : EReal)) : ENNReal.ofReal r ≤ S.abs := by
  induction S using EReal.rec with
  | bot => rw [EReal.abs_bot]; exact le_top
  | coe s =>
    rw [EReal.abs_def]
    exact ENNReal.ofReal_le_ofReal ((le_neg.1 (EReal.coe_le_coe_iff.1 hle)).trans (neg_le_abs s))
  | top => exact absurd hle (not_le_of_gt (EReal.coe_lt_top (-r)))

/-- Interior version of **Lemma 3.10** (Eq. (30)) on a $p$-uniformly convex metric space: under
`HasLocalUniformLipschitzGradOn U L f`, if `U ∈ 𝓝 x`, `y ∈ U`, and `x ≠ y`, then
`|df(x)[γ_{[x,y]}]| ≤ |D|f(x) d(x, y)` in `ℝ≥0∞`. -/
theorem lemma310_abs_dirDeriv_le_steepness_mul_dist_nhds {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) {x y : G} (hU : U ∈ 𝓝 x) (_hy : y ∈ U)
    (hxy : x ≠ y) :
    ENNReal.ofReal |dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      steepness f x * ENNReal.ofReal (dist x y) := by
  set γ := CenteredGeodesic.ofEndpoint x y
  have hγ_ne : γ ∈ CenteredGeodesic.nontrivialSet x := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    exact fun heq ↦ hxy (by
      simpa only [γ, CenteredGeodesic.endpoint_ofEndpoint, CenteredGeodesic.endpoint_trivial]
        using (congrArg CenteredGeodesic.endpoint heq).symm)
  have hdiff := hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) hU γ
  have hnorm_le : ENNReal.ofReal |normDirDeriv (ofRealFn f) x γ| ≤ steepness f x := by
    rw [← EReal.abs_def, ← hdiff.normDirSuperderiv_eq, steepness_def]
    exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) x η).abs) hγ_ne
  rw [abs_dirDeriv_eq_abs_normDirDeriv_mul_dist f hxy, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right hnorm_le bot_le

/-- Steepness growth bound (Proposition 3.11, Eq. (31)) on all of `U` when `U ∈ 𝓝 xStar`:
`(μ / 2) d(x, xStar)^(p - 1) ≤ |D|f(x)` for every `x ∈ U` (including boundary points
`x ∈ U \ geodesicInterior U`). -/
theorem prop311_dist_rpow_le_steepness {U : Set G} {μ L : ℝ} {f : G → ℝ} {xStar : G}
    (hxStar : xStar ∈ argminOn U (ofRealFn f)) (hU_nhds : U ∈ 𝓝 xStar) (_hμ : 0 < μ)
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f) {x : G} (hx : x ∈ U) :
    ENNReal.ofReal (μ / 2 * dist x xStar ^ (p - 1)) ≤ steepness f x := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  rcases eq_or_ne x xStar with rfl | hne
  · rw [dist_self, Real.zero_rpow (sub_pos.2 hp).ne', mul_zero, ENNReal.ofReal_zero]; exact bot_le
  set γ := CenteredGeodesic.ofEndpoint x xStar
  have hγ_ne : γ ∈ CenteredGeodesic.nontrivialSet x := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    exact fun heq ↦ hne (by
      simpa only [γ, CenteredGeodesic.endpoint_ofEndpoint, CenteredGeodesic.endpoint_trivial]
        using (congrArg CenteredGeodesic.endpoint heq).symm)
  obtain ⟨_, hmin⟩ := mem_argminOn_ofRealFn_iff.1 hxStar
  have hf_c1 := (hasLocalUniformLipschitzGradOn_iff.1 hf_lip).2.1
  have h_end_cont : Continuous (fun η : CenteredGeodesic G x ↦ η.endpoint) :=
    (CenteredGeodesic.endpointIsometryEquiv x).continuous.congr fun η ↦
      CenteredGeodesic.endpointIsometryEquiv_apply η
  have hγ_end : γ.endpoint = xStar := CenteredGeodesic.endpoint_ofEndpoint x xStar
  have h_end_tend : Tendsto (fun η : CenteredGeodesic G x ↦ η.endpoint) (𝓝 γ) (𝓝 xStar) :=
    hγ_end ▸ (h_end_cont.continuousAt (x := γ)).tendsto
  have h_ev_U : ∀ᶠ η in 𝓝 γ, η.endpoint ∈ U := h_end_tend.eventually_mem hU_nhds
  have h_slope_le : geodesicSuperslope (ofRealFn f) x ≤ᶠ[𝓝 γ]
      fun η : CenteredGeodesic G x ↦
        ((f η.endpoint - f x - μ / 2 * dist x η.endpoint ^ p : ℝ) : EReal) := by
    filter_upwards [h_ev_U] with η hηU
    have hη_eq : CenteredGeodesic.ofEndpoint x η.endpoint = η :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x η.endpoint)
    have hrad := hf_c1.hasRadialDirDerivAt hx hηU
    have hsc := hf_lip.dirDeriv_add_strongConvex_le_sub hf_scvx hx hηU
    rw [hη_eq] at hrad hsc
    rw [hrad.geodesicSuperslope_eq, EReal.coe_le_coe_iff]
    linarith
  have hf_at_star : ContinuousAt f xStar :=
    (isGeodesicallyC1On_iff.1 hf_c1).1.continuousAt hU_nhds
  have h_f_tend : Tendsto (fun η : CenteredGeodesic G x ↦ f η.endpoint) (𝓝 γ) (𝓝 (f xStar)) :=
    hf_at_star.tendsto.comp h_end_tend
  have h_dist_cont : Continuous (fun η : CenteredGeodesic G x ↦ dist x η.endpoint) :=
    continuous_const.dist h_end_cont
  have h_dist_tend :
      Tendsto (fun η : CenteredGeodesic G x ↦ dist x η.endpoint) (𝓝 γ) (𝓝 (dist x xStar)) :=
    hγ_end ▸ (h_dist_cont.continuousAt (x := γ)).tendsto
  have h_rpow_tend :
      Tendsto (fun η : CenteredGeodesic G x ↦ dist x η.endpoint ^ p)
        (𝓝 γ) (𝓝 (dist x xStar ^ p)) :=
    ((Real.continuous_rpow_const (zero_lt_one.trans hp).le).continuousAt.tendsto).comp h_dist_tend
  have h_rhs_tend :
      Tendsto (fun η : CenteredGeodesic G x ↦
          ((f η.endpoint - f x - μ / 2 * dist x η.endpoint ^ p : ℝ) : EReal))
        (𝓝 γ) (𝓝 ((f xStar - f x - μ / 2 * dist x xStar ^ p : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto).comp
      ((h_f_tend.sub tendsto_const_nhds).sub (h_rpow_tend.const_mul (μ / 2)))
  have hdir_le : dirSuperderiv (ofRealFn f) x γ ≤
      ((f xStar - f x - μ / 2 * dist x xStar ^ p : ℝ) : EReal) := by
    rw [dirSuperderiv_def, ← h_rhs_tend.limsup_eq]
    exact limsup_le_limsup h_slope_le
  have hfx_le : f xStar - f x ≤ 0 := sub_nonpos.2 (hmin x hx)
  have hdir_neg : dirSuperderiv (ofRealFn f) x γ ≤
      ((-(μ / 2 * dist x xStar ^ p) : ℝ) : EReal) :=
    hdir_le.trans (EReal.coe_le_coe_iff.2 (by linarith))
  have hd_pos : 0 < dist x xStar := dist_pos.2 hne
  have hnorm_le : normDirSuperderiv (ofRealFn f) x γ ≤
      ((-(μ / 2 * dist x xStar ^ (p - 1)) : ℝ) : EReal) := by
    rw [normDirSuperderiv_def, γ.apply_zero, γ.apply_one, CenteredGeodesic.endpoint_ofEndpoint]
    have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hd_pos.le) hdir_neg
    refine hdiv.trans_eq ?_
    rw [← EReal.coe_div]
    congr 1
    rw [Real.rpow_sub_one hd_pos.ne' p]
    ring
  refine (ofReal_le_ereal_abs_of_le_neg_coe hnorm_le).trans ?_
  rw [steepness_def]
  exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) x η).abs) hγ_ne

/-- Steepness growth bound (Proposition 3.11, Eq. (31)) for `x ∈ geodesicInterior U`
without requiring `U ∈ 𝓝 xStar`. -/
theorem prop311_dist_rpow_le_steepness_of_mem_geodesicInterior {U : Set G} {μ L : ℝ} {f : G → ℝ}
    {xStar : G} (hxStar : xStar ∈ argminOn U (ofRealFn f)) (_hμ : 0 < μ)
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f) {x : G} (hx : x ∈ geodesicInterior U) :
    ENNReal.ofReal (μ / 2 * dist x xStar ^ (p - 1)) ≤ steepness f x := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  rcases eq_or_ne x xStar with rfl | hne
  · rw [dist_self, Real.zero_rpow (sub_pos.2 hp).ne', mul_zero, ENNReal.ofReal_zero]; exact bot_le
  have hxU : x ∈ U := geodesicInterior_subset U hx
  obtain ⟨hxStarU, hmin⟩ := mem_argminOn_ofRealFn_iff.1 hxStar
  have hlow := hf_lip.dirDeriv_add_strongConvex_le_sub hf_scvx hxU hxStarU
  have hfx_ge : f xStar - f x ≤ 0 := sub_nonpos.2 (hmin x hxU)
  have hneg : μ / 2 * dist x xStar ^ p ≤
      |dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x xStar)| :=
    (by linarith : μ / 2 * dist x xStar ^ p ≤
      -dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x xStar)).trans (neg_le_abs _)
  have hd_pos : 0 < dist x xStar := dist_pos.2 hne
  have hrpow : dist x xStar ^ p = dist x xStar ^ (p - 1) * dist x xStar := by
    rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
  have hdiv : μ / 2 * dist x xStar ^ (p - 1) ≤
      |normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x xStar)| := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]
    linarith [show μ / 2 * dist x xStar ^ (p - 1) * dist x xStar = μ / 2 * dist x xStar ^ p
      by rw [hrpow]; ring]
  exact (ENNReal.ofReal_le_ofReal hdiv).trans
    ((hasLocalUniformLipschitzGradOn_iff.1 hf_lip).2.1.abs_normDirDeriv_le_steepness hx hxStarU
      hne)

/-- **Proposition 3.11**: on a $p$-uniformly convex metric space,
if `U` is a geodesically convex neighborhood of `xStar ∈ argminOn U (ofRealFn f)` with
`argminOn U (ofRealFn f) ⊆ geodesicInterior U`, `f` is strongly geodesically convex on `U` with
modulus `μ > 0`, and `f` has local uniform Lipschitz gradient on `U` with constant `L > 0`, then
`f` satisfies the Polyak-Łojasiewicz property at `xStar` on all of `U` with constant
`(2 / L) * (μ / 2) ^ (2 / (p - 1))`. -/
theorem prop311_isPolyakLojasiewiczOn {U : Set G} {μ L : ℝ} {f : G → ℝ} {xStar : G}
    (hU : IsGeodesicallyConvex U) (hU_nhds : U ∈ 𝓝 xStar)
    (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (harg_gi : argminOn U (ofRealFn f) ⊆ geodesicInterior U) (hμ : 0 < μ)
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f) :
    IsPolyakLojasiewiczOn U p ((2 / L) * (μ / 2) ^ (2 / (p - 1))) f xStar := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf_lip).1
  set q : ℝ := 2 / (p - 1); have hq : 0 < q := div_pos two_pos (sub_pos.2 hp)
  set C_U : ℝ := (2 / L) * (μ / 2) ^ q
  have hC_pos : 0 < C_U := mul_pos (div_pos two_pos hL) (Real.rpow_pos_of_pos (half_pos hμ) q)
  rw [isPolyakLojasiewiczOn_iff]
  refine ⟨hC_pos, fun x hx ↦ ?_⟩
  have hxStarU : xStar ∈ U := (mem_argminOn_ofRealFn_iff.1 hxStar).1
  have hsmooth := (isLocallyLSmoothOn_iff.1 hf_lip.isLocallyLSmoothOn).2 xStar hxStarU x hx
  rw [prop37_dirDeriv_eq_zero_of_mem_argminOn hU hf_lip hxStar (harg_gi hxStar) hx, zero_add,
    dist_comm xStar x] at hsmooth
  have hmul : C_U * (f x - f xStar) ≤ (μ / 2) ^ q * dist x xStar ^ 2 :=
    (mul_le_mul_of_nonneg_left hsmooth hC_pos.le).trans_eq
      (by dsimp only [C_U]; field_simp [hL.ne'])
  set A : ℝ := μ / 2 * dist x xStar ^ (p - 1)
  have hA_pow : (μ / 2) ^ q * dist x xStar ^ 2 = A ^ q := by
    dsimp only [A]
    rw [Real.mul_rpow (half_pos hμ).le (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul dist_nonneg, show (p - 1) * q = 2 from mul_div_cancel₀ 2 (sub_pos.2 hp).ne',
      Real.rpow_two]
  rw [hA_pow] at hmul
  calc ENNReal.ofReal (C_U * (f x - f xStar))
      ≤ ENNReal.ofReal (A ^ q) := ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal A ^ q := (ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (half_pos hμ).le (Real.rpow_nonneg dist_nonneg _)) hq.le).symm
    _ ≤ steepness f x ^ q := ENNReal.rpow_le_rpow
        (prop311_dist_rpow_le_steepness (p := p) (c := c) hxStar hU_nhds hμ hf_scvx hf_lip hx)
        hq.le

end PUniformlyConvexPL

end Lemma310AndProp311

section Prop311BoundaryWitness

private lemma normSq_dirDeriv (u v : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv (ofRealFn (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)) u
        (CenteredGeodesic.ofEndpoint u v) =
      2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1)) := by
  let l₀ : ℝ → ℝ := fun t ↦ (1 - t) * u 0 + t * v 0
  let l₁ : ℝ → ℝ := fun t ↦ (1 - t) * u 1 + t * v 1
  have hl₀ : HasDerivAt l₀ (v 0 - u 0) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).mul_const
      (u 0)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0))).congr_deriv (by ring)
  have hl₁ : HasDerivAt l₁ (v 1 - u 1) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).mul_const
      (u 1)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 1))).congr_deriv (by ring)
  have hq : HasDerivAt (fun t ↦ l₀ t ^ 2 + l₁ t ^ 2)
      (2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1))) 0 := by
    refine ((hl₀.pow 2).fun_add (hl₁.pow 2)).congr_deriv ?_
    dsimp only [l₀, l₁]
    norm_num
    ring
  have hcongr : HasDerivWithinAt
      (fun t ↦ ‖CenteredGeodesic.ofEndpoint u v t‖ ^ 2)
      (2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1))) (Ioi 0) 0 := by
    refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨ht.1.le, ht.2.le⟩,
        euc2_norm_sq_eq]
      simp only [l₀, l₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero, euc2_norm_sq_eq]
      simp only [l₀, l₁, sub_zero, one_mul, zero_mul, add_zero]
  exact (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hcongr).2

private lemma normSq_hasLocalUniformLipschitzGradOn (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasLocalUniformLipschitzGradOn U 2 (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) := by
  rw [hasLocalUniformLipschitzGradOn_iff]
  have hc1 : IsGeodesicallyC1On U (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) := by
    rw [isGeodesicallyC1On_iff]
    refine ⟨(continuous_norm.pow 2).continuousOn, fun u _ v _ _ ↦ ?_⟩
    rw [isGeodesicallyC1Along_iff]
    have hl₀ : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) * u 0 + t * v 0) :=
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u 0))).add
        (contDiff_id.mul (contDiff_const (c := v 0)))
    have hl₁ : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) * u 1 + t * v 1) :=
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u 1))).add
        (contDiff_id.mul (contDiff_const (c := v 1)))
    refine ((hl₀.pow 2).add (hl₁.pow 2)).contDiffOn.congr fun r hr ↦ ?_
    rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v hr, euc2_norm_sq_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨two_pos, hc1, fun u _ v _ t ht s hs ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
      normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
  have hd_pos : 0 < dist u v := dist_pos.2 huv
  set zt := uniqueGeodesic u v t; set zs := uniqueGeodesic u v s
  have h_norm (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      normDirDeriv (ofRealFn (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2))
          (uniqueGeodesic u v r) (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
        2 * ((uniqueGeodesic u v r) 0 * (v 0 - u 0) +
          (uniqueGeodesic u v r) 1 * (v 1 - u 1)) / dist u v := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, normSq_dirDeriv,
      dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩]
    have h0 : v 0 - (uniqueGeodesic u v r) 0 = (1 - r) * (v 0 - u 0) := by
      rw [uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h1 : v 1 - (uniqueGeodesic u v r) 1 = (1 - r) * (v 1 - u 1) := by
      rw [uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h0, h1]
    field_simp [(sub_pos.2 hr.2).ne', hd_pos.ne']
  rw [h_norm t ht, h_norm s hs, ← sub_div,
    show 2 * (zt 0 * (v 0 - u 0) + zt 1 * (v 1 - u 1)) -
      2 * (zs 0 * (v 0 - u 0) + zs 1 * (v 1 - u 1)) =
      2 * ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) by ring,
    abs_div, abs_of_pos hd_pos, abs_mul, abs_of_pos two_pos, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hd_pos).2 ?_) zero_le_two
  rw [← Real.sqrt_sq_eq_abs, euc2_dist_eq zt zs, dist_comm u v, euc2_dist_eq v u,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  linarith [sq_nonneg ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)),
    show ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 +
        ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)) ^ 2 =
      ((zt 0 - zs 0) ^ 2 + (zt 1 - zs 1) ^ 2) * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) by ring]

/-- Non-degenerate closed-ball boundary witness for **Proposition 3.11**: on
`EuclideanSpace ℝ (Fin 2)` (`p = c = 2`), `U = closedBall 0 1`, `f v = ‖v‖ ^ 2`, and
`xStar = 0`, all hypotheses of `prop311_isPolyakLojasiewiczOn` hold (with `μ = L = 2`),
`x = (1, 0) ∈ U \ geodesicInterior U` is a boundary point, and `IsPolyakLojasiewiczOn U 2 1 f 0`
holds on all of `U`. -/
theorem prop311_closedBall_boundary_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsGeodesicallyConvex U ∧
      U ∈ 𝓝 xStar ∧
      xStar ∈ argminOn U (ofRealFn f) ∧
      argminOn U (ofRealFn f) ⊆ geodesicInterior U ∧
      IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) ∧
      HasLocalUniformLipschitzGradOn U 2 f ∧
      x ∈ U \ geodesicInterior U ∧
      IsPolyakLojasiewiczOn U 2 1 f 0 := by
  intro U f xStar x
  have hU_cvx : IsGeodesicallyConvex U := by
    rw [isGeodesicallyConvex_iff_uniqueGeodesic]
    intro u hu v hv t ht
    rw [mem_closedBall, dist_zero_right, uniqueGeodesic_eq_lineMap u v ht]
    rw [mem_closedBall, dist_zero_right] at hu hv
    calc ‖(1 - t) • u + t • v‖
        ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
      _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
          Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hu (sub_nonneg.2 ht.2))
        (mul_le_mul_of_nonneg_left hv ht.1)
      _ = 1 := by ring
  have hU_nhds : U ∈ 𝓝 xStar := closedBall_mem_nhds 0 zero_lt_one
  have hxStar_min : xStar ∈ argminOn U (ofRealFn f) := by
    rw [mem_argminOn_ofRealFn_iff]
    refine ⟨mem_closedBall_self zero_le_one, fun v _ ↦ ?_⟩
    simp only [f, xStar, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have h0_gi : xStar ∈ geodesicInterior U := by
    rw [mem_geodesicInterior_iff]
    refine ⟨mem_closedBall_self zero_le_one, fun y hy _ ↦ ⟨-y, ?_, 1 / 2, ⟨by norm_num,
      by norm_num⟩, ?_⟩⟩
    · rw [mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right]
      exact mem_closedBall.1 hy
    · rw [uniqueGeodesic_eq_lineMap y (-y) ⟨by norm_num, by norm_num⟩]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, xStar,
        PiLp.zero_apply]
      ring
  have harg_gi : argminOn U (ofRealFn f) ⊆ geodesicInterior U := by
    intro v hv
    have hv0 : v = xStar := by
      have hle := (mem_argminOn_ofRealFn_iff.1 hv).2 xStar (mem_closedBall_self zero_le_one)
      change ‖v‖ ^ 2 ≤ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 at hle
      rw [norm_zero, zero_pow two_ne_zero] at hle
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
    exact hv0 ▸ h0_gi
  have hf_scvx : IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) := by
    have h_univ := IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow
      (X := EuclideanSpace ℝ (Fin 2)) (p := 2) (c := 2) 0
    rw [ofRealFn_def, isStronglyGeodesicallyConvexOn_ofReal_iff]
    rw [isStronglyGeodesicallyConvexOn_ofReal_iff] at h_univ
    intro u _ v _ t ht
    dsimp only [f]
    rw [← Real.rpow_two ‖uniqueGeodesic u v t‖, ← dist_zero_right (uniqueGeodesic u v t),
      ← Real.rpow_two ‖u‖, ← dist_zero_right u, ← Real.rpow_two ‖v‖, ← dist_zero_right v]
    exact h_univ u (mem_univ _) v (mem_univ _) t ht
  have hf_lip : HasLocalUniformLipschitzGradOn U 2 f := normSq_hasLocalUniformLipschitzGradOn U
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx_norm_sq : ‖x‖ ^ 2 = 1 := by rw [euc2_norm_sq_eq, hx0, hx1]; norm_num
  have hxU : x ∈ U := by
    rw [mem_closedBall, dist_zero_right]
    have hmul : (‖x‖ - 1) * (‖x‖ + 1) = ‖x‖ ^ 2 - 1 := by ring
    rw [hx_norm_sq, sub_self] at hmul
    rcases mul_eq_zero.1 hmul with h1 | h2 <;> linarith [norm_nonneg x]
  have hx_not_gi : x ∉ geodesicInterior U := by
    intro hgi
    have hyx : (0 : EuclideanSpace ℝ (Fin 2)) ≠ x := fun h ↦ by
      have h0 := congrArg (· 0) h
      rw [PiLp.zero_apply, hx0] at h0
      exact zero_ne_one h0
    obtain ⟨z, hz, t, ht, hzx⟩ :=
      (mem_geodesicInterior_iff.1 hgi).2 0 (mem_closedBall_self zero_le_one) hyx
    rw [uniqueGeodesic_eq_lineMap 0 z ⟨ht.1.le, ht.2.le⟩, smul_zero, zero_add] at hzx
    have h0 := congrArg (· 0) hzx
    rw [PiLp.smul_apply, smul_eq_mul, hx0] at h0
    have hz0 : z 0 ≤ 1 := by
      have habs := euc2_abs_fst_sub_le_dist z 0
      rw [PiLp.zero_apply, sub_zero] at habs
      exact (le_abs_self (z 0)).trans (habs.trans (mem_closedBall.1 hz))
    have hmul : t * z 0 ≤ t * 1 := mul_le_mul_of_nonneg_left hz0 ht.1.le
    linarith [ht.2]
  have hPL := prop311_isPolyakLojasiewiczOn (p := 2) (c := 2) hU_cvx hU_nhds hxStar_min harg_gi
    two_pos hf_scvx hf_lip
  have hC_eq : (2 / (2 : ℝ)) * (2 / 2) ^ (2 / ((2 : ℝ) - 1)) = 1 := by norm_num
  rw [hC_eq] at hPL
  exact ⟨hU_cvx, hU_nhds, hxStar_min, harg_gi, hf_scvx, hf_lip, ⟨hxU, hx_not_gi⟩, hPL⟩

end Prop311BoundaryWitness

section Lemma310BoundaryCounterexample

/-- Cusp function on `EuclideanSpace ℝ (Fin 2)` used in the boundary counterexample for
Lemma 3.10: equal to `-v 0` along the segment `[0, 1] × {0}` while vanishing near `0` along every
ray outside the positive first axis. -/
noncomputable def cuspFn (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < v 0 then -max 0 (v 0 - |v 1| / v 0) else 0

theorem cuspFn_def (v : EuclideanSpace ℝ (Fin 2)) :
    cuspFn v = if 0 < v 0 then -max 0 (v 0 - |v 1| / v 0) else 0 := by rfl

private def cuspSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = 0}

private noncomputable def cuspQuad (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (v 0) ^ 2 + cuspFn v

private lemma cuspFn_abs_le (v : EuclideanSpace ℝ (Fin 2)) : |cuspFn v| ≤ |v 0| := by
  rw [cuspFn_def]
  split_ifs with h0
  · rw [abs_neg, abs_of_nonneg (le_max_left _ _), abs_of_pos h0]
    exact max_le h0.le (sub_le_self _ (div_nonneg (abs_nonneg _) h0.le))
  · simp [abs_nonneg]

private lemma continuous_cuspFn : Continuous cuspFn := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy 0 (v 0) with hpos | heq | hneg
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 0 < w 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have hcont_on : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
        -max 0 (w 0 - |w 1| / w 0)) {w | 0 < w 0} :=
      (ContinuousOn.sup continuousOn_const
        ((PiLp.continuous_apply 2 _ 0).continuousOn.sub
          (((continuous_abs.comp (PiLp.continuous_apply 2 _ 1)).continuousOn).div
            (PiLp.continuous_apply 2 _ 0).continuousOn
            fun w hw ↦ (mem_ofPred.1 hw).ne'))).neg
    exact (hcont_on.continuousAt (hopen.mem_nhds hpos)).congr_of_eventuallyEq <| by
      filter_upwards [hopen.mem_nhds hpos] with w hw
      rw [cuspFn_def]; split_ifs with h
      · rfl
      · exact absurd (mem_ofPred.1 hw) h
  · rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun {w} hw ↦ ?_⟩
    rw [Real.dist_eq, show cuspFn v = 0 by simp [cuspFn_def, ← heq], sub_zero]
    have hw0 : |w 0| ≤ dist w v := by
      simpa only [← heq, sub_zero] using euc2_abs_fst_sub_le_dist w v
    exact ((cuspFn_abs_le w).trans hw0).trans_lt hw
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 0} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [hopen.mem_nhds hneg] with w hw
      have hnw : ¬ 0 < w 0 := not_lt.2 (show w 0 < 0 from hw).le
      rw [cuspFn_def]; split_ifs
      rfl

private lemma cuspFn_on_segment {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ cuspSegment) :
    cuspFn v = -v 0 := by
  obtain ⟨hv0, hv1⟩ := hv
  rw [cuspFn_def, hv1, abs_zero, zero_div, sub_zero]
  rcases eq_or_lt_of_le hv0.1 with h0 | hpos
  · simp [← h0]
  · simp [hpos, max_eq_right hpos.le]

private lemma isGeodesicallyConvex_cuspSegment : IsGeodesicallyConvex cuspSegment := by
  rw [isGeodesicallyConvex_iff_uniqueGeodesic]
  intro u hu v hv t ht
  rw [uniqueGeodesic_eq_lineMap u v ht]
  refine ⟨?_, by simp [hu.2, hv.2]⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hu.1.1, hv.1.1, ht.1, ht.2], by nlinarith [hu.1.2, hv.1.2, ht.1, ht.2]⟩

private lemma dist_on_cuspSegment {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ cuspSegment)
    (hv : v ∈ cuspSegment) : dist u v = |u 0 - v 0| := by
  rw [euc2_dist_eq, hu.2, hv.2, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private lemma cuspQuad_dirDeriv_on_segment (a : ℝ) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ cuspSegment) (hv : v ∈ cuspSegment) :
    dirDeriv (ofRealFn (cuspQuad a)) u (CenteredGeodesic.ofEndpoint u v) =
      (2 * a * u 0 - 1) * (v 0 - u 0) := by
  let q : ℝ → ℝ := fun t ↦ a * ((1 - t) * u 0 + t * v 0) ^ 2 - ((1 - t) * u 0 + t * v 0)
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * u 0 + t * v 0) (v 0 - u 0) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).mul_const
      (u 0)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0))).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ ↦ a * ((1 - t) * u 0 + t * v 0) ^ 2)
      (a * (((2 : ℕ) : ℝ) * ((1 - 0) * u 0 + 0 * v 0) ^ (2 - 1) * (v 0 - u 0))) 0 :=
    (hlin.pow 2).const_mul a
  have hq_at : HasDerivAt q ((2 * a * u 0 - 1) * (v 0 - u 0)) 0 :=
    (hsq.fun_sub hlin).congr_deriv (by push_cast; ring)
  have hcongr : HasDerivWithinAt (fun t ↦ cuspQuad a (CenteredGeodesic.ofEndpoint u v t))
      ((2 * a * u 0 - 1) * (v 0 - u 0)) (Ioi 0) 0 := by
    refine hq_at.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem := (isGeodesicallyConvex_iff_uniqueGeodesic.1 isGeodesicallyConvex_cuspSegment)
        u hu v hv t ⟨ht.1.le, ht.2.le⟩
      rw [CenteredGeodesic.ofEndpoint_apply]
      dsimp only [cuspQuad, q]
      rw [cuspFn_on_segment hmem, uniqueGeodesic_eq_lineMap u v ⟨ht.1.le, ht.2.le⟩]
      simp [sub_eq_add_neg]
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]
      dsimp only [cuspQuad, q]; rw [cuspFn_on_segment hu]; ring
  exact (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hcongr).2

private lemma hasLocalUniformLipschitzGradOn_cuspQuad (a L : ℝ) (hL : 0 < L)
    (haL : 2 * |a| ≤ L) :
    HasLocalUniformLipschitzGradOn cuspSegment L (cuspQuad a) := by
  rw [hasLocalUniformLipschitzGradOn_iff]
  have hc1_on : IsGeodesicallyC1On cuspSegment (cuspQuad a) := by
    rw [isGeodesicallyC1On_iff]
    refine ⟨((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
      continuous_cuspFn).continuousOn, fun u hu v hv _ ↦ ?_⟩
    rw [isGeodesicallyC1Along_iff]
    have hlin : ContDiff ℝ 1 (fun r : ℝ ↦ (1 - r) * u 0 + r * v 0) :=
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u 0))).add
        (contDiff_id.mul (contDiff_const (c := v 0)))
    refine (((contDiff_const (c := a)).mul (hlin.pow 2)).sub hlin).contDiffOn.congr
      fun r hr ↦ ?_
    have hmem := (isGeodesicallyConvex_iff_uniqueGeodesic.1 isGeodesicallyConvex_cuspSegment)
      u hu v hv r hr
    rw [CenteredGeodesic.ofEndpoint_apply]
    dsimp only [cuspQuad]
    rw [cuspFn_on_segment hmem, uniqueGeodesic_eq_lineMap u v hr]; simp [sub_eq_add_neg]
  refine ⟨hL, hc1_on, fun u hu v hv t ht s hs ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
      normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
  have hu0v0 : v 0 - u 0 ≠ 0 := fun heq ↦
    huv (euc2_ext (sub_eq_zero.1 heq).symm (hu.2.trans hv.2.symm))
  set zt := uniqueGeodesic u v t; set zs := uniqueGeodesic u v s
  have hzt := (isGeodesicallyConvex_iff_uniqueGeodesic.1 isGeodesicallyConvex_cuspSegment)
    u hu v hv t ⟨ht.1, ht.2.le⟩
  have hzs := (isGeodesicallyConvex_iff_uniqueGeodesic.1 isGeodesicallyConvex_cuspSegment)
    u hu v hv s ⟨hs.1, hs.2.le⟩
  have h_norm (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (hz : uniqueGeodesic u v r ∈ cuspSegment) :
      normDirDeriv (ofRealFn (cuspQuad a)) (uniqueGeodesic u v r)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
      (2 * a * (uniqueGeodesic u v r) 0 - 1) * ((v 0 - u 0) / |v 0 - u 0|) := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, cuspQuad_dirDeriv_on_segment a hz hv,
      dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩, dist_on_cuspSegment hu hv,
      abs_sub_comm (u 0) (v 0)]
    have hdiff : v 0 - (uniqueGeodesic u v r) 0 = (1 - r) * (v 0 - u 0) := by
      rw [uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]; simp; ring
    rw [hdiff]; field_simp [(sub_pos.2 hr.2).ne', abs_ne_zero.2 hu0v0]
  rw [h_norm t ht hzt, h_norm s hs hzs, ← sub_mul, abs_mul,
    show |(v 0 - u 0) / abs (v 0 - u 0)| = 1 by
      rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hu0v0)],
    mul_one, show 2 * a * zt 0 - 1 - (2 * a * zs 0 - 1) = 2 * a * (zt 0 - zs 0) by ring,
    abs_mul, abs_mul, Nat.abs_ofNat, ← dist_on_cuspSegment hzt hzs]
  exact mul_le_mul_of_nonneg_right haL dist_nonneg

private lemma steepness_cuspQuad_zero (a : ℝ) : steepness (cuspQuad a) 0 = 0 := by
  have hslope (η : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) 0) :
      geodesicSuperslope (ofRealFn (cuspQuad a)) 0 η =
        if 0 < η.endpoint 0 ∧ η.endpoint 1 = 0 then ((-η.endpoint 0 : ℝ) : EReal) else 0 := by
    set v := η.endpoint
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have h0 : cuspQuad a 0 = 0 := by simp [cuspQuad, cuspFn_def]
    by_cases hv : 0 < v 0 ∧ v 1 = 0
    · have hc : Continuous (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 - v 0 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.comp
          (((continuous_const.mul continuous_id).mul continuous_const).sub continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 - v 0 : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 ((-v 0 : ℝ) : EReal)) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hcongr : (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 - v 0 : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
          diffQuotient (ofRealFn (cuspQuad a)) 0 η := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hηt : η t = uniqueGeodesic 0 v t := rfl
        rw [diffQuotient_ofRealFn, hηt,
          uniqueGeodesic_eq_lineMap 0 v ⟨ht.1.le, ht.2.le⟩, h0, sub_zero, smul_zero, zero_add]
        have htv0 : 0 < (t • v) 0 := by simp [mul_pos ht.1 hv.1]
        have htv1 : (t • v) 1 = 0 := by simp [hv.2]
        dsimp only [cuspQuad]
        rw [cuspFn_def, ite_eq_left_iff.2 fun h ↦ absurd htv0 h, htv1, abs_zero, zero_div,
          sub_zero, max_eq_right htv0.le]
        simp only [PiLp.smul_apply, smul_eq_mul]; congr 1; field_simp [ht.1.ne']; ring
      rw [geodesicSuperslope_def, (htend.congr' hcongr).limsup_eq]; simp [hv]
    · have hδ_ex : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ, cuspFn (t • v) = 0 := by
        by_cases hv0 : 0 < v 0
        · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv ⟨hv0, h1⟩
          refine ⟨min 1 (|v 1| / (v 0) ^ 2),
            lt_min zero_lt_one (div_pos (abs_pos.2 hv1) (sq_pos_of_pos hv0)), min_le_left _ _,
            fun t ht ↦ ?_⟩
          have htv0 : 0 < (t • v) 0 := by simp [mul_pos ht.1 hv0]
          rw [cuspFn_def, ite_eq_left_iff.2 fun h ↦ absurd htv0 h]
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1,
            mul_div_mul_left |v 1| (v 0) ht.1.ne']
          have hle : t * v 0 ≤ |v 1| / v 0 :=
            (mul_le_mul_of_nonneg_right (ht.2.le.trans (min_le_right _ _)) hv0.le).trans_eq
              (by field_simp [hv0.ne'])
          rw [max_eq_left (sub_nonpos.2 hle), neg_zero]
        · refine ⟨1, zero_lt_one, le_rfl, fun t ht ↦ ?_⟩
          have hntv0 : ¬ 0 < (t • v) 0 := by
            simp only [PiLp.smul_apply, smul_eq_mul, not_lt]
            exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (not_lt.1 hv0)
          rw [cuspFn_def, ite_eq_right_iff.2 fun h ↦ absurd h hntv0]
      obtain ⟨δ, hδ0, hδ1, hcusp0⟩ := hδ_ex
      have hc : Continuous (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.comp ((continuous_const.mul continuous_id).mul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hcongr : (fun t : ℝ ↦ ((a * t * (v 0) ^ 2 : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
          diffQuotient (ofRealFn (cuspQuad a)) 0 η := by
        filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
        have hηt : η t = uniqueGeodesic 0 v t := rfl
        rw [diffQuotient_ofRealFn, hηt,
          uniqueGeodesic_eq_lineMap 0 v ⟨ht.1.le, ht.2.le.trans hδ1⟩, h0, sub_zero, smul_zero,
          zero_add]
        dsimp only [cuspQuad]; rw [hcusp0 t ht, add_zero]
        simp only [PiLp.smul_apply, smul_eq_mul]; congr 1; field_simp [ht.1.ne']
      rw [geodesicSuperslope_def, (htend.congr' hcongr).limsup_eq]; simp [hv]
  have hdir0 (γ : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) 0) :
      dirSuperderiv (ofRealFn (cuspQuad a)) 0 γ = 0 := by
    apply le_antisymm
    · rw [dirSuperderiv_def, limsup_eq]
      refine csInf_le ⟨⊥, fun _ _ ↦ bot_le⟩ (mem_ofPred.2 <| Eventually.of_forall fun η ↦ ?_)
      rw [hslope η]
      split_ifs with h
      · exact EReal.coe_nonpos.2 (by linarith [h.1])
      · exact le_rfl
    · rw [dirSuperderiv_def, limsup_eq]
      refine le_sInf fun b hb ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (mem_ofPred.1 hb)
      set u : EuclideanSpace ℝ (Fin 2) :=
        γ.endpoint + WithLp.toLp 2 ![0, if γ.endpoint 1 = 0 then r / 2 else 0]
      have hu1 : u 1 ≠ 0 := by by_cases h1 : γ.endpoint 1 = 0 <;> simp [u, h1, (half_pos hr).ne']
      have hdist : dist (CenteredGeodesic.ofEndpoint 0 u) γ < r := by
        rw [CenteredGeodesic.dist_def, CenteredGeodesic.endpoint_ofEndpoint, euc2_dist_eq]
        have hu0_eq : u 0 = γ.endpoint 0 := by simp [u]
        rw [hu0_eq, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
        by_cases h1 : γ.endpoint 1 = 0
        · simp [u, h1, abs_of_pos (half_pos hr), half_lt_self hr]
        · simp [u, h1, hr]
      have hle := hball hdist
      rw [hslope, CenteredGeodesic.endpoint_ofEndpoint,
        ite_eq_right_iff.2 fun h ↦ absurd h.2 hu1] at hle
      exact hle
  rw [steepness_def]
  refine iSup₂_eq_bot.2 fun γ _ ↦ ?_
  rw [normDirSuperderiv_def, hdir0 γ, EReal.zero_div, EReal.abs_zero, bot_eq_zero]

/-- **Lemma 3.10 Boundary Counterexample**: on `G = EuclideanSpace ℝ (Fin 2)` and the geodesically
convex segment `U = [0, 1] × {0}`, `cuspFn` is globally continuous and has `1`-Lipschitz geodesic
gradients on `U`, yet at the boundary point `x = 0 ∈ U \ geodesicInterior U` and `y = (1, 0) ∈ U`,
`|df(x)[γ_{[x,y]}]| = 1 > 0 = |D|f(x) d(x, y)`. -/
theorem lemma310_boundary_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = 0}
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsGeodesicallyConvex U ∧
      Continuous cuspFn ∧
      HasLocalUniformLipschitzGradOn U 1 cuspFn ∧
      x ∈ U ∧ x ∉ geodesicInterior U ∧ y ∈ U ∧ x ≠ y ∧
      steepness cuspFn x = 0 ∧
      ¬ (ENNReal.ofReal |dirDeriv (ofRealFn cuspFn) x (CenteredGeodesic.ofEndpoint x y)| ≤
          steepness cuspFn x * ENNReal.ofReal (dist x y)) := by
  intro U x y
  have hxU : x ∈ cuspSegment := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have hyU : y ∈ cuspSegment := ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  have hxy : x ≠ y := fun h ↦ by have h0 := congrArg (· 0) h; simp [x, y] at h0
  have hx_not_gi : x ∉ geodesicInterior U := by
    intro hgi
    obtain ⟨z, hz, t, ht, hxt⟩ := (mem_geodesicInterior_iff.1 hgi).2 y hyU hxy.symm
    have h0 := congrArg (· 0) hxt
    rw [uniqueGeodesic_eq_lineMap y z ⟨ht.1.le, ht.2.le⟩] at h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, PiLp.zero_apply] at h0
    change (1 - t) * 1 + t * z 0 = 0 at h0
    nlinarith [ht.1, ht.2, hz.1.1]
  have hcusp_eq : cuspFn = cuspQuad 0 := by ext v; simp [cuspQuad]
  have hlip : HasLocalUniformLipschitzGradOn U 1 cuspFn :=
    hcusp_eq ▸ hasLocalUniformLipschitzGradOn_cuspQuad 0 1 zero_lt_one (by norm_num)
  have hsteep : steepness cuspFn x = 0 := hcusp_eq ▸ steepness_cuspQuad_zero 0
  have hdir : dirDeriv (ofRealFn cuspFn) x (CenteredGeodesic.ofEndpoint x y) = -1 := by
    rw [hcusp_eq, cuspQuad_dirDeriv_on_segment 0 hxU hyU]
    change (2 * 0 * (0 : ℝ) - 1) * ((1 : ℝ) - 0) = -1; ring
  refine ⟨isGeodesicallyConvex_cuspSegment, continuous_cuspFn, hlip, hxU, hx_not_gi, hyU, hxy,
    hsteep, ?_⟩
  rw [hdir, hsteep, zero_mul, abs_neg, abs_one, ENNReal.ofReal_one]
  exact not_le_of_gt zero_lt_one

end Lemma310BoundaryCounterexample

section LiteralGeodesicInteriorCounterexample

private lemma real_id_hasRadialDirDerivAt (u v : ℝ) :
    HasRadialDirDerivAt (ofRealFn (id : ℝ → ℝ)) u (CenteredGeodesic.ofEndpoint u v) ∧
      dirDeriv (ofRealFn (id : ℝ → ℝ)) u (CenteredGeodesic.ofEndpoint u v) = v - u := by
  have hderiv : HasDerivWithinAt
      (fun t : ℝ ↦ (id : ℝ → ℝ) (CenteredGeodesic.ofEndpoint u v t)) (v - u) (Ioi 0) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + t * v) (v - u) 0 := by
      simpa using ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const u).fun_add
        ((hasDerivAt_id' 0).mul_const v)).congr_deriv (by ring)
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨ht.1.le, ht.2.le⟩]
      simp [smul_eq_mul]
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp
  exact hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hderiv

private lemma real_id_normDirDeriv_trunc (x y : ℝ) (hxy : x ≠ y) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    normDirDeriv (ofRealFn (id : ℝ → ℝ)) (uniqueGeodesic x y t)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t) y) =
      (y - x) / |x - y| := by
  have ht_pos : 0 < 1 - t := sub_pos.2 ht.2
  have hxy_abs : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have hu : uniqueGeodesic x y t = (1 - t) * x + t * y := by
    simpa [smul_eq_mul] using uniqueGeodesic_eq_lineMap x y ⟨ht.1, ht.2.le⟩
  rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint, (real_id_hasRadialDirDerivAt _ y).2, Real.dist_eq, hu]
  have hsub : y - ((1 - t) * x + t * y) = (1 - t) * (y - x) := by ring
  have habs : |(1 - t) * x + t * y - y| = (1 - t) * |x - y| := by
    rw [show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring, abs_mul, abs_of_pos ht_pos]
  rw [hsub, habs, mul_div_mul_left _ _ ht_pos.ne']

/-- **Eq. (6) Geodesic Interior Counterexample**: under the literal text of Eq. (6)
(`LukPinYan_arxiv.tex` lines 181–183), which allows the extending geodesic `η ∈ G_y^∘` to have
endpoint outside `V`, every point of `V = Icc (0 : ℝ) 1` lies in the literal geodesic interior of
`V`, yet at the minimizer `xBar = 0 ∈ argminOn V (ofRealFn id)` of `f(x) = x`,
`0 ∉ geodesicInterior V` and `df(0)[γ_{[0,1]}] = 1 ≠ 0` (refuting Proposition 3.7 under literal
Eq. (6)). -/
theorem geodesicInterior_literal_counterexample :
    let V : Set ℝ := Icc (0 : ℝ) 1
    let f : ℝ → ℝ := id
    IsPUniformlyConvexMetricSpace ℝ 2 2 ∧
      IsGeodesicallyConvex V ∧
      HasLocalUniformLipschitzGradOn V 1 f ∧
      (0 : ℝ) ∈ argminOn V (ofRealFn f) ∧
      (∀ x ∈ V, ∀ y ∈ V, y ≠ x →
        ∃ η ∈ CenteredGeodesic.nontrivialSet y, ∃ t ∈ Ioo (0 : ℝ) 1, η t = x) ∧
      (0 : ℝ) ∉ geodesicInterior V ∧
      (1 : ℝ) ∈ V ∧
      dirDeriv (ofRealFn f) 0 (CenteredGeodesic.ofEndpoint 0 1) ≠ 0 := by
  intro V f
  have hV_cvx : IsGeodesicallyConvex V := by
    rw [isGeodesicallyConvex_iff_uniqueGeodesic]
    intro x hx y hy t ht
    rw [uniqueGeodesic_eq_lineMap x y ht, smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩
  have hV_c1 : IsGeodesicallyC1On V f := by
    rw [isGeodesicallyC1On_iff]
    refine ⟨continuousOn_id, fun x _ y _ _ ↦ ?_⟩
    rw [isGeodesicallyC1Along_iff]
    have hc : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t) * x + t * y) (Icc 0 1) :=
      ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)).contDiffOn
    refine hc.congr fun t ht ↦ ?_
    rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap x y ht]
    simp [f, smul_eq_mul]
  have hV_lip : HasLocalUniformLipschitzGradOn V 1 f := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    refine ⟨one_pos, hV_c1, fun x _ y _ t ht s hs ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [uniqueGeodesic_self x ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self x ⟨hs.1, hs.2.le⟩,
        normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
    · rw [real_id_normDirDeriv_trunc x y hxy ht, real_id_normDirDeriv_trunc x y hxy hs,
        sub_self, abs_zero, one_mul]
      exact dist_nonneg
  have h0_min : (0 : ℝ) ∈ argminOn V (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ hy.1⟩
  have hlit_gi : ∀ x ∈ V, ∀ y ∈ V, y ≠ x →
      ∃ η ∈ CenteredGeodesic.nontrivialSet y, ∃ t ∈ Ioo (0 : ℝ) 1, η t = x := by
    intro x _ y _ hyx
    refine ⟨CenteredGeodesic.ofEndpoint y (y + 2 * (x - y)), ?_, 1 / 2,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    · rw [CenteredGeodesic.mem_nontrivialSet_iff]
      intro htriv
      have h1 := congrArg (fun γ : CenteredGeodesic ℝ y ↦ γ 1) htriv
      rw [(CenteredGeodesic.ofEndpoint y _).apply_one, CenteredGeodesic.endpoint_ofEndpoint,
        (CenteredGeodesic.trivial y).apply_one, CenteredGeodesic.endpoint_trivial] at h1
      exact hyx (by linarith)
    · rw [CenteredGeodesic.ofEndpoint_apply,
        uniqueGeodesic_eq_lineMap y (y + 2 * (x - y)) ⟨by norm_num, by norm_num⟩,
        smul_eq_mul, smul_eq_mul]
      ring
  have h0_not_gi : (0 : ℝ) ∉ geodesicInterior V := by
    rw [geodesicInterior_Icc_real zero_lt_one]
    simp
  have hdir_ne : dirDeriv (ofRealFn f) 0 (CenteredGeodesic.ofEndpoint 0 1) ≠ 0 := by
    rw [(real_id_hasRadialDirDerivAt 0 1).2, sub_zero]
    exact one_ne_zero
  exact ⟨isPUniformlyConvexMetricSpace_real, hV_cvx, hV_lip, h0_min, hlit_gi, h0_not_gi,
    ⟨zero_le_one, le_rfl⟩, hdir_ne⟩

end LiteralGeodesicInteriorCounterexample

end Papers.arxiv_2607_20677
