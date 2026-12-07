module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CutDomain
public import PaperLib.Geometry.Riemannian.WarpedClosedBall
public import Papers.arxiv_2610_24745.StructuralRemarks
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Topology.MetricSpace.ProperSpace

/-!
# Complete Boundaryless Warped-Product Pole Metric on `ℝ^{n+1}`

Constructs the global smooth complete boundaryless Riemannian manifold
`WarpedPoleManifold n = (ℝ^{n+1}, dr² + ψ(r)² g_{S^n})` with `ψ(r) = r / (1 + r²)` from
Remark 1.9 (`\label{rem4}`) of `arXiv:2610.24745v2` via `TauCeti.WithMetric`, proves exact
distance formulas `dist (poleOrigin n) x = ‖warpedPoleVal n x‖` and `ProperSpace`/`CompleteSpace`,
and establishes that every unit radial ray `t ↦ t • u` (`t ≥ 0`) is a minimizing geodesic from the
pole so `cutLocus 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (WarpedPoleManifold n) (poleOrigin n) = ∅`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Smooth even-variable warping factor `φ(s) = (1 + s)⁻¹` on `[0, ∞)` -/

section SmoothPoleFactor

private def poleBump : ContDiffBump (-1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth global extension `ℝ → ℝ` agreeing with `(1 + s)⁻¹` for `s ≥ 0`. -/
def warpedPolePhi (s : ℝ) : ℝ :=
  (1 - poleBump s) * (1 + s)⁻¹

/-- `warpedPolePhi` is `C^∞` on `ℝ`. -/
theorem contDiff_warpedPolePhi : ContDiff ℝ ∞ warpedPolePhi := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hs₀ : s₀ = -1
  · subst hs₀
    have hev : warpedPolePhi =ᶠ[𝓝 (-1 : ℝ)] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
      have hb1 : poleBump s = 1 := poleBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
      simp [warpedPolePhi, hb1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : 1 + s₀ ≠ 0 := fun h ↦ hs₀ (by linarith)
    exact (contDiffAt_const.sub poleBump.contDiff.contDiffAt).mul
      ((contDiffAt_const.add contDiffAt_id).inv hne)

/-- For `s ≥ 0`, `warpedPolePhi s = (1 + s)⁻¹`. -/
theorem warpedPolePhi_eq_of_nonneg {s : ℝ} (hs : 0 ≤ s) : warpedPolePhi s = (1 + s)⁻¹ := by
  have hdist : 1 / 2 ≤ dist s (-1 : ℝ) := by
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith
  simp [warpedPolePhi, poleBump.zero_of_le_dist hdist]

@[simp]
theorem warpedPolePhi_zero : warpedPolePhi 0 = 1 := by
  rw [warpedPolePhi_eq_of_nonneg le_rfl]
  norm_num

theorem warpedPolePhi_pos_of_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 < warpedPolePhi s := by
  rw [warpedPolePhi_eq_of_nonneg hs]
  positivity

theorem warpedPoleProfile_eq_mul_phi (r : ℝ) :
    warpedPoleProfile r = r * warpedPolePhi (r ^ 2) := by
  rw [warpedPolePhi_eq_of_nonneg (sq_nonneg r), warpedPoleProfile_apply, div_eq_mul_inv]

end SmoothPoleFactor

/-! ### 2. Global smooth warped metric on `ℝ^{n+1}` and manifold instances -/

section MetricConstruction

private def warpedPoleAmbientBilin (n : ℕ) (y : ESp n) :
    TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ :=
  let τ : TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ESp n :=
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  let l : TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ := (innerSL ℝ y).comp τ
  (warpedPolePhi (‖y‖ ^ 2) ^ 2) • (riemannianMetricVectorSpace (ESp n)).inner y +
    (warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2)) • (l.smulRight l)

private lemma warpedPoleAmbientBilin_apply (n : ℕ) (y : ESp n)
    (v w : TangentSpace 𝓘(ℝ, ESp n) y) :
    warpedPoleAmbientBilin n y v w =
      warpedPolePhi (‖y‖ ^ 2) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) +
        warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2) *
          inner ℝ y (NormedSpace.fromTangentSpace y v) *
          inner ℝ y (NormedSpace.fromTangentSpace y w) := by
  simp only [warpedPoleAmbientBilin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  change warpedPolePhi (‖y‖ ^ 2) ^ 2 *
      inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) + _ = _
  ring

private lemma contMDiffAt_warpedPoleAmbientBilin (n : ℕ) (y₀ : ESp n) :
    ContMDiffAt 𝓘(ℝ, ESp n)
      (𝓘(ℝ, ESp n).prod 𝓘(ℝ, ESp n →L[ℝ] ESp n →L[ℝ] ℝ)) ∞
      (fun y : ESp n ↦ TotalSpace.mk' (ESp n →L[ℝ] ESp n →L[ℝ] ℝ)
        (E := fun y : ESp n ↦
          TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ)
        y (warpedPoleAmbientBilin n y)) y₀ := by
  rw [contMDiffAt_section_iff y₀]
  have hs : ContDiff ℝ ∞ (fun y : ESp n ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hc1 : ContDiff ℝ ∞ (fun y : ESp n ↦ warpedPolePhi (‖y‖ ^ 2) ^ 2) :=
    (contDiff_warpedPolePhi.comp hs).pow 2
  have hc2 : ContDiff ℝ ∞ (fun y : ESp n ↦ warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2)) :=
    (contDiff_warpedProfileAuxPsi contDiff_warpedPolePhi).comp hs
  let innerBL : ESp n →L[ℝ] ESp n →L[ℝ] ℝ :=
    { toFun := fun v ↦ innerSL ℝ v
      map_add' := fun u v ↦ by ext w; simp
      map_smul' := fun c u ↦ by ext w; simp
      cont := (innerSL ℝ).continuous }
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (ESp n →L[ℝ] ℝ) × (ESp n →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    { add_left := fun _ _ _ ↦ by ext v; simp [add_smul]
      smul_left := fun _ _ _ ↦ by ext v; simp [smul_smul]
      add_right := fun _ _ _ ↦ by ext v; simp [smul_add]
      smul_right := fun a c l ↦ by
        ext v; simp [ContinuousLinearMap.smulRight_apply, smul_comm (c v) a]
      bound := ⟨1, zero_lt_one, fun c l ↦ by
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg l))]
        intro v; rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc |c v| * ‖l‖ ≤ (‖c‖ * ‖v‖) * ‖l‖ :=
            mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg l)
          _ = ‖c‖ * ‖l‖ * ‖v‖ := by ring⟩ }
  have hsmul : ContDiff ℝ ∞ (fun y : ESp n ↦ (innerSL ℝ y).smulRight (innerSL ℝ y)) :=
    hbil.contDiff.comp ((innerSL ℝ (E := ESp n)).contDiff.prodMk
      (innerSL ℝ (E := ESp n)).contDiff)
  have hcd : ContDiff ℝ ∞ (fun y : ESp n ↦
      (warpedPolePhi (‖y‖ ^ 2) ^ 2) • innerBL +
        (warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2)) •
          ((innerSL ℝ y).smulRight (innerSL ℝ y))) :=
    (hc1.smul contDiff_const).add (hc2.smul hsmul)
  refine hcd.contDiffAt.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  ext v w
  rw [Bundle.trivializationAt_bilinearForm_apply (by simp : y ∈ (chartAt (ESp n) y₀).source)]
  have htc : ∀ u : ESp n, tangentCoordChange 𝓘(ℝ, ESp n) y₀ y y u = u := fun _ ↦ by simp
  simp only [htc]
  change warpedPoleAmbientBilin n y
      ((NormedSpace.fromTangentSpace y).symm v) ((NormedSpace.fromTangentSpace y).symm w) = _
  rw [warpedPoleAmbientBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerBL]
  ring

private lemma warpedPole_pos_decomp {n : ℕ} {y u : ESp n} (hy0 : y ≠ 0) :
    warpedPolePhi (‖y‖ ^ 2) ^ 2 * inner ℝ u u +
        warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2) * inner ℝ y u * inner ℝ y u =
      warpedPolePhi (‖y‖ ^ 2) ^ 2 *
          inner ℝ (u - (inner ℝ y u / ‖y‖ ^ 2) • y) (u - (inner ℝ y u / ‖y‖ ^ 2) • y) +
        inner ℝ y u ^ 2 / ‖y‖ ^ 2 := by
  have hny0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  set uPerp : ESp n := u - (inner ℝ y u / ‖y‖ ^ 2) • y
  have hnorm : inner ℝ u u = inner ℝ y u ^ 2 / ‖y‖ ^ 2 + inner ℝ uPerp uPerp := by
    dsimp only [uPerp]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u y, real_inner_self_eq_norm_sq (x := y)]
    field_simp [hny0]; ring
  have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one contDiff_warpedPolePhi warpedPolePhi_zero
    (‖y‖ ^ 2)
  rw [hnorm]; field_simp [hny0]
  linear_combination inner ℝ y u ^ 2 * hpsi

private def warpedPoleBilinSection (n : ℕ) :
    BilinearSection 𝓘(ℝ, ESp n) (ESp n)
      (fun x : ESp n ↦ TangentSpace 𝓘(ℝ, ESp n) x) ℝ ∞ where
  toFun := warpedPoleAmbientBilin n
  contMDiff_toFun x₀ := contMDiffAt_warpedPoleAmbientBilin n x₀

private lemma warpedPoleBilinSection_mem (n : ℕ) :
    warpedPoleBilinSection n ∈
      positiveDefiniteBilinearSections 𝓘(ℝ, ESp n) ∞ (ESp n)
        (fun x : ESp n ↦ TangentSpace 𝓘(ℝ, ESp n) x) := by
  rw [mem_positiveDefiniteBilinearSections]
  refine ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · change warpedPoleAmbientBilin n x v w = warpedPoleAmbientBilin n x w v
    simp only [warpedPoleAmbientBilin_apply, real_inner_comm]; ring
  · let u : ESp n := NormedSpace.fromTangentSpace x v
    have hu : u ≠ 0 := fun h0 ↦
      hv ((NormedSpace.fromTangentSpace x).injective (by simpa [u] using h0))
    have hphi : 0 < warpedPolePhi (‖x‖ ^ 2) := warpedPolePhi_pos_of_nonneg (sq_nonneg _)
    change 0 < warpedPoleAmbientBilin n x v v
    rw [warpedPoleAmbientBilin_apply]
    change 0 < warpedPolePhi (‖x‖ ^ 2) ^ 2 * inner ℝ u u +
      warpedProfileAuxPsi warpedPolePhi (‖x‖ ^ 2) * inner ℝ x u * inner ℝ x u
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        warpedPolePhi_zero, one_pow, one_mul, inner_zero_left, mul_zero, add_zero]
      exact real_inner_self_pos.mpr hu
    · rw [warpedPole_pos_decomp hx0]
      let uPerp : ESp n := u - (inner ℝ x u / ‖x‖ ^ 2) • x
      have hnorm : inner ℝ u u = inner ℝ x u ^ 2 / ‖x‖ ^ 2 + inner ℝ uPerp uPerp := by
        dsimp only [uPerp]
        have hnx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm u x, real_inner_self_eq_norm_sq (x := x)]
        field_simp [hnx0]; ring
      have hc : 0 < min (warpedPolePhi (‖x‖ ^ 2) ^ 2) 1 := lt_min (sq_pos_of_pos hphi) one_pos
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (warpedPolePhi (‖x‖ ^ 2) ^ 2) 1)
        (real_inner_self_nonneg (x := uPerp))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (warpedPolePhi (‖x‖ ^ 2) ^ 2) 1)
        (div_nonneg (sq_nonneg (inner ℝ x u)) (sq_nonneg ‖x‖))
      have hge : min (warpedPolePhi (‖x‖ ^ 2) ^ 2) 1 * inner ℝ u u ≤
          warpedPolePhi (‖x‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp + inner ℝ x u ^ 2 / ‖x‖ ^ 2 := by
        rw [hnorm, mul_add]; linarith [h1, h2]
      linarith [mul_pos hc (real_inner_self_pos.mpr hu)]

/-- The global smooth radially warped Riemannian metric `dr² + ψ(r)² g_{S^n}` on `ℝ^{n+1}` for
`ψ(r) = r / (1 + r²)`, extending smoothly across the pole `0`. -/
def warpedPoleMetric (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ESp n) ∞ (ESp n)
      (fun x : ESp n ↦ TangentSpace 𝓘(ℝ, ESp n) x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (warpedPoleBilinSection n) (warpedPoleBilinSection_mem n)

@[simp]
theorem warpedPoleMetric_inner (n : ℕ) (x : ESp n) (v w : TangentSpace 𝓘(ℝ, ESp n) x) :
    (warpedPoleMetric n).inner x v w =
      warpedPolePhi (‖x‖ ^ 2) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) +
        warpedProfileAuxPsi warpedPolePhi (‖x‖ ^ 2) *
          inner ℝ x (NormedSpace.fromTangentSpace x v) *
          inner ℝ x (NormedSpace.fromTangentSpace x w) := by
  rw [warpedPoleMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  exact warpedPoleAmbientBilin_apply n x v w

/-- The complete smooth boundaryless `(n + 1)`-dimensional warped-product pole manifold
`(ℝ^{n+1}, dr² + (r / (1 + r²))² g_{S^n})`. -/
abbrev WarpedPoleManifold (n : ℕ) :=
  TauCeti.WithMetric (warpedPoleMetric n)

instance instNonemptyWarpedPoleManifold (n : ℕ) : Nonempty (WarpedPoleManifold n) :=
  ⟨WithMetric.toWithMetric (warpedPoleMetric n) 0⟩

instance instConnectedSpaceWarpedPoleManifold (n : ℕ) : ConnectedSpace (WarpedPoleManifold n) :=
  (WithMetric.homeomorph (warpedPoleMetric n)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (warpedPoleMetric n)).symm.continuous

instance instSecondCountableTopologyWarpedPoleManifold (n : ℕ) :
    SecondCountableTopology (WarpedPoleManifold n) :=
  (WithMetric.homeomorph (warpedPoleMetric n)).isInducing.secondCountableTopology

@[instance_reducible]
instance instMetricSpaceWarpedPoleManifold (n : ℕ) : MetricSpace (WarpedPoleManifold n) :=
  let _ : T3Space (WarpedPoleManifold n) :=
    (WithMetric.homeomorph (warpedPoleMetric n)).symm.t3Space
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ESp n) (WarpedPoleManifold n)

instance instIsRiemannianManifoldWarpedPoleManifold (n : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, ESp n) (WarpedPoleManifold n) :=
  ⟨fun _ _ ↦ rfl⟩

end MetricConstruction

/-! ### 3. Coordinates, origin, radial unit vector, and radial rays -/

section CoordinatesAndRays

/-- Canonical ambient Euclidean coordinate
`WarpedPoleManifold n → EuclideanSpace ℝ (Fin (n + 1))`. -/
def warpedPoleVal (n : ℕ) (x : WarpedPoleManifold n) : ESp n :=
  x.ofWithMetric

theorem warpedPoleVal_def (n : ℕ) (x : WarpedPoleManifold n) :
    warpedPoleVal n x = x.ofWithMetric := by
  rfl

@[simp]
theorem warpedPoleVal_toWithMetric (n : ℕ) (x : ESp n) :
    warpedPoleVal n (WithMetric.toWithMetric (warpedPoleMetric n) x) = x := by
  rfl

theorem warpedPoleVal_injective (n : ℕ) : Function.Injective (warpedPoleVal n) :=
  WithMetric.ofWithMetric_injective

@[simp]
theorem warpedPoleVal_inj {n : ℕ} {x y : WarpedPoleManifold n} :
    warpedPoleVal n x = warpedPoleVal n y ↔ x = y :=
  (warpedPoleVal_injective n).eq_iff

/-- The pole `0` of `WarpedPoleManifold n`. -/
def poleOrigin (n : ℕ) : WarpedPoleManifold n :=
  WithMetric.toWithMetric (warpedPoleMetric n) 0

theorem poleOrigin_def (n : ℕ) :
    poleOrigin n = WithMetric.toWithMetric (warpedPoleMetric n) 0 := by
  rfl

@[simp]
theorem warpedPoleVal_poleOrigin (n : ℕ) : warpedPoleVal n (poleOrigin n) = 0 := by
  rfl

@[simp]
theorem warpedPoleVal_eq_zero_iff {n : ℕ} {x : WarpedPoleManifold n} :
    warpedPoleVal n x = 0 ↔ x = poleOrigin n := by
  rw [← warpedPoleVal_poleOrigin n, warpedPoleVal_inj]

instance instNontrivialWarpedPoleManifold (n : ℕ) : Nontrivial (WarpedPoleManifold n) := by
  refine ⟨⟨poleOrigin n, WithMetric.toWithMetric (warpedPoleMetric n) (EuclideanSpace.single 0 1),
    fun h ↦ ?_⟩⟩
  have hv := congrArg (fun p ↦ ‖warpedPoleVal n p‖) h
  simp at hv

/-- Radial Euclidean coordinate `r(x) = ‖warpedPoleVal n x‖` on `WarpedPoleManifold n`. -/
def warpedPoleRadius (n : ℕ) (x : WarpedPoleManifold n) : ℝ :=
  ‖warpedPoleVal n x‖

theorem warpedPoleRadius_def (n : ℕ) (x : WarpedPoleManifold n) :
    warpedPoleRadius n x = ‖warpedPoleVal n x‖ := by
  rfl

@[simp]
theorem warpedPoleRadius_toWithMetric (n : ℕ) (x : ESp n) :
    warpedPoleRadius n (WithMetric.toWithMetric (warpedPoleMetric n) x) = ‖x‖ := by
  rfl

@[simp]
theorem warpedPoleRadius_poleOrigin (n : ℕ) : warpedPoleRadius n (poleOrigin n) = 0 := by
  simp [warpedPoleRadius_def]

@[simp]
theorem warpedPoleRadius_eq_zero_iff {n : ℕ} {x : WarpedPoleManifold n} :
    warpedPoleRadius n x = 0 ↔ x = poleOrigin n := by
  rw [warpedPoleRadius_def, norm_eq_zero, warpedPoleVal_eq_zero_iff]

theorem warpedPoleRadius_nonneg (n : ℕ) (x : WarpedPoleManifold n) : 0 ≤ warpedPoleRadius n x :=
  norm_nonneg _

theorem warpedPoleRadius_pos_of_ne_zero {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) : 0 < warpedPoleRadius n x :=
  norm_pos_iff.mpr (mt warpedPoleVal_eq_zero_iff.mp hx)

/-- Radial ray `t ↦ toWithMetric (t • u)` in `WarpedPoleManifold n`. -/
def warpedPoleRay (n : ℕ) (u : ESp n) (t : ℝ) : WarpedPoleManifold n :=
  WithMetric.toWithMetric (warpedPoleMetric n) (t • u)

theorem warpedPoleRay_def (n : ℕ) (u : ESp n) (t : ℝ) :
    warpedPoleRay n u t = WithMetric.toWithMetric (warpedPoleMetric n) (t • u) := by
  rfl

@[simp]
theorem warpedPoleVal_warpedPoleRay (n : ℕ) (u : ESp n) (t : ℝ) :
    warpedPoleVal n (warpedPoleRay n u t) = t • u := by
  rfl

@[simp]
theorem warpedPoleRay_zero (n : ℕ) (u : ESp n) : warpedPoleRay n u 0 = poleOrigin n := by
  simp [warpedPoleRay_def, poleOrigin_def]

theorem contMDiff_warpedPoleVal (n : ℕ) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) k (warpedPoleVal n) :=
  WithMetric.contMDiff_ofWithMetric

theorem contMDiff_warpedPoleRay (n : ℕ) (u : ESp n) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ESp n) k (warpedPoleRay n u) :=
  WithMetric.contMDiff_toWithMetric.comp
    ((contDiff_id.smul contDiff_const).contMDiff)

theorem isInvertible_mfderiv_warpedPoleVal (n : ℕ) (x : WarpedPoleManifold n) :
    (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x).IsInvertible := by
  change (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) WithMetric.ofWithMetric x).IsInvertible
  rw [WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

theorem injective_mvfderiv_warpedPoleVal (n : ℕ) (x : WarpedPoleManifold n) :
    Function.Injective (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_warpedPoleVal n x
  intro v w hvw
  have hm : mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x v =
      mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x w :=
    (NormedSpace.fromTangentSpace (warpedPoleVal n x)).injective hvw
  exact e.injective ((congrArg (· v) he).trans (hm.trans (congrArg (· w) he).symm))

/-- Explicit inner-product formula on `WarpedPoleManifold n` in terms of `warpedPoleVal`. -/
theorem inner_warpedPole_eq (n : ℕ) (x : WarpedPoleManifold n)
    (v w : TangentSpace 𝓘(ℝ, ESp n) x) :
    inner ℝ v w =
      warpedPolePhi (‖warpedPoleVal n x‖ ^ 2) ^ 2 *
          inner ℝ (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x v)
            (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x w) +
        warpedProfileAuxPsi warpedPolePhi (‖warpedPoleVal n x‖ ^ 2) *
          inner ℝ (warpedPoleVal n x) (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x v) *
          inner ℝ (warpedPoleVal n x) (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x w) := by
  rw [WithMetric.inner_def, warpedPoleMetric_inner]
  have hcomp : ∀ u : TangentSpace 𝓘(ℝ, ESp n) x,
      mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x u =
        NormedSpace.fromTangentSpace x.ofWithMetric
          (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) WithMetric.ofWithMetric x u) := fun u ↦ by
    rfl
  rw [hcomp v, hcomp w, warpedPoleVal_def]

theorem mvfderiv_warpedPoleVal_curveVelocity_warpedPoleRay (n : ℕ) (u : ESp n) (t : ℝ) :
    mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (warpedPoleRay n u t)
        (curveVelocity 𝓘(ℝ, ESp n) (warpedPoleRay n u) t) = u := by
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ESp n) (warpedPoleRay n u) t :=
    (contMDiff_warpedPoleRay n u (k := 1)).mdifferentiable one_ne_zero t
  have hval : MDifferentiableAt 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n)
      (warpedPoleRay n u t) :=
    (contMDiff_warpedPoleVal n (k := 1)).mdifferentiable one_ne_zero _
  have hcomp_eq : warpedPoleVal n ∘ warpedPoleRay n u = fun τ : ℝ ↦ τ • u :=
    funext (warpedPoleVal_warpedPoleRay n u)
  rw [curveVelocity_apply]
  refine (mvfderiv_comp_apply t hval hmd 1).symm.trans ?_
  rw [hcomp_eq, mvfderiv_eq_fderiv_apply]
  change fderiv ℝ (fun τ : ℝ ↦ τ • u) t (1 : ℝ) = u
  rw [fderiv_apply_one_eq_deriv]
  have hline : HasDerivAt (fun τ : ℝ ↦ τ • u) ((1 : ℝ) • u) t := (hasDerivAt_id' t).smul_const u
  rw [one_smul] at hline
  exact hline.deriv

/-- Every unit radial ray `t ↦ t • u` (`‖u‖ = 1`) has unit Riemannian speed for all `t : ℝ`. -/
theorem norm_curveVelocity_warpedPoleRay {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖curveVelocity 𝓘(ℝ, ESp n) (warpedPoleRay n u) t‖ = 1 := by
  have hsq : ‖curveVelocity 𝓘(ℝ, ESp n) (warpedPoleRay n u) t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_warpedPole_eq,
      mvfderiv_warpedPoleVal_curveVelocity_warpedPoleRay, warpedPoleVal_warpedPoleRay]
    have hu1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hnorm : ‖t • u‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    have hyt : inner ℝ (t • u) u = t := by
      rw [real_inner_smul_left, hu1, mul_one]
    rw [hu1, hnorm, hyt]
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one contDiff_warpedPolePhi warpedPolePhi_zero
      (t ^ 2)
    linear_combination hpsi
  nlinarith [norm_nonneg (curveVelocity 𝓘(ℝ, ESp n) (warpedPoleRay n u) t)]

/-- Outward radial unit vector field `∂_r` on `WarpedPoleManifold n` (`0` at `poleOrigin n`). -/
def warpedPoleRadialUnit (n : ℕ) (x : WarpedPoleManifold n) :
    TangentSpace 𝓘(ℝ, ESp n) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm
    (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x)

theorem warpedPoleRadialUnit_def (n : ℕ) (x : WarpedPoleManifold n) :
    warpedPoleRadialUnit n x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm
        (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x) := by
  rfl

theorem mvfderiv_warpedPoleVal_warpedPoleRadialUnit (n : ℕ) (x : WarpedPoleManifold n) :
    mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x (warpedPoleRadialUnit n x) =
      ‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x := by
  change NormedSpace.fromTangentSpace x.ofWithMetric
      (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) WithMetric.ofWithMetric x (warpedPoleRadialUnit n x)) = _
  rw [WithMetric.mfderiv_ofWithMetric_apply, warpedPoleRadialUnit_def,
    ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem norm_warpedPoleRadialUnit {n : ℕ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n) :
    ‖warpedPoleRadialUnit n x‖ = 1 := by
  have hxval : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx
  have hxnorm : ‖warpedPoleVal n x‖ ≠ 0 := norm_ne_zero_iff.mpr hxval
  have hsq : ‖warpedPoleRadialUnit n x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_warpedPole_eq,
      mvfderiv_warpedPoleVal_warpedPoleRadialUnit]
    have h1 : inner ℝ (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x)
        (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x) = 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hxnorm]
    have h2 : inner ℝ (warpedPoleVal n x)
        (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x) = ‖warpedPoleVal n x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hxnorm]
    rw [h1, h2]
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one contDiff_warpedPolePhi warpedPolePhi_zero
      (‖warpedPoleVal n x‖ ^ 2)
    linear_combination hpsi
  nlinarith [norm_nonneg (warpedPoleRadialUnit n x)]

end CoordinatesAndRays

/-! ### 4. Radial distance, properness, and completeness -/

section DistanceAndCompleteness

/-- Upper distance bound along any unit radial ray `warpedPoleRay n u`. -/
theorem dist_warpedPoleRay_le {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1) (s t : ℝ) :
    dist (warpedPoleRay n u s) (warpedPoleRay n u t) ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ESp n) 1 (warpedPoleRay n u) (Icc s t) :=
    (contMDiff_warpedPoleRay n u (k := 1)).contMDiffOn
  have hlen : pathELength 𝓘(ℝ, ESp n) (warpedPoleRay n u) s t = ENNReal.ofReal (t - s) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    change ∫⁻ τ in Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ESp n) (warpedPoleRay n u) τ (1 : ℝ)‖ₑ =
      ENNReal.ofReal (t - s)
    have hcongr : EqOn
        (fun τ : ℝ ↦ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ESp n) (warpedPoleRay n u) τ (1 : ℝ)‖ₑ)
        (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (Icc s t) := fun τ _ ↦ by
      dsimp only
      rw [← Manifold.curveVelocity_apply, ← ofReal_norm, norm_curveVelocity_warpedPoleRay hu τ,
        ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const, Real.volume_Icc,
      one_mul]
  have hle := IsRiemannianManifold.dist_le_toReal_pathELength 𝓘(ℝ, ESp n) hγ rfl rfl hst
    (hlen ▸ ENNReal.ofReal_ne_top)
  rw [hlen, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hle
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact hle

private lemma abs_inner_div_sqrt_add_sq_le_norm {n : ℕ} (z : WarpedPoleManifold n)
    (v : TangentSpace 𝓘(ℝ, ESp n) z) {ε : ℝ} (hε : 0 < ε) :
    |inner ℝ z.ofWithMetric (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) z v) /
        Real.sqrt (‖warpedPoleVal n z‖ ^ 2 + ε ^ 2)| ≤ ‖v‖ := by
  let y := warpedPoleVal n z
  let u := mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) z v
  have hden_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : (inner ℝ y u / Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := v), inner_warpedPole_eq]
    change (inner ℝ y u / Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) ^ 2 ≤
      warpedPolePhi (‖y‖ ^ 2) ^ 2 * inner ℝ u u +
        warpedProfileAuxPsi warpedPolePhi (‖y‖ ^ 2) * inner ℝ y u * inner ℝ y u
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp only [hy0, inner_zero_left, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, norm_zero, warpedPolePhi_zero, one_pow, one_mul, mul_zero, add_zero]
      exact real_inner_self_nonneg
    · rw [warpedPole_pos_decomp hy0]
      let uPerp : ESp n := u - (inner ℝ y u / ‖y‖ ^ 2) • y
      have hterm1 : 0 ≤ warpedPolePhi (‖y‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp :=
        mul_nonneg (sq_nonneg _) real_inner_self_nonneg
      have hdiv : (inner ℝ y u / Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) ^ 2 ≤
          inner ℝ y u ^ 2 / ‖y‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hy0))
          (by linarith [sq_pos_of_pos hε])
      linarith
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg v), sq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Radial projection is `1`-Lipschitz: `|‖warpedPoleVal n x‖ - ‖warpedPoleVal n y‖| ≤ dist x y`. -/
theorem abs_norm_sub_le_dist_warpedPole {n : ℕ} (x y : WarpedPoleManifold n) :
    |‖warpedPoleVal n x‖ - ‖warpedPoleVal n y‖| ≤ dist x y := by
  have hsub_eps : ∀ a b : WarpedPoleManifold n, ∀ ε : ℝ, 0 < ε →
      ‖warpedPoleVal n b‖ - ‖warpedPoleVal n a‖ ≤ dist a b + ε := by
    intro a b ε hε
    let f : WarpedPoleManifold n → ℝ := fun z ↦ Real.sqrt (‖warpedPoleVal n z‖ ^ 2 + ε ^ 2)
    have hf_cd : ContMDiff 𝓘(ℝ, ESp n) 𝓘(ℝ) ∞ f := by
      intro z
      have hsq : ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) ∞
          (fun w : WarpedPoleManifold n ↦ ‖warpedPoleVal n w‖ ^ 2 + ε ^ 2) z :=
        (((contDiff_norm_sq ℝ).contDiffAt.comp _ contDiffAt_id).contMDiffAt.comp z
          ((contMDiff_warpedPoleVal n) z)).add contMDiffAt_const
      exact (Real.contDiffAt_sqrt (by positivity : ‖warpedPoleVal n z‖ ^ 2 + ε ^ 2 ≠ 0)
        ).contMDiffAt.comp z hsq
    have hed : ‖f b - f a‖ₑ ≤ riemannianEDist 𝓘(ℝ, ESp n) a b := by
      refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
      have hφ : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) :=
        (((hf_cd.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contMDiffOn (s := univ)).comp hγ
          (mapsTo_univ _ _)).contDiffOn
      have hlen := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hφ zero_le_one
      rw [Function.comp_apply, Function.comp_apply, hγ0, hγ1] at hlen
      refine hlen.trans ?_
      rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
      change ∫⁻ (x : ℝ) in Ioo 0 1, ‖deriv (f ∘ γ) x‖ₑ ≤
        ∫⁻ t in Ioo 0 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ESp n) γ t (1 : ℝ)‖ₑ
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have ht_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγ_at : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ESp n) γ t :=
        ((hγ t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
          ht_nhds
      have hval_at : MDifferentiableAt 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) (γ t) :=
        (contMDiff_warpedPoleVal n (k := 1)).mdifferentiable one_ne_zero _
      have hcomp_val : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ESp n) (warpedPoleVal n ∘ γ) t :=
        hval_at.comp t hγ_at
      have hinner_d : HasFDerivAt
          (fun w : ESp n ↦ Real.sqrt (‖w‖ ^ 2 + ε ^ 2))
          ((1 / (2 * Real.sqrt (‖warpedPoleVal n (γ t)‖ ^ 2 + ε ^ 2))) •
            (2 • innerSL ℝ (warpedPoleVal n (γ t)))) (warpedPoleVal n (γ t)) :=
        (Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt _
          ((hasStrictFDerivAt_norm_sq (warpedPoleVal n (γ t))).hasFDerivAt.add_const (ε ^ 2))
      have hf_at : HasDerivAt (f ∘ γ)
          (inner ℝ (warpedPoleVal n (γ t))
            (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (γ t) (curveVelocity 𝓘(ℝ, ESp n) γ t)) /
            Real.sqrt (‖warpedPoleVal n (γ t)‖ ^ 2 + ε ^ 2)) t := by
        have hcomp_mv : deriv (warpedPoleVal n ∘ γ) t =
            mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (γ t) (curveVelocity 𝓘(ℝ, ESp n) γ t) := by
          rw [← curveVelocity_eq_deriv, curveVelocity_apply, curveVelocity_apply]
          exact mvfderiv_comp_apply t hval_at hγ_at (1 : ℝ)
        have hd_g : HasDerivAt (warpedPoleVal n ∘ γ)
            (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (γ t) (curveVelocity 𝓘(ℝ, ESp n) γ t)) t :=
          hcomp_mv ▸ (mdifferentiableAt_iff_differentiableAt.mp hcomp_val).hasFDerivAt.hasDerivAt
        have hch := hinner_d.comp_hasDerivAt t hd_g
        refine hch.congr_deriv ?_
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
        have hden : Real.sqrt (‖warpedPoleVal n (γ t)‖ ^ 2 + ε ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hden]
      rw [hf_at.deriv, ← Manifold.curveVelocity_apply, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (abs_inner_div_sqrt_add_sq_le_norm (γ t) (curveVelocity 𝓘(ℝ, ESp n) γ t) hε)
    have hdiff_le : f b - f a ≤ dist a b := by
      calc f b - f a ≤ |f b - f a| := le_abs_self _
        _ = (‖f b - f a‖ₑ).toReal := by
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
        _ ≤ (riemannianEDist 𝓘(ℝ, ESp n) a b).toReal :=
            ENNReal.toReal_mono (TauCeti.Manifold.riemannianEDist_ne_top _ a b) hed
        _ = dist a b := (IsRiemannianManifold.dist_eq_toReal_riemannianEDist _ a b).symm
    have hb_le : ‖warpedPoleVal n b‖ ≤ f b := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have ha_le : f a ≤ ‖warpedPoleVal n a‖ + ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg (warpedPoleVal n a)]
    linarith
  have h1 : ‖warpedPoleVal n y‖ - ‖warpedPoleVal n x‖ ≤ dist x y :=
    le_of_forall_pos_le_add fun ε hε ↦ hsub_eps x y ε hε
  have h2 : ‖warpedPoleVal n x‖ - ‖warpedPoleVal n y‖ ≤ dist x y := by
    rw [dist_comm]
    exact le_of_forall_pos_le_add fun ε hε ↦ hsub_eps y x ε hε
  exact abs_le.mpr ⟨by linarith, h2⟩

instance instProperSpaceWarpedPoleManifold (n : ℕ) : ProperSpace (WarpedPoleManifold n) := by
  let h := WithMetric.homeomorph (warpedPoleMetric n)
  let K : ℕ → Set (WarpedPoleManifold n) := fun m ↦ h ⁻¹' Metric.closedBall (0 : ESp n) m
  refine TauCeti.properSpace_of_isCompact_of_tendsto_dist (p := poleOrigin n) (K := K)
    (fun m ↦ h.isCompact_preimage.mpr (isCompact_closedBall 0 (m : ℝ))) fun q hq ↦ ?_
  refine Filter.tendsto_atTop_mono (fun m ↦ ?_) tendsto_natCast_atTop_atTop
  have hnot : ¬ (‖warpedPoleVal n (q m)‖ ≤ (m : ℝ)) := by
    intro hle
    exact hq m (by
      simpa [K, h, Metric.mem_closedBall, dist_zero_right, warpedPoleVal_def] using hle)
  have hbd := abs_norm_sub_le_dist_warpedPole (poleOrigin n) (q m)
  rw [warpedPoleVal_poleOrigin, norm_zero, zero_sub, abs_neg,
    abs_of_nonneg (norm_nonneg _)] at hbd
  linarith [not_le.mp hnot]

instance instCompleteSpaceWarpedPoleManifold (n : ℕ) : CompleteSpace (WarpedPoleManifold n) :=
  complete_of_proper

@[simp]
theorem dist_poleOrigin_eq_norm (n : ℕ) (x : WarpedPoleManifold n) :
    dist (poleOrigin n) x = ‖warpedPoleVal n x‖ := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne x (poleOrigin n) with rfl | hx
    · simp
    · have hxval : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx
      have hr : 0 < ‖warpedPoleVal n x‖ := norm_pos_iff.mpr hxval
      let u : ESp n := ‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
      have hray : warpedPoleRay n u ‖warpedPoleVal n x‖ = x := by
        apply warpedPoleVal_injective n
        rw [warpedPoleVal_warpedPoleRay]
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hle := dist_warpedPoleRay_le hu 0 ‖warpedPoleVal n x‖
      rw [warpedPoleRay_zero, hray, zero_sub, abs_neg, abs_of_nonneg hr.le] at hle
      exact hle
  · have hbd := abs_norm_sub_le_dist_warpedPole (poleOrigin n) x
    rwa [warpedPoleVal_poleOrigin, norm_zero, zero_sub, abs_neg,
      abs_of_nonneg (norm_nonneg _)] at hbd

theorem dist_poleOrigin_eq_radius (n : ℕ) (x : WarpedPoleManifold n) :
    dist (poleOrigin n) x = warpedPoleRadius n x :=
  dist_poleOrigin_eq_norm n x

/-- Every unit radial ray `t ↦ t • u` (`t ≥ 0`) is minimizing between any two of its points. -/
theorem dist_warpedPoleRay_eq_abs {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (warpedPoleRay n u s) (warpedPoleRay n u t) = |s - t| := by
  refine le_antisymm (dist_warpedPoleRay_le hu s t) ?_
  have hbd := abs_norm_sub_le_dist_warpedPole (warpedPoleRay n u s) (warpedPoleRay n u t)
  rwa [warpedPoleVal_warpedPoleRay, warpedPoleVal_warpedPoleRay, norm_smul, norm_smul, hu, mul_one,
    mul_one, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at hbd

end DistanceAndCompleteness

/-! ### 5. Radial geodesics from the pole and empty cut locus -/

section GeodesicsAndEmptyCutLocus

private lemma trivializationAt_poleOrigin_baseSet (n : ℕ) :
    (trivializationAt (ESp n) (TangentSpace 𝓘(ℝ, ESp n)) (poleOrigin n)).baseSet = univ := by
  rw [TangentBundle.trivializationAt_baseSet, WithMetric.chartAt_eq]
  ext x
  simp

private lemma extChartAt_poleOrigin_apply (n : ℕ) (x : WarpedPoleManifold n) :
    extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) x = warpedPoleVal n x := by
  rw [WithMetric.extChartAt_apply]
  rfl

/-- Unit tangent vector at `poleOrigin n` in Euclidean direction `u`. -/
def poleOriginTangent (n : ℕ) (u : ESp n) :
    TangentSpace 𝓘(ℝ, ESp n) (poleOrigin n) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ESp n)).symm u

theorem poleOriginTangent_def (n : ℕ) (u : ESp n) :
    poleOriginTangent n u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ESp n)).symm u := by
  rfl

theorem mvfderiv_warpedPoleVal_poleOriginTangent (n : ℕ) (u : ESp n) :
    mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (poleOrigin n) (poleOriginTangent n u) = u := by
  change NormedSpace.fromTangentSpace (0 : ESp n)
      (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) WithMetric.ofWithMetric (poleOrigin n)
        (poleOriginTangent n u)) = u
  rw [WithMetric.mfderiv_ofWithMetric_apply, poleOriginTangent_def,
    ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem norm_poleOriginTangent {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1) :
    ‖poleOriginTangent n u‖ = 1 := by
  have hsq : ‖poleOriginTangent n u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_warpedPole_eq, mvfderiv_warpedPoleVal_poleOriginTangent,
      warpedPoleVal_poleOrigin]
    simp [hu]
  nlinarith [norm_nonneg (poleOriginTangent n u)]

/-- Every unit radial ray `t ↦ warpedPoleRay n u t` (`t ≥ 0`) is a geodesic from `poleOrigin n`. -/
theorem isGeodesicCurveOnFrom_warpedPoleRay_Ici {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1) :
    IsGeodesicCurveOnFrom 𝓘(ℝ, ESp n) (warpedPoleRay n u) (Ici 0) (poleOrigin n)
      (poleOriginTangent n u) := by
  let _ : IsManifold 𝓘(ℝ, ESp n) 2 (WarpedPoleManifold n) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsManifold 𝓘(ℝ, ESp n) (1 + 1) (WarpedPoleManifold n) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (show (1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ESp n) 1 (ESp n)
      (fun x : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let γ : ℝ → WarpedPoleManifold n := warpedPoleRay n u
  let cov := leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)
  let e := trivializationAt (ESp n) (TangentSpace 𝓘(ℝ, ESp n)) (poleOrigin n)
  have he_univ : e.baseSet = univ := trivializationAt_poleOrigin_baseSet n
  have hchart_γ : (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ γ) = fun τ : ℝ ↦ τ • u := funext
    fun τ ↦ by rw [Function.comp_apply, extChartAt_poleOrigin_apply, warpedPoleVal_warpedPoleRay]
  let Γ := TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (ESp n))
    (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hΓ_pos : ∀ t : ℝ, 0 < t → Γ (γ t) u u = 0 := by
    intro t ht
    let η : ℝ → WarpedPoleManifold n := fun τ ↦ γ (t + τ)
    have hη_dist : ∀ σ ∈ Icc (-(t / 2)) (t / 2), ∀ τ ∈ Icc (-(t / 2)) (t / 2),
        dist (η σ) (η τ) = |σ - τ| := fun σ hσ τ hτ ↦ by
      dsimp only [η]
      rw [dist_warpedPoleRay_eq_abs hu (by linarith [hσ.1]) (by linarith [hτ.1])]
      ring_nf
    obtain ⟨v, _, hev⟩ :=
      TauCeti.Manifold.exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs
        (I := 𝓘(ℝ, ESp n)) (half_pos ht) hη_dist
    let δ : ℝ → WarpedPoleManifold n := maximalGeodesic 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (η 0) v
    have hevδ : η =ᶠ[𝓝 0] δ := by
      filter_upwards [hev] with τ hτ
      exact hτ.trans (TauCeti.Manifold.riemannianExp_smul (I := 𝓘(ℝ, ESp n)) (η 0) v τ)
    have hgeod_univ : geodesicInterval 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (η 0) v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
    have hacc_δ : acceleration cov δ 0 = 0 :=
      TauCeti.Manifold.acceleration_maximalGeodesic_eq_zero
        (I := 𝓘(ℝ, ESp n)) (hgeod_univ ▸ mem_univ 0)
    have hδ_c2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ESp n) 2 δ univ := by
      refine ContMDiffOn.mono (by
        have hgeo : IsGeodesicCurveOnFrom 𝓘(ℝ, ESp n) δ univ (η 0) v := by
          rw [← hgeod_univ]
          exact isGeodesicCurveOnFrom_maximalGeodesic (η 0) v
        exact hgeo.isGeodesicCurveOn.contMDiffOn) (Subset.rfl)
    have hη_cd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ESp n) 2 η :=
      (contMDiff_warpedPoleRay n u (k := 2)).comp (contDiff_const.add contDiff_id).contMDiff
    have hchart_eq : (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η) =ᶠ[𝓝 0]
        (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ δ) := by
      filter_upwards [hevδ] with τ hτ
      exact congrArg (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n)) hτ
    have hη0_δ0 : η 0 = δ 0 := hevδ.eq_of_nhds
    have hη_d1 : deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η) 0 =
        deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ δ) 0 := hchart_eq.deriv_eq
    have hη_d2 : deriv (deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η)) 0 =
        deriv (deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ δ)) 0 :=
      (hchart_eq.deriv).deriv_eq
    have hacc_η : acceleration cov η 0 = 0 := by
      rw [← accelerationWithin_univ,
        CovariantDerivative.accelerationWithin_eq_symmL cov η uniqueDiffOn_univ
          hη_cd.contMDiffOn (mem_univ 0) (he_univ ▸ mem_univ _)]
      rw [← accelerationWithin_univ,
        CovariantDerivative.accelerationWithin_eq_symmL cov δ uniqueDiffOn_univ
          hδ_c2 (mem_univ 0) (he_univ ▸ mem_univ _)] at hacc_δ
      simp only [derivWithin_univ] at hacc_δ ⊢
      rw [← hη0_δ0, ← hη_d1, ← hη_d2] at hacc_δ
      exact hacc_δ
    have hchart_η : (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η) = fun τ : ℝ ↦ (t + τ) • u :=
      funext fun τ ↦ by
        rw [Function.comp_apply, extChartAt_poleOrigin_apply]
        dsimp only [η]
        rw [warpedPoleVal_warpedPoleRay]
    have hd1_η : deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η) 0 = u := by
      rw [hchart_η]
      have hd : HasDerivAt (fun τ : ℝ ↦ (t + τ) • u) u 0 := by
        simpa using ((hasDerivAt_const 0 t).add (hasDerivAt_id 0)).smul_const u
      exact hd.deriv
    have hd2_η : deriv (deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η)) 0 = 0 := by
      have hfun : deriv (extChartAt 𝓘(ℝ, ESp n) (poleOrigin n) ∘ η) = fun _ : ℝ ↦ u := by
        rw [hchart_η]
        funext τ
        have hd : HasDerivAt (fun s : ℝ ↦ (t + s) • u) u τ := by
          simpa using ((hasDerivAt_const τ t).add (hasDerivAt_id τ)).smul_const u
        exact hd.deriv
      rw [hfun, deriv_const]
    rw [← accelerationWithin_univ,
      CovariantDerivative.accelerationWithin_eq_symmL cov η uniqueDiffOn_univ
        hη_cd.contMDiffOn (mem_univ 0) (he_univ ▸ mem_univ _)] at hacc_η
    simp only [derivWithin_univ] at hacc_η
    rw [hd1_η, hd2_η, zero_add] at hacc_η
    have hlin := congrArg (e.continuousLinearMapAt ℝ (η 0)) hacc_η
    rw [e.continuousLinearMapAt_symmL (R := ℝ) (he_univ ▸ mem_univ _), map_zero] at hlin
    simpa [η, Γ] using hlin
  have hΓ_cont : Continuous (fun y : WarpedPoleManifold n ↦ Γ y u u) := by
    have hcd := CovariantDerivative.contMDiffOn_christoffelMap_leviCivitaConnection
      (I := 𝓘(ℝ, ESp n)) (M := WarpedPoleManifold n) (e := e) (n := (0 : ℕ∞ω))
      (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω))
      (Module.finBasis ℝ (ESp n)) (by simp) (by simp)
    rw [continuous_iff_continuousAt]
    intro y
    have hcont_at : ContinuousAt Γ y :=
      (hcd.contMDiffAt (e.open_baseSet.mem_nhds (he_univ ▸ mem_univ y))).continuousAt
    exact (ContinuousLinearMap.apply ℝ (ESp n) u).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (ESp n →L[ℝ] ESp n) u).continuous.continuousAt.comp hcont_at)
  have hΓ_zero : Γ (γ 0) u u = 0 := by
    have htend : Tendsto (fun t : ℝ ↦ Γ (γ t) u u) (𝓝[>] (0 : ℝ)) (𝓝 (Γ (γ 0) u u)) :=
      (hΓ_cont.continuousAt.tendsto.comp
        ((contMDiff_warpedPoleRay n u (k := 1)).continuous.continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    have hev0 : (fun t : ℝ ↦ Γ (γ t) u u) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ESp n) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hΓ_pos t (mem_Ioi.mp ht)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev0.symm)
  have hΓ_Ici : ∀ t ∈ Ici (0 : ℝ), Γ (γ t) u u = 0 := fun t ht ↦ by
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | hpos
    · exact hΓ_zero
    · exact hΓ_pos t hpos
  have hγ_cd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ESp n) 2 γ (Ici 0) :=
    (contMDiff_warpedPoleRay n u (k := 2)).contMDiffOn
  have hgeo_on : IsGeodesicCurveOn 𝓘(ℝ, ESp n) γ (Ici 0) := by
    refine ⟨uniqueDiffOn_Ici 0, hγ_cd, fun t ht ↦ ?_⟩
    rw [CovariantDerivative.accelerationWithin_eq_symmL cov γ (uniqueDiffOn_Ici 0) hγ_cd ht
      (he_univ ▸ mem_univ _), hchart_γ]
    have hd1 : ∀ s ∈ Ici (0 : ℝ), derivWithin (fun τ : ℝ ↦ τ • u) (Ici 0) s = u := fun s hs ↦ by
      have hd : HasDerivWithinAt (fun τ : ℝ ↦ τ • u) u (Ici 0) s := by
        simpa using ((hasDerivAt_id s).smul_const u).hasDerivWithinAt
      exact hd.derivWithin ((uniqueDiffOn_Ici 0) s hs)
    have hd2 : derivWithin (derivWithin (fun τ : ℝ ↦ τ • u) (Ici 0)) (Ici 0) t = 0 := by
      have hev : derivWithin (fun τ : ℝ ↦ τ • u) (Ici 0) =ᶠ[𝓝[Ici 0] t] fun _ ↦ u := by
        filter_upwards [self_mem_nhdsWithin] with s hs using hd1 s hs
      rw [hev.derivWithin_eq (hd1 t ht)]
      exact (hasDerivWithinAt_const t (Ici 0) u).derivWithin ((uniqueDiffOn_Ici 0) t ht)
    rw [hd1 t ht, hd2, zero_add]
    exact (congrArg (e.symmL ℝ (γ t)) (hΓ_Ici t ht)).trans (map_zero _)
  refine ⟨hgeo_on, mem_Ici.mpr le_rfl, ?_⟩
  have hvel : curveVelocityWithin 𝓘(ℝ, ESp n) γ (Ici 0) 0 = curveVelocity 𝓘(ℝ, ESp n) γ 0 := by
    have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ESp n) γ 0 :=
      (contMDiff_warpedPoleRay n u (k := 1)).mdifferentiable one_ne_zero 0
    rw [curveVelocityWithin_apply, curveVelocity_apply,
      hd.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
        (uniqueDiffWithinAt_Ici (0 : ℝ)).uniqueMDiffWithinAt,
      hd.hasMFDerivAt.mfderiv]
  rw [hvel]
  refine TotalSpace.ext (warpedPoleRay_zero n u) ?_
  have hmv := mvfderiv_warpedPoleVal_curveVelocity_warpedPoleRay n u 0
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ 0).ofWithMetric
      (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) WithMetric.ofWithMetric (γ 0)
        (curveVelocity 𝓘(ℝ, ESp n) γ 0)) = u at hmv
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hmv
  exact heq_of_eq (hmv.trans rfl)

theorem riemannianExp_smul_warpedPoleRay {n : ℕ} {u : ESp n} (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    riemannianExp 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (poleOrigin n)
        (r • poleOriginTangent n u) =
      warpedPoleRay n u r := by
  let v₀ : TangentSpace 𝓘(ℝ, ESp n) (poleOrigin n) := poleOriginTangent n u
  have hgeod := isGeodesicCurveOnFrom_warpedPoleRay_Ici (n := n) hu
  have hsub : Ici (0 : ℝ) ⊆
      geodesicInterval 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (poleOrigin n) v₀ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
    exact subset_univ _
  have heq := hgeod.eqOn_maximalGeodesic_of_subset isPreconnected_Ici hsub (mem_Ici.mpr hr)
  rw [TauCeti.Manifold.riemannianExp_smul]
  exact heq

/-- The pole `0` of `WarpedPoleManifold n` has empty cut locus:
`cutLocus ... (poleOrigin n) = ∅`. -/
theorem cutLocus_warpedPole_eq_empty (n : ℕ) :
    cutLocus 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (poleOrigin n) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  apply hx
  rcases eq_or_ne x (poleOrigin n) with rfl | hx_ne
  · exact ⟨0, zero_mem_cutDomain (poleOrigin n), riemannianExp_zero _⟩
  · have hxval : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx_ne
    set r : ℝ := ‖warpedPoleVal n x‖
    have hr : 0 < r := norm_pos_iff.mpr hxval
    let u : ESp n := r⁻¹ • warpedPoleVal n x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    let v₀ : TangentSpace 𝓘(ℝ, ESp n) (poleOrigin n) := poleOriginTangent n u
    have hv₀_norm : ‖v₀‖ = 1 := norm_poleOriginTangent hu
    have hnorm_rv : ‖r • v₀‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hv₀_norm, mul_one]
    have hdir : ‖r • v₀‖⁻¹ • (r • v₀) = v₀ := by
      rw [hnorm_rv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hmin : dist (poleOrigin n)
        (riemannianExp 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (poleOrigin n) ((r + 1) • v₀)) =
        r + 1 := by
      rw [riemannianExp_smul_warpedPoleRay hu (by linarith),
        dist_poleOrigin_eq_norm, warpedPoleVal_warpedPoleRay, norm_smul,
        Real.norm_of_nonneg (by linarith), hu, mul_one]
    have hcut : ENNReal.ofReal ‖r • v₀‖ <
        cutTime 𝓘(ℝ, ESp n) (WarpedPoleManifold n) (poleOrigin n) (‖r • v₀‖⁻¹ • (r • v₀)) := by
      rw [hdir, hnorm_rv]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_one r)).trans_le
        (le_cutTime_of_dist_eq (by linarith) hmin)
    refine ⟨r • v₀, Or.inr hcut, ?_⟩
    rw [riemannianExp_smul_warpedPoleRay hu hr.le]
    apply warpedPoleVal_injective n
    rw [warpedPoleVal_warpedPoleRay]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

end GeodesicsAndEmptyCutLocus

end Papers.arxiv_2610_24745

end
