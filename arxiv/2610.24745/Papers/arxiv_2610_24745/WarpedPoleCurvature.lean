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

public import PaperLib.Geometry.Riemannian.WarpedIntervalSphere
public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.MainTheoremPoly
public import Papers.arxiv_2610_24745.WarpedPoleManifold
public import Papers.arxiv_2610_24745.WarpedPoleMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2610_24745.EuclideanWitnesses
import Papers.arxiv_2610_24745.SectionalCorollaries
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vertical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Bounds and Theorem 1.4 / Corollary 1.5 Admissibility for Remark 1.9

Formalizes the sectional curvature, Ricci curvature, and gradient-estimate instantiations for the
complete warped-product pole manifold `WarpedPoleManifold n = (ℝ^{n+1}, dr² + ψ(r)² g_{S^n})`
(`ψ(r) = r / (1 + r²)`) in Remark 1.9 (`\label{rem4}`) of `arXiv:2610.24745v2`:

1. **Radial and tangential sectional curvatures**: `K_rad = -ψ''(r) / ψ(r) ≥ -1 / 8` (attained at
   `r = √7` when `1 ≤ n`), and `K_tan = (1 - ψ'(r)²) / ψ(r)² > 0` (non-vacuous when `2 ≤ n`).
2. **Global sectional curvature lower bound**: `-1 / 8 ≤ Sec_g(X, Y)` across all linearly
   independent tangent two-planes `(X, Y)` on `WarpedPoleManifold n` (including mixed
   radial-tangential planes and extending across `poleOrigin n` by continuity of
   `curvatureTensor`), yielding `DistanceHessianComparison` with parameter `μ = 1 / (2√2)`.
3. **Global Ricci curvature lower bound**: `Ric_g ≥ -n (1 / (2√2))² g` everywhere on
   `WarpedPoleManifold n`, extending across `poleOrigin n` by continuity of `ricciTensor`.
4. **Theorem 1.4(i) vs. Corollary 1.5(i) comparison**: both the Corollary 1.5(i) estimate
   (`μ = κ = 1 / (2√2)`) and the strictly sharper Theorem 1.4(i) estimate
   (`μ = 0, κ = 1 / (2√2)`, using `distanceHessianComparison_warpedPole_zero`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Warped-product curvature transport helpers -/

section CurvatureHelpers

private lemma isLocalRiemannianIsometry_ofWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (WithMetric.inner_def q a b).symm⟩

private lemma inner_curvatureTensor_warpedProd_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q))
    [T2Space (WithMetric g)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hg : ∀ q v w, g.inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        φ q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2)
    (p : WithMetric g) {U V : TangentSpace (I.prod J) p}
    {u : TangentSpace I p.ofWithMetric.1} {v w : TangentSpace J p.ofWithMetric.2}
    (hU : mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p U =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (u, v))
    (hV : mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p V =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (0, w)) :
    inner ℝ ((leviCivitaConnection (I.prod J) (WithMetric g)).curvatureTensor p U V V) U =
      -φ p.ofWithMetric.1 * hessian I φ p.ofWithMetric.1 u u * inner ℝ w w +
        φ p.ofWithMetric.1 ^ 2 *
          (inner ℝ ((leviCivitaConnection J N).curvatureTensor p.ofWithMetric.2 v w w) v -
            ‖mgradient I φ p.ofWithMetric.1‖ ^ 2 *
              (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) := by
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  let q := p.ofWithMetric
  let e := tangentSpaceProdEquiv (I := I) (J := J) q
  let Rprod := (leviCivitaConnection (I.prod J) (M × N)).curvatureTensor q
  have h1 : inner ℝ ((leviCivitaConnection (I.prod J) (WithMetric g)).curvatureTensor p U V V) U =
      inner ℝ (Rprod (e.symm (u, v)) (e.symm (0, w)) (e.symm (0, w))) (e.symm (u, v)) := by
    have h := (hiso.inner_curvatureTensor_mfderiv p U V V U).symm
    rwa [hU, hV] at h
  have hsplit : e.symm (u, v) = e.symm (u, 0) + e.symm (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hexpand : inner ℝ (Rprod (e.symm (u, v)) (e.symm (0, w)) (e.symm (0, w)))
      (e.symm (u, v)) =
      inner ℝ (Rprod (e.symm (u, 0)) (e.symm (0, w)) (e.symm (0, w))) (e.symm (u, 0)) +
      inner ℝ (Rprod (e.symm (0, v)) (e.symm (0, w)) (e.symm (0, w))) (e.symm (0, v)) +
      inner ℝ (Rprod (e.symm (0, v)) (e.symm (0, w)) (e.symm (0, w))) (e.symm (u, 0)) +
      inner ℝ (Rprod (e.symm (u, 0)) (e.symm (0, w)) (e.symm (0, w))) (e.symm (0, v)) := by
    conv_lhs => rw [hsplit]
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right]
    ring
  have hrad := hwarp.inner_curvatureTensor_horizontal_vertical_vertical_horizontal hφ q u u w w
  have hcross1 : ∀ z₁ z₂ z₃ : TangentSpace J q.2,
      inner ℝ (Rprod (e.symm (0, z₁)) (e.symm (0, z₂)) (e.symm (0, z₃))) (e.symm (u, 0)) = 0 :=
    fun z₁ z₂ z₃ ↦ by
      rw [hwarp.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
        hwarp.tangentSpaceProdEquiv_curvatureTensor_vertical hφ q z₁ z₂ z₃]
      simp
  have hcross2 : inner ℝ (Rprod (e.symm (u, 0)) (e.symm (0, w)) (e.symm (0, w)))
      (e.symm (0, v)) = 0 := by
    let hmcP := isMetricCompatible_leviCivitaConnection (I.prod J) (M := M × N)
    rw [hmcP.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero (I.prod J)),
      hmcP.inner_curvatureTensor_eq_neg, real_inner_comm, hcross1 w v w, neg_zero]
  have hvv : inner ℝ (Rprod (e.symm (0, v)) (e.symm (0, w)) (e.symm (0, w)))
      (e.symm (0, v)) =
      φ q.1 ^ 2 *
        (inner ℝ ((leviCivitaConnection J N).curvatureTensor q.2 v w w) v -
          ‖mgradient I φ q.1‖ ^ 2 * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) := by
    rw [hwarp.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
      hwarp.tangentSpaceProdEquiv_curvatureTensor_vertical hφ q v w w]
    simp only [inner_zero_left, zero_add, inner_sub_left, real_inner_smul_left,
      real_inner_comm w v]
    ring
  rw [h1, hexpand, hrad, hvv, hcross1 v w w, hcross2, add_zero, add_zero]

private lemma inner_curvatureTensor_warpedPolePolar
    {a b : ℝ} (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    {U V : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p}
    {u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1}
    {v w : TangentSpace (𝓡 n) p.ofWithMetric.2}
    (hU : mfderiv ((𝓡∂ 1).prod (𝓡 n)) ((𝓡∂ 1).prod (𝓡 n)) WithMetric.ofWithMetric p U =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (u, v))
    (hV : mfderiv ((𝓡∂ 1).prod (𝓡 n)) ((𝓡∂ 1).prod (𝓡 n)) WithMetric.ofWithMetric p V =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (0, w)) :
    inner ℝ ((leviCivitaConnection ((𝓡∂ 1).prod (𝓡 n))
        (WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
          contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))).curvatureTensor
        p U V V) U =
      -warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) *
          hessian (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) p.ofWithMetric.1 u u *
          inner ℝ w w +
        warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 *
          (inner ℝ ((leviCivitaConnection (𝓡 n)
              (Metric.sphere (0 : ESp n) 1)).curvatureTensor p.ofWithMetric.2 v w w) v -
            ‖mgradient (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) p.ofWithMetric.1‖ ^ 2 *
              (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : Metric.sphere (0 : ESp n) 1 ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let _ : T2Space (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph _).symm.t2Space
  let _ : T2Space (WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))) :=
    (WithMetric.homeomorph _).symm.t2Space
  exact inner_curvatureTensor_warpedProd_withMetric
    (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))
    (contDiff_warpedPoleProfile.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)))
    (warpedIntervalSphereMetric_inner a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))
    p hU hV

private lemma hessian_comp_flatIccCoord_unit {a b : ℝ} [Fact (a < b)] {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (x : WithMetric (flatIccMetric a b))
    {u : TangentSpace (𝓡∂ 1) x} (hu : ‖u‖ = 1) :
    hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x u u = deriv (deriv h) (flatIccCoord a b x) := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun y : WithMetric (flatIccMetric a b) ↦ TangentSpace (𝓡∂ 1) y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) x) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let eb := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 1) x)
  have hb : ∀ i, eb i = inner ℝ u (eb i) • u := fun i ↦ by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d (eb i)
    have hi : inner ℝ u (eb i) = c := by
      rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    exact hc.symm.trans (congrArg (· • u) hi.symm)
  have hlap := (laplaceBeltrami_eq_sum_hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x eb).symm.trans
    (laplaceBeltrami_comp_flatIccCoord hh)
  have ht : ∀ i, hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x (eb i) (eb i) =
      (inner ℝ u (eb i) * inner ℝ (eb i) u) *
        hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x u u := fun i ↦ by
    conv_lhs => rw [hb i]
    rw [hessian_def, map_smul, real_inner_smul_left, real_inner_smul_right, ← hessian_def,
      real_inner_comm (eb i) u]
    ring
  simp only [ht, ← Finset.sum_mul] at hlap
  rw [eb.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at hlap
  exact hlap

private lemma sphere_curvatureTensor_inner {n : ℕ}
    (y : Metric.sphere (0 : ESp n) 1) (v w : TangentSpace (𝓡 n) y) :
    inner ℝ ((leviCivitaConnection (𝓡 n) (Metric.sphere (0 : ESp n) 1)).curvatureTensor
        y v w w) v =
      inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun z : Metric.sphere (0 : ESp n) 1 ↦ TangentSpace (𝓡 n) z) :=
    IsContMDiffRiemannianBundle.of_le le_top
  rw [TauCeti.curvatureTensor_sphere]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_comm w v]
  ring

private lemma inner_mul_sub_sq_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : 0 ≤ inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2 := by
  have h := real_inner_mul_inner_self_le v w
  nlinarith

private lemma gram_det_warpedIntervalSphere
    {a b : ℝ} [Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
    {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (u₁ u₂ : TangentSpace (𝓡∂ 1) p.ofWithMetric.1)
    (v₁ v₂ : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    (Matrix.gram ℝ ![((warpedTangentEquiv p).symm (u₁, v₁)),
        ((warpedTangentEquiv p).symm (u₂, v₂))]).det =
      (inner ℝ u₁ u₁ + f (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v₁ v₁) *
        (inner ℝ u₂ u₂ + f (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v₂ v₂) -
      (inner ℝ u₁ u₂ + f (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v₁ v₂) ^ 2 := by
  have h11 := inner_warpedIntervalSphere_eq p
    ((warpedTangentEquiv p).symm (u₁, v₁)) ((warpedTangentEquiv p).symm (u₁, v₁))
  have h22 := inner_warpedIntervalSphere_eq p
    ((warpedTangentEquiv p).symm (u₂, v₂)) ((warpedTangentEquiv p).symm (u₂, v₂))
  have h12 := inner_warpedIntervalSphere_eq p
    ((warpedTangentEquiv p).symm (u₁, v₁)) ((warpedTangentEquiv p).symm (u₂, v₂))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h11 h22 h12
  rw [Matrix.real_det_gram_fin_two, h11, h22, h12]

private lemma polar_sectional_radial
    {a b : ℝ} (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    {u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1} (hu_norm : ‖u‖ = 1)
    {v : TangentSpace (𝓡 n) p.ofWithMetric.2} (hv0 : v ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n))
        (warpedPolePolarMap a b ha n p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (u, 0)))
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (0, v))) =
      -deriv (deriv warpedPoleProfile) (warpedPoleRadius n (warpedPolePolarMap a b ha n p)) /
        warpedPoleProfile (warpedPoleRadius n (warpedPolePolarMap a b ha n p)) := by
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  have hinner := inner_curvatureTensor_warpedPolePolar ha n p
    (warpedTangentEquiv_symm_apply p u 0) (warpedTangentEquiv_symm_apply p 0 v)
  have hgram : (Matrix.gram ℝ ![((warpedTangentEquiv p).symm (u, 0)),
        ((warpedTangentEquiv p).symm (0, v))]).det =
      warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v v := by
    rw [gram_det_warpedIntervalSphere p u 0 0 v]
    simp [hu_norm]
  rw [hiso.sectionalCurvature_mfderiv p, sectionalCurvature_apply, hinner, hgram,
    hessian_comp_flatIccCoord_unit (contDiff_warpedPoleProfile.of_le (by simp))
      p.ofWithMetric.1 hu_norm,
    warpedPoleRadius_warpedPolePolarMap]
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right, inner_zero_left, zero_mul]
  have hψ : warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]
    exact (warpedPoleProfile_pos_on_Icc ha _ p.ofWithMetric.1.ofWithMetric.property).ne'
  have hv2 : inner ℝ v v ≠ 0 := real_inner_self_pos.mpr hv0 |>.ne'
  field_simp [hψ, hv2]
  ring

private lemma polar_sectional_tangential
    {a b : ℝ} (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    {v w : TangentSpace (𝓡 n) p.ofWithMetric.2} (hvw : LinearIndependent ℝ ![v, w]) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n))
        (warpedPolePolarMap a b ha n p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (0, v)))
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (0, w))) =
      (1 - deriv warpedPoleProfile (warpedPoleRadius n (warpedPolePolarMap a b ha n p)) ^ 2) /
        warpedPoleProfile (warpedPoleRadius n (warpedPolePolarMap a b ha n p)) ^ 2 := by
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  have hinner := inner_curvatureTensor_warpedPolePolar ha n p
    (warpedTangentEquiv_symm_apply p 0 v) (warpedTangentEquiv_symm_apply p 0 w)
  have hgram : (Matrix.gram ℝ ![((warpedTangentEquiv p).symm (0, v)),
        ((warpedTangentEquiv p).symm (0, w))]).det =
      warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 4 *
        (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) := by
    rw [gram_det_warpedIntervalSphere p 0 0 v w]
    simp only [inner_zero_left, zero_add]
    ring
  have hD : inner ℝ w w * inner ℝ v v - inner ℝ v w ^ 2 ≠ 0 := by
    have hp := (Matrix.posDef_gram_of_linearIndependent hvw).det_pos
    rw [Matrix.real_det_gram_fin_two, mul_comm (inner ℝ v v) (inner ℝ w w)] at hp
    exact hp.ne'
  have hψ : warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]
    exact (warpedPoleProfile_pos_on_Icc ha _ p.ofWithMetric.1.ofWithMetric.property).ne'
  have hhess0 : hessian (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) p.ofWithMetric.1 0 0 = 0 := by
    rw [hessian_def, map_zero, inner_zero_left]
  rw [hiso.sectionalCurvature_mfderiv p, sectionalCurvature_apply,
    hinner, hgram, sphere_curvatureTensor_inner p.ofWithMetric.2 v w,
    norm_mgradient_comp_flatIccCoord ((contDiff_warpedPoleProfile.differentiable (by simp)) _),
    sq_abs, hhess0, warpedPoleRadius_warpedPolePolarMap]
  field_simp [hψ, hD]
  ring

private lemma polar_sectional_unit_orth
    {a b : ℝ} (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    {u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1} (hu_norm : ‖u‖ = 1)
    (v w : TangentSpace (𝓡 n) p.ofWithMetric.2) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n))
        (warpedPolePolarMap a b ha n p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (u, v)))
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (0, w))) =
      (-warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) *
          hessian (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) p.ofWithMetric.1 u u *
          inner ℝ w w +
        warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 *
          (inner ℝ ((leviCivitaConnection (𝓡 n) (Metric.sphere (0 : ESp n) 1)).curvatureTensor
              p.ofWithMetric.2 v w w) v -
            ‖mgradient (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) p.ofWithMetric.1‖ ^ 2 *
              (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2))) /
      ((1 ^ 2 + warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v v) *
        (warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ w w) -
        (warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ^ 2 * inner ℝ v w) ^ 2) := by
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  rw [hiso.sectionalCurvature_mfderiv p, sectionalCurvature_apply]
  refine congrArg₂ (· / ·)
    (inner_curvatureTensor_warpedPolePolar ha n p
      (warpedTangentEquiv_symm_apply p u v) (warpedTangentEquiv_symm_apply p 0 w)) ?_
  rw [gram_det_warpedIntervalSphere p u 0 v w]
  simp only [real_inner_self_eq_norm_sq, hu_norm, inner_zero_right, zero_add]

end CurvatureHelpers

/-! ### 2. Sectional curvature, Ricci curvature, and Theorem 1.4(i) / Corollary 1.5(i) -/

section CurvatureAndAdmissibility

private lemma sec_radial_alg {ρ : ℝ → ℝ} {r₀ r₁ h nu : ℝ}
    (hh : h = deriv (deriv ρ) r₀) (hnu : nu = 1) (hr : r₁ = r₀) :
    -h / (ρ r₀ * nu ^ 2) = -deriv (deriv ρ) r₁ / ρ r₁ := by
  rw [hh, hnu, hr, one_pow, mul_one]

/-- Radial sectional curvature on `WarpedPoleManifold n` away from the pole: for any nonzero
tangent vector `X` orthogonal to `∂_r`, `K(∂_r, X) = -ψ''(r) / ψ(r)`. -/
theorem sectionalCurvature_warpedPole_radial {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {X : TangentSpace 𝓘(ℝ, ESp n) x} (hX : X ≠ 0)
    (horth : inner ℝ X (warpedPoleRadialUnit n x) = 0) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x
        (warpedPoleRadialUnit n x) X =
      -deriv (deriv warpedPoleProfile) (warpedPoleRadius n x) /
        warpedPoleProfile (warpedPoleRadius n x) := by
  refine with_warpedPolePolarMap hx
    (fun y ↦ ∀ X' : TangentSpace 𝓘(ℝ, ESp n) y, X' ≠ 0 →
      inner ℝ X' (warpedPoleRadialUnit n y) = 0 →
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) y
          (warpedPoleRadialUnit n y) X' =
        -deriv (deriv warpedPoleProfile) (warpedPoleRadius n y) /
          warpedPoleProfile (warpedPoleRadius n y))
    (fun {a b} ha [Fact (a < b)] p u hu_norm _ hu_eq X' hX' horth' ↦ ?_) X hX horth
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  obtain ⟨V, hV⟩ := hiso.mfderiv_surjective p X'
  have horthV : inner ℝ
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p V)
      (warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p)) = 0 :=
    (congrArg (fun w ↦ inner ℝ w _) hV).trans horth'
  have hV1 : (warpedTangentEquiv p V).1 = 0 :=
    (inner_polar_fst_eq_radial p u hu_norm hu_eq V).trans
      ((congrArg (· • u) horthV).trans (zero_smul ℝ u))
  let v := (warpedTangentEquiv p V).2
  have hV_eq : V = (warpedTangentEquiv p).symm (0, v) :=
    (warpedTangentEquiv p).injective
      ((show warpedTangentEquiv p V = (0, v) from Prod.ext hV1 rfl).trans
        ((warpedTangentEquiv p).apply_symm_apply (0, v)).symm)
  have hv0 : v ≠ 0 := fun hv ↦ by
    have h0_eq : (0 : TangentSpace (𝓡∂ 1) p.ofWithMetric.1 ×
        TangentSpace (𝓡 n) p.ofWithMetric.2) = (0, v) := Prod.ext rfl hv.symm
    have hV0 : V = 0 :=
      hV_eq.trans ((congrArg (warpedTangentEquiv p).symm h0_eq.symm).trans
        (map_zero (warpedTangentEquiv p).symm))
    exact hX' (hV.symm.trans ((congrArg _ hV0).trans (map_zero _)))
  let secM := (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) (warpedPolePolarMap a b ha n p)
  refine (congrArg₂ secM hu_eq.symm (hV.symm.trans (congrArg _ hV_eq))).trans ?_
  exact polar_sectional_radial ha n p hu_norm hv0

private def warpedPoleLift (n : ℕ) (x : WarpedPoleManifold n) :
    ESp n →L[ℝ] TangentSpace 𝓘(ℝ, ESp n) x :=
  (mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x).inverse.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (warpedPoleVal n x)).symm.toContinuousLinearMap

private lemma mvfderiv_warpedPoleVal_warpedPoleLift (n : ℕ) (x : WarpedPoleManifold n)
    (v : ESp n) :
    mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x (warpedPoleLift n x v) = v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply, warpedPoleLift, ContinuousLinearMap.comp_apply]
  change (NormedSpace.fromTangentSpace (warpedPoleVal n x))
      ((mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x)
        ((mfderiv 𝓘(ℝ, ESp n) 𝓘(ℝ, ESp n) (warpedPoleVal n) x).inverse
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (warpedPoleVal n x)).symm v))) = v
  rw [(isInvertible_mfderiv_warpedPoleVal n x).self_apply_inverse,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma warpedPoleLift_injective (n : ℕ) (x : WarpedPoleManifold n) :
    Function.Injective (warpedPoleLift n x) := fun v w hvw ↦ by
  simpa only [mvfderiv_warpedPoleVal_warpedPoleLift] using
    congrArg (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x) hvw

/-- Uniform radial sectional curvature lower bound `-1 / 8 ≤ K(∂_r, X)` away from `poleOrigin n`. -/
theorem sectionalCurvature_warpedPole_radial_ge {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {X : TangentSpace 𝓘(ℝ, ESp n) x} (hX : X ≠ 0)
    (horth : inner ℝ X (warpedPoleRadialUnit n x) = 0) :
    -(1 / 8 : ℝ) ≤
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x
        (warpedPoleRadialUnit n x) X := by
  rw [sectionalCurvature_warpedPole_radial hx hX horth]
  exact warpedPoleProfile_radialCurvature_ge (warpedPoleRadius_pos_of_ne_zero hx).ne'

/-- Attainment witness for `-1 / 8` when `1 ≤ n` (`dim M ≥ 2`): at radius `r = √7`, there exists
a unit radial plane with sectional curvature equal to `-(1 / 8 : ℝ)`. -/
theorem sectionalCurvature_warpedPole_radial_sqrt_seven {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : WarpedPoleManifold n, x ≠ poleOrigin n ∧
      ∃ X : TangentSpace 𝓘(ℝ, ESp n) x,
        X ≠ 0 ∧ inner ℝ X (warpedPoleRadialUnit n x) = 0 ∧
        warpedPoleRadius n x = Real.sqrt 7 ∧
        (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x
            (warpedPoleRadialUnit n x) X = -(1 / 8 : ℝ) := by
  let e₀ : ESp n := EuclideanSpace.single 0 1
  let e₁ : ESp n := EuclideanSpace.single ⟨1, by omega⟩ 1
  let x : WarpedPoleManifold n := warpedPoleRay n e₀ (Real.sqrt 7)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hrad : warpedPoleRadius n x = Real.sqrt 7 := by
    rw [warpedPoleRadius_def, warpedPoleVal_warpedPoleRay, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hx : x ≠ poleOrigin n := fun h ↦ by
    have h0 := congrArg (warpedPoleRadius n) h
    rw [hrad, warpedPoleRadius_poleOrigin] at h0
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' h0
  let X : TangentSpace 𝓘(ℝ, ESp n) x := warpedPoleLift n x e₁
  have hX : X ≠ 0 := fun h0 ↦ by
    have h1 : e₁ = 0 := by
      simpa only [X, mvfderiv_warpedPoleVal_warpedPoleLift, map_zero] using
        congrArg (mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x) h0
    have hcomp := congrArg (fun v : ESp n ↦ v ⟨1, by omega⟩) h1
    simp [e₁] at hcomp
  have he10 : inner ℝ e₁ e₀ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, Fin.ext_iff]
  have horth : inner ℝ X (warpedPoleRadialUnit n x) = 0 := by
    have he01 : inner ℝ e₀ e₁ = 0 := (real_inner_comm _ _).trans he10
    have h1 : inner ℝ e₁ (‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x) = 0 := by
      rw [warpedPoleVal_warpedPoleRay, real_inner_smul_right, real_inner_smul_right, he10,
        mul_zero, mul_zero]
    have h2 : inner ℝ (warpedPoleVal n x) e₁ = 0 := by
      rw [warpedPoleVal_warpedPoleRay, real_inner_smul_left, he01, mul_zero]
    rw [inner_warpedPole_eq, mvfderiv_warpedPoleVal_warpedPoleRadialUnit,
      show mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) x X = e₁ from
        mvfderiv_warpedPoleVal_warpedPoleLift n x e₁, h1, h2]
    ring
  refine ⟨x, hx, X, hX, horth, hrad, ?_⟩
  rw [sectionalCurvature_warpedPole_radial hx hX horth, hrad]
  exact warpedPoleProfile_radialCurvature_sqrt_seven

/-- Tangential sectional curvature on `WarpedPoleManifold n` away from the pole: for any linearly
independent pair `X, Y` orthogonal to `∂_r`, `K(X, Y) = (1 - ψ'(r)²) / ψ(r)²`. -/
theorem sectionalCurvature_warpedPole_tangential {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {X Y : TangentSpace 𝓘(ℝ, ESp n) x}
    (horthX : inner ℝ X (warpedPoleRadialUnit n x) = 0)
    (horthY : inner ℝ Y (warpedPoleRadialUnit n x) = 0)
    (hXY : LinearIndependent ℝ ![X, Y]) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x X Y =
      (1 - deriv warpedPoleProfile (warpedPoleRadius n x) ^ 2) /
        warpedPoleProfile (warpedPoleRadius n x) ^ 2 := by
  refine with_warpedPolePolarMap hx
    (fun y ↦ ∀ X' Y' : TangentSpace 𝓘(ℝ, ESp n) y,
      inner ℝ X' (warpedPoleRadialUnit n y) = 0 →
      inner ℝ Y' (warpedPoleRadialUnit n y) = 0 →
      LinearIndependent ℝ ![X', Y'] →
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) y X' Y' =
        (1 - deriv warpedPoleProfile (warpedPoleRadius n y) ^ 2) /
          warpedPoleProfile (warpedPoleRadius n y) ^ 2)
    (fun {a b} ha [Fact (a < b)] p u hu_norm _ hu_eq X' Y' horthX' horthY' hXY' ↦ ?_)
    X Y horthX horthY hXY
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  obtain ⟨V, hV⟩ := hiso.mfderiv_surjective p X'
  obtain ⟨W, hW⟩ := hiso.mfderiv_surjective p Y'
  have hV1 : (warpedTangentEquiv p V).1 = 0 :=
    (inner_polar_fst_eq_radial p u hu_norm hu_eq V).trans
      ((congrArg (· • u) ((congrArg (fun z ↦ inner ℝ z _) hV).trans horthX')).trans
        (zero_smul ℝ u))
  have hW1 : (warpedTangentEquiv p W).1 = 0 :=
    (inner_polar_fst_eq_radial p u hu_norm hu_eq W).trans
      ((congrArg (· • u) ((congrArg (fun z ↦ inner ℝ z _) hW).trans horthY')).trans
        (zero_smul ℝ u))
  let v := (warpedTangentEquiv p V).2
  let w := (warpedTangentEquiv p W).2
  have hV_eq : V = (warpedTangentEquiv p).symm (0, v) :=
    (warpedTangentEquiv p).injective
      ((show warpedTangentEquiv p V = (0, v) from Prod.ext hV1 rfl).trans
        ((warpedTangentEquiv p).apply_symm_apply (0, v)).symm)
  have hW_eq : W = (warpedTangentEquiv p).symm (0, w) :=
    (warpedTangentEquiv p).injective
      ((show warpedTangentEquiv p W = (0, w) from Prod.ext hW1 rfl).trans
        ((warpedTangentEquiv p).apply_symm_apply (0, w)).symm)
  let ι : TangentSpace (𝓡 n) p.ofWithMetric.2 →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n p) :=
    (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p).toLinearMap.comp
      ((warpedTangentEquiv p).symm.toLinearMap.comp (LinearMap.inr ℝ _ _))
  have hvw : LinearIndependent ℝ ![v, w] := by
    refine LinearIndependent.of_comp ι ?_
    have hcomp : ι ∘ ![v, w] = ![X', Y'] := by
      ext i
      fin_cases i
      · simpa [ι, ← hV_eq] using hV
      · simpa [ι, ← hW_eq] using hW
    rwa [hcomp]
  rw [← hV, ← hW, hV_eq, hW_eq]
  exact polar_sectional_tangential ha n p hvw

/-- Strict positivity `0 < K_tan` of tangential sectional curvatures away from `poleOrigin n`. -/
theorem sectionalCurvature_warpedPole_tangential_pos {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {X Y : TangentSpace 𝓘(ℝ, ESp n) x}
    (horthX : inner ℝ X (warpedPoleRadialUnit n x) = 0)
    (horthY : inner ℝ Y (warpedPoleRadialUnit n x) = 0)
    (hXY : LinearIndependent ℝ ![X, Y]) :
    0 < (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x X Y := by
  rw [sectionalCurvature_warpedPole_tangential hx horthX horthY hXY]
  exact warpedPoleProfile_tangentialCurvature_pos (warpedPoleRadius_pos_of_ne_zero hx).ne'

/-- When `2 ≤ n` (i.e. `dim M = n + 1 ≥ 3`), every non-pole point admits a tangential two-plane
`X, Y ⊥ ∂_r` with `LinearIndependent ℝ ![X, Y]`. -/
theorem exists_tangential_twoPlane_warpedPole {n : ℕ} (hn : 2 ≤ n) {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) :
    ∃ X Y : TangentSpace 𝓘(ℝ, ESp n) x,
      inner ℝ X (warpedPoleRadialUnit n x) = 0 ∧
      inner ℝ Y (warpedPoleRadialUnit n x) = 0 ∧
      LinearIndependent ℝ ![X, Y] := by
  let u₀ : ESp n := ‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x
  have hxval : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx
  have hu₀ : u₀ ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hxval)) hxval
  have hfin_ort : 1 < Module.finrank ℝ (ℝ ∙ u₀)ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    have hle : Module.finrank ℝ (ℝ ∙ u₀) = 1 := finrank_span_singleton hu₀
    have hE : Module.finrank ℝ (ESp n) = n + 1 := finrank_euclideanSpace_fin
    omega
  have : Nontrivial (ℝ ∙ u₀)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : (ℝ ∙ u₀)ᗮ)
  obtain ⟨v₂, hv₁₂⟩ := exists_linearIndependent_pair_of_one_lt_finrank hfin_ort hv₁
  let X : TangentSpace 𝓘(ℝ, ESp n) x := warpedPoleLift n x (v₁ : ESp n)
  let Y : TangentSpace 𝓘(ℝ, ESp n) x := warpedPoleLift n x (v₂ : ESp n)
  have horth : ∀ w : (ℝ ∙ u₀)ᗮ,
      inner ℝ (warpedPoleLift n x (w : ESp n)) (warpedPoleRadialUnit n x) = 0 := fun w ↦ by
    have hw0 : inner ℝ u₀ (w : ESp n) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have hxw0 : inner ℝ (warpedPoleVal n x) (w : ESp n) = 0 := by
      have hsc := congrArg (‖warpedPoleVal n x‖ * ·) hw0
      rw [mul_zero, ← real_inner_smul_left] at hsc
      simpa only [u₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxval), one_smul] using hsc
    rw [inner_warpedPole_eq, mvfderiv_warpedPoleVal_warpedPoleLift,
      mvfderiv_warpedPoleVal_warpedPoleRadialUnit]
    have hw_u : inner ℝ (w : ESp n) u₀ = 0 := by rw [real_inner_comm, hw0]
    rw [show ‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x = u₀ from rfl, hw_u, hxw0]
    ring
  refine ⟨X, Y, horth v₁, horth v₂, ?_⟩
  let L : (ℝ ∙ u₀)ᗮ →ₗ[ℝ] TangentSpace 𝓘(ℝ, ESp n) x :=
    (warpedPoleLift n x).toLinearMap.comp (ℝ ∙ u₀)ᗮ.subtype
  have hinj : Function.Injective L := (warpedPoleLift_injective n x).comp Subtype.coe_injective
  have hcomp : L ∘ ![v₁, v₂] = ![X, Y] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact hv₁₂.map' L (LinearMap.ker_eq_bot.mpr hinj)

private lemma norm_sq_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {c : ℝ} (hu : ‖u‖ = 1) (hv : v = c • u) : ‖v‖ ^ 2 = c ^ 2 := by
  rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_of_inner_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : E} {y : F} (h : inner ℝ x x = inner ℝ y y) : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]

private lemma ricci_warped_alg {ρ : ℝ → ℝ} {mR r₀ r₁ n0 n1 n2 nv vr : ℝ}
    (hr : r₀ = r₁) (hn0 : n0 = nv) (hn1 : n1 = vr ^ 2) (hns : n0 = n1 + n2) :
    -mR * (deriv (deriv ρ) r₀ / ρ r₀) * n1 +
        ((mR - 1) * (1 - deriv ρ r₀ ^ 2) / ρ r₀ ^ 2 - deriv (deriv ρ) r₀ / ρ r₀) * n2 =
      -mR * (deriv (deriv ρ) r₁ / ρ r₁) * vr ^ 2 +
        ((mR - 1) * (1 - deriv ρ r₁ ^ 2) / ρ r₁ ^ 2 - deriv (deriv ρ) r₁ / ρ r₁) *
          (nv - vr ^ 2) := by
  rw [← hr, ← hn0, ← hn1, hns]
  ring

/-- Full O'Neill Ricci quadratic form on `WarpedPoleManifold n` away from `poleOrigin n`. -/
theorem ricciTensor_warpedPole_self {n : ℕ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n)
    (v : TangentSpace 𝓘(ℝ, ESp n) x) :
    (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).ricciTensor x v v =
      -(n : ℝ) *
          (deriv (deriv warpedPoleProfile) (warpedPoleRadius n x) /
            warpedPoleProfile (warpedPoleRadius n x)) *
          inner ℝ v (warpedPoleRadialUnit n x) ^ 2 +
        (((n : ℝ) - 1) * (1 - deriv warpedPoleProfile (warpedPoleRadius n x) ^ 2) /
            warpedPoleProfile (warpedPoleRadius n x) ^ 2 -
          deriv (deriv warpedPoleProfile) (warpedPoleRadius n x) /
            warpedPoleProfile (warpedPoleRadius n x)) *
          (‖v‖ ^ 2 - inner ℝ v (warpedPoleRadialUnit n x) ^ 2) := by
  revert v
  refine with_warpedPolePolarMap hx
    (fun y ↦ ∀ v' : TangentSpace 𝓘(ℝ, ESp n) y,
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).ricciTensor y v' v' =
        -(n : ℝ) *
            (deriv (deriv warpedPoleProfile) (warpedPoleRadius n y) /
              warpedPoleProfile (warpedPoleRadius n y)) *
            inner ℝ v' (warpedPoleRadialUnit n y) ^ 2 +
          (((n : ℝ) - 1) * (1 - deriv warpedPoleProfile (warpedPoleRadius n y) ^ 2) /
              warpedPoleProfile (warpedPoleRadius n y) ^ 2 -
            deriv (deriv warpedPoleProfile) (warpedPoleRadius n y) /
              warpedPoleProfile (warpedPoleRadius n y)) *
            (‖v'‖ ^ 2 - inner ℝ v' (warpedPoleRadialUnit n y) ^ 2))
    fun {a b} ha [Fact (a < b)] p u hu_norm _ hu_eq v' ↦ ?_
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  obtain ⟨V, rfl⟩ := hiso.mfderiv_surjective p v'
  exact (hiso.ricciTensor_mfderiv p V V).trans
    ((ricciTensor_warpedIntervalSphere_self p V).trans
      (ricci_warped_alg (warpedPoleRadius_warpedPolePolarMap p).symm
        (norm_sq_eq_of_inner_eq (hiso.inner_mfderiv p V V))
        (norm_sq_smul_unit hu_norm (inner_polar_fst_eq_radial p u hu_norm hu_eq V))
        (norm_sq_warpedIntervalSphere_eq p V)))

/-- Global Ricci lower bound `Ric_g ≥ -(dim M - 1) (1 / (2√2))² g` on `WarpedPoleManifold n`
for every `n : ℕ`, extending across `poleOrigin n` by continuity of `ricciTensor`. -/
theorem ricciTensor_warpedPole_ge (n : ℕ) (x : WarpedPoleManifold n)
    (v : TangentSpace 𝓘(ℝ, ESp n) x) :
    -(((Module.finrank ℝ (ESp n) : ℝ) - 1) * (1 / (2 * Real.sqrt 2)) ^ 2 * ‖v‖ ^ 2) ≤
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).ricciTensor x v v := by
  have hfin : ((Module.finrank ℝ (ESp n) : ℝ) - 1) = (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    simp
  have hκ : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hfin, hκ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero :
        (leviCivitaConnection 𝓘(ℝ, ESp 0) (WarpedPoleManifold 0)).ricciTensor x = 0 :=
      (leviCivitaConnection 𝓘(ℝ, ESp 0)
        (WarpedPoleManifold 0)).ricciTensor_eq_zero_of_finrank_le_one x (by simp)
    rw [hzero]
    simp
  · have hne : ∀ (y : WarpedPoleManifold n), y ≠ poleOrigin n →
        ∀ (w : TangentSpace 𝓘(ℝ, ESp n) y),
          -(n : ℝ) * (1 / 8) * ‖w‖ ^ 2 ≤
            (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).ricciTensor y w w := by
      intro y hy0 w
      rw [ricciTensor_warpedPole_self hy0 w]
      set r := warpedPoleRadius n y
      have hr : r ≠ 0 := (warpedPoleRadius_pos_of_ne_zero hy0).ne'
      have hrad := warpedPoleProfile_radialCurvature_ge hr
      rw [neg_div] at hrad
      have htan := warpedPoleProfile_tangentialCurvature_pos hr
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc1 : -(n : ℝ) * (1 / 8) ≤
          -(n : ℝ) * (deriv (deriv warpedPoleProfile) r / warpedPoleProfile r) := by
        nlinarith
      have hc2 : -(n : ℝ) * (1 / 8) ≤
          ((n : ℝ) - 1) * (1 - deriv warpedPoleProfile r ^ 2) / warpedPoleProfile r ^ 2 -
            deriv (deriv warpedPoleProfile) r / warpedPoleProfile r := by
        have hmul : 0 ≤ ((n : ℝ) - 1) *
            ((1 - deriv warpedPoleProfile r ^ 2) / warpedPoleProfile r ^ 2) :=
          mul_nonneg (by linarith) htan.le
        rw [← mul_div_assoc] at hmul
        linarith
      have hcs : inner ℝ w (warpedPoleRadialUnit n y) ^ 2 ≤ ‖w‖ ^ 2 := by
        have h := real_inner_mul_inner_self_le w (warpedPoleRadialUnit n y)
        rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          norm_warpedPoleRadialUnit hy0, one_pow, mul_one] at h
        exact h
      nlinarith [sq_nonneg (inner ℝ w (warpedPoleRadialUnit n y)), sub_nonneg.mpr hcs]
    rcases eq_or_ne x (poleOrigin n) with rfl | hx0
    · obtain ⟨σ, hσ, hσ0⟩ :=
        exists_contMDiff_section_eq 𝓘(ℝ, ESp n) (ESp n) (∞ : ℕ∞ω)
          (V := TangentSpace 𝓘(ℝ, ESp n)) v
      obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_poleOrigin_ne_zero n
      have hric_cont : ContinuousAt
          (fun z ↦ (leviCivitaConnection 𝓘(ℝ, ESp n)
            (WarpedPoleManifold n)).ricciTensor z (σ z) (σ z))
          (poleOrigin n) :=
        ((leviCivitaConnection 𝓘(ℝ, ESp n)
          (WarpedPoleManifold n)).contMDiffAt_ricciTensor_apply
            hσ.contMDiffAt hσ.contMDiffAt).continuousAt
      have hnorm_cont : ContinuousAt (fun z : WarpedPoleManifold n ↦ ‖σ z‖ ^ 2) (poleOrigin n) := by
        have hinner : ContMDiff 𝓘(ℝ, ESp n) 𝓘(ℝ) (∞ : ℕ∞ω)
            (fun z : WarpedPoleManifold n ↦ inner ℝ (σ z) (σ z)) :=
          ContMDiff.inner_bundle (IB := 𝓘(ℝ, ESp n)) (F := ESp n)
            (E := fun z : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) z) (b := id) hσ hσ
        simpa only [real_inner_self_eq_norm_sq] using hinner.continuous.continuousAt
      have hsum_cont : ContinuousAt
          (fun z ↦ (leviCivitaConnection 𝓘(ℝ, ESp n)
            (WarpedPoleManifold n)).ricciTensor z (σ z) (σ z) +
              (n : ℝ) * (1 / 8) * ‖σ z‖ ^ 2)
          (poleOrigin n) :=
        hric_cont.add (continuousAt_const.mul hnorm_cont)
      have hge : 0 ≤ (leviCivitaConnection 𝓘(ℝ, ESp n)
            (WarpedPoleManifold n)).ricciTensor (poleOrigin n) (σ (poleOrigin n))
              (σ (poleOrigin n)) +
            (n : ℝ) * (1 / 8) * ‖σ (poleOrigin n)‖ ^ 2 :=
        ge_of_tendsto' (hsum_cont.tendsto.comp hy_lim) fun k ↦ by
          have hk := hne (y k) (hy_ne k) (σ (y k))
          rw [neg_mul, neg_mul, neg_le_iff_add_nonneg] at hk
          simpa [Function.comp_apply, add_comm] using hk
      rw [hσ0] at hge
      linarith
    · simpa [neg_mul] using hne x hx0 v

/-- **Theorem 1.4(i) admissibility for Remark 1.9 (`\label{rem4}`)**:
On `WarpedPoleManifold n` (`1 ≤ n`, dimension `n + 1 ≥ 2`), Theorem 1.4(i) applies directly at
`poleOrigin n` with comparison parameter `μ = 0` and Ricci parameter `κ = 1 / (2√2)`, giving the
improved scale `Λ(R, 0, 1 / (2√2), σ_h)` (`K(R, 0) = 1 / R² < K(R, 1 / (2√2))`). -/
theorem norm_mgradient_le_part_i_warpedPole {n : ℕ} (hn : 1 ≤ n) {u : WarpedPoleManifold n → ℝ}
    {f : TangentBundle 𝓘(ℝ, ESp n) (WarpedPoleManifold n) → ℝ}
    {R σh m₁ m₂ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, ESp n).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, ESp n) (WarpedPoleManifold n)))
    (hfh : ∀ x ∈ Metric.ball (poleOrigin n) R, ∀ ξ : TangentSpace 𝓘(ℝ, ESp n) x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' (ESp n) x ξ)| ≤
        inner ℝ (horizontalGradient 𝓘(ℝ, ESp n) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, ESp n) 𝓘(ℝ) 1 u (Metric.ball (poleOrigin n) R))
    (hu3 : ContMDiffOn 𝓘(ℝ, ESp n) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, ESp n) u (Metric.ball (poleOrigin n) R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, ESp n) u (Metric.ball (poleOrigin n) R),
      divergence 𝓘(ℝ, ESp n) (meanCurvatureFlux 𝓘(ℝ, ESp n) u) x =
        f (TotalSpace.mk' (ESp n) x (mgradient 𝓘(ℝ, ESp n) u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ Metric.ball (poleOrigin n) R, ∀ ξ : TangentSpace 𝓘(ℝ, ESp n) x, ξ ≠ 0 →
      m₂ * ‖ξ‖ ^ (2 * θ) ≤
        f (TotalSpace.mk' (ESp n) x ξ) ^ 2 -
          m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, ESp n) f x ξ‖ ^ 2) :
    ‖mgradient 𝓘(ℝ, ESp n) u (poleOrigin n)‖ ≤
      gradConstMainI (n + 1) m₁ m₂ θ *
        geomAnalyticScale (n + 1) R 0 (1 / (2 * Real.sqrt 2)) σh ^ (1 / (2 * θ)) := by
  have hdim : Module.finrank ℝ (ESp n) = n + 1 := finrank_euclideanSpace_fin
  have h2 : 2 ≤ Module.finrank ℝ (ESp n) := by omega
  have hmain := norm_mgradient_le_part_i h2 hR le_rfl
    (distanceHessianComparison_warpedPole_zero n R)
    (fun x _ X ↦ ricciTensor_warpedPole_ge n x X)
    hf hfh hu1 hu3 hsol hθ hm₁ hm₂ hA1
  rwa [hdim] at hmain

private lemma sec_general_alg {φ dr hrad ivw2 ivv2 ivw : ℝ}
    (h1 : hrad ≥ -(1 / 8 : ℝ) * (φ ^ 2 * ivw2))
    (h2 : ivv2 ≥ -(1 / 8 : ℝ) * (φ ^ 2 * (ivv2 * ivw2 - ivw ^ 2)))
    (hdet : (dr ^ 2 + φ ^ 2 * ivv2) * (φ ^ 2 * ivw2) - (φ ^ 2 * ivw) ^ 2 =
      φ ^ 2 * ivw2 + φ ^ 2 * (ivv2 * ivw2 - ivw ^ 2)) :
    -(1 / 8 : ℝ) * ((dr ^ 2 + φ ^ 2 * ivv2) * (φ ^ 2 * ivw2) - (φ ^ 2 * ivw) ^ 2) ≤
      hrad + ivv2 + 0 + 0 := by
  rw [hdet]
  linarith

private lemma sectionalCurvature_warpedPole_unit_orth {n : ℕ} {y : WarpedPoleManifold n}
    (hy : y ≠ poleOrigin n) (U V : TangentSpace 𝓘(ℝ, ESp n) y)
    (hU1 : inner ℝ U (warpedPoleRadialUnit n y) = 1)
    (hV0 : inner ℝ V (warpedPoleRadialUnit n y) = 0) (hVne : V ≠ 0) :
    -(1 / 8 : ℝ) ≤
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) y U V := by
  refine with_warpedPolePolarMap hy
    (fun z ↦ ∀ U' V' : TangentSpace 𝓘(ℝ, ESp n) z,
      inner ℝ U' (warpedPoleRadialUnit n z) = 1 →
      inner ℝ V' (warpedPoleRadialUnit n z) = 0 → V' ≠ 0 →
      -(1 / 8 : ℝ) ≤
        (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) z U' V')
    (fun {a b} ha [Fact (a < b)] p u hu_norm _ hu_eq U' V' hU1' hV0' hVne' ↦ ?_)
    U V hU1 hV0 hVne
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  obtain ⟨U₀, rfl⟩ := hiso.mfderiv_surjective p U'
  obtain ⟨V₀, rfl⟩ := hiso.mfderiv_surjective p V'
  have hU_fst : (warpedTangentEquiv p U₀).1 = u := by
    rw [inner_polar_fst_eq_radial p u hu_norm hu_eq U₀, hU1', one_smul]
  have hV_fst : (warpedTangentEquiv p V₀).1 = 0 := by
    rw [inner_polar_fst_eq_radial p u hu_norm hu_eq V₀, hV0', zero_smul]
  let v := (warpedTangentEquiv p U₀).2
  let w := (warpedTangentEquiv p V₀).2
  have hU_eq : U₀ = (warpedTangentEquiv p).symm (u, v) :=
    (warpedTangentEquiv p).injective ((Prod.ext hU_fst rfl : warpedTangentEquiv p U₀ =
      (u, v)).trans
      ((warpedTangentEquiv p).apply_symm_apply (u, v)).symm)
  have hV_eq : V₀ = (warpedTangentEquiv p).symm (0, w) :=
    (warpedTangentEquiv p).injective ((Prod.ext hV_fst rfl : warpedTangentEquiv p V₀ =
      (0, w)).trans
      ((warpedTangentEquiv p).apply_symm_apply (0, w)).symm)
  have hw0 : w ≠ 0 := fun hw ↦ hVne' (by
    rw [hV_eq, hw, show ((0 : TangentSpace (𝓡∂ 1) p.ofWithMetric.1),
      (0 : TangentSpace (𝓡 n) p.ofWithMetric.2)) = 0 from rfl, map_zero, map_zero])
  let q := p.ofWithMetric
  let r := flatIccCoord a b q.1
  have hr_mem : r ∈ Icc a b := by
    rw [show r = flatIccCoord a b q.1 from rfl, flatIccCoord_def]
    exact q.1.ofWithMetric.property
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr_mem.1
  have hψ_pos : 0 < warpedPoleProfile r :=
    warpedPoleProfile_pos_on_Icc ha r hr_mem
  have hrad_term : -warpedPoleProfile r *
        hessian (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) q.1 u u * inner ℝ w w ≥
      -(1 / 8 : ℝ) * (warpedPoleProfile r ^ 2 * inner ℝ w w) := by
    rw [hessian_comp_flatIccCoord_unit (contDiff_warpedPoleProfile.of_le (by simp)) q.1 hu_norm]
    have hmul := mul_le_mul_of_nonneg_right (warpedPoleProfile_radialCurvature_ge hr_pos.ne')
      (mul_nonneg (sq_nonneg (warpedPoleProfile r)) (real_inner_self_nonneg (x := w)))
    have halg : (-deriv (deriv warpedPoleProfile) r / warpedPoleProfile r) *
        (warpedPoleProfile r ^ 2 * inner ℝ w w) =
        -warpedPoleProfile r * deriv (deriv warpedPoleProfile) r * inner ℝ w w := by
      field_simp [hψ_pos.ne']
    linarith [halg]
  have hcs := inner_mul_sub_sq_nonneg v w
  have hvv_term : warpedPoleProfile r ^ 2 *
        (inner ℝ ((leviCivitaConnection (𝓡 n) (Metric.sphere (0 : ESp n) 1)).curvatureTensor
            q.2 v w w) v -
          ‖mgradient (𝓡∂ 1) (warpedPoleProfile ∘ flatIccCoord a b) q.1‖ ^ 2 *
            (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) ≥
      -(1 / 8 : ℝ) * (warpedPoleProfile r ^ 4 * (inner ℝ v v * inner ℝ w w -
        inner ℝ v w ^ 2)) := by
    rw [sphere_curvatureTensor_inner q.2 v w,
      norm_mgradient_comp_flatIccCoord ((contDiff_warpedPoleProfile.differentiable (by simp)) _),
      sq_abs]
    have h1sub : 0 < 1 - deriv warpedPoleProfile r ^ 2 := by
      have hmul := mul_pos (warpedPoleProfile_tangentialCurvature_pos hr_pos.ne')
        (sq_pos_of_pos hψ_pos)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hψ_pos).ne'] at hmul
    have hnonneg : 0 ≤ warpedPoleProfile r ^ 2 * (1 - deriv warpedPoleProfile r ^ 2) *
        (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) h1sub.le) hcs
    have hnonneg2 : 0 ≤ (1 / 8 : ℝ) * (warpedPoleProfile r ^ 4 *
        (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hψ_pos.le 4) hcs)
    linarith
  have hdet_pos : 0 < (1 ^ 2 + warpedPoleProfile r ^ 2 * inner ℝ v v) *
        (warpedPoleProfile r ^ 2 * inner ℝ w w) - (warpedPoleProfile r ^ 2 * inner ℝ v w) ^ 2 := by
    have halg : (1 ^ 2 + warpedPoleProfile r ^ 2 * inner ℝ v v) *
          (warpedPoleProfile r ^ 2 * inner ℝ w w) - (warpedPoleProfile r ^ 2 * inner ℝ v w) ^ 2 =
        warpedPoleProfile r ^ 2 * inner ℝ w w +
          warpedPoleProfile r ^ 4 * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) := by
      ring
    rw [halg]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hψ_pos) (real_inner_self_pos.mpr hw0))
      (mul_nonneg (pow_nonneg hψ_pos.le 4) hcs)
  rw [hU_eq, hV_eq, polar_sectional_unit_orth ha n p hu_norm v w, le_div_iff₀ hdet_pos]
  have halg2 : -(1 / 8 : ℝ) * ((1 ^ 2 + warpedPoleProfile r ^ 2 * inner ℝ v v) *
        (warpedPoleProfile r ^ 2 * inner ℝ w w) - (warpedPoleProfile r ^ 2 * inner ℝ v w) ^ 2) =
      -(1 / 8 : ℝ) * (warpedPoleProfile r ^ 2 * inner ℝ w w) +
        -(1 / 8 : ℝ) * (warpedPoleProfile r ^ 4 *
          (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)) := by
    ring
  linarith [halg2, hrad_term, hvv_term]

private lemma sectionalCurvature_warpedPole_ge_of_ne_zero {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {X Y : TangentSpace 𝓘(ℝ, ESp n) x}
    (hXY : LinearIndependent ℝ ![X, Y]) :
    -(1 / 8 : ℝ) ≤
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x X Y := by
  let cov := leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)
  let hcov := isMetricCompatible_leviCivitaConnection (M := WarpedPoleManifold n) 𝓘(ℝ, ESp n)
  change -(1 / 8 : ℝ) ≤ cov.sectionalCurvature hcov x X Y
  set a₁ := inner ℝ X (warpedPoleRadialUnit n x)
  set a₂ := inner ℝ Y (warpedPoleRadialUnit n x)
  rcases eq_or_ne a₁ 0 with ha₁ | ha₁
  · rcases eq_or_ne a₂ 0 with ha₂ | ha₂
    · linarith [sectionalCurvature_warpedPole_tangential_pos hx ha₁ ha₂ hXY]
    · rw [hcov.sectionalCurvature_comm x X Y,
        ← cov.sectionalCurvature_smul_smul hcov x Y X a₂⁻¹ 1 (inv_ne_zero ha₂) one_ne_zero,
        one_smul, ← cov.sectionalCurvature_add_smul_right hcov x (a₂⁻¹ • Y) X (-a₁)]
      refine sectionalCurvature_warpedPole_unit_orth hx _ _
        (by rw [real_inner_smul_left, inv_mul_cancel₀ ha₂])
        (by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inv_mul_cancel₀ ha₂]; ring)
        fun h0 ↦ ?_
      have := (Fintype.linearIndependent_iff.mp hXY) ![1, a₂⁻¹ * -a₁]
        (by simpa [Fin.sum_univ_two, smul_smul, one_smul, add_comm, mul_comm a₂⁻¹ a₁] using h0) 0
      norm_num at this
  · rw [← cov.sectionalCurvature_smul_smul hcov x X Y a₁⁻¹ 1 (inv_ne_zero ha₁) one_ne_zero,
      one_smul, ← cov.sectionalCurvature_add_smul_right hcov x (a₁⁻¹ • X) Y (-a₂)]
    refine sectionalCurvature_warpedPole_unit_orth hx _ _
      (by rw [real_inner_smul_left, inv_mul_cancel₀ ha₁])
      (by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inv_mul_cancel₀ ha₁]; ring)
      fun h0 ↦ ?_
    have := (Fintype.linearIndependent_iff.mp hXY) ![a₁⁻¹ * -a₂, 1]
      (by simpa [Fin.sum_univ_two, smul_smul, one_smul, add_comm, mul_comm a₁⁻¹ a₂] using h0) 1
    norm_num at this

set_option synthInstance.maxHeartbeats 400000 in
-- Typeclass synthesis for ContMDiff of curvatureTensorCLM needs extra heartbeats.
/-- Uniform global sectional curvature lower bound `-1 / 8 ≤ Sec_g(X, Y)` across all tangent
two-planes `(X, Y)` on `WarpedPoleManifold n`, including mixed radial-tangential planes and
extending across `poleOrigin n`. -/
theorem sectionalCurvature_warpedPole_ge (n : ℕ) (x : WarpedPoleManifold n)
    {X Y : TangentSpace 𝓘(ℝ, ESp n) x} (hXY : LinearIndependent ℝ ![X, Y]) :
    -(1 / 8 : ℝ) ≤
      (leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ESp n)) x X Y := by
  let cov := leviCivitaConnection 𝓘(ℝ, ESp n) (WarpedPoleManifold n)
  let hcov := isMetricCompatible_leviCivitaConnection (M := WarpedPoleManifold n) 𝓘(ℝ, ESp n)
  change -(1 / 8 : ℝ) ≤ cov.sectionalCurvature hcov x X Y
  rcases eq_or_ne x (poleOrigin n) with rfl | hx0
  · have hnum_ne : ∀ (y : WarpedPoleManifold n), y ≠ poleOrigin n →
        ∀ (U V : TangentSpace 𝓘(ℝ, ESp n) y),
          -(1 / 8 : ℝ) * (Matrix.gram ℝ ![U, V]).det ≤ inner ℝ (cov.curvatureTensor y U V V) U :=
      fun y hy U V ↦ by
        by_cases hUV : LinearIndependent ℝ ![U, V]
        · have hsec := sectionalCurvature_warpedPole_ge_of_ne_zero hy hUV
          rwa [sectionalCurvature_apply,
            le_div_iff₀ (Matrix.posDef_gram_of_linearIndependent hUV).det_pos] at hsec
        · have hdet0 : (Matrix.gram ℝ ![U, V]).det = 0 :=
            not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr hUV)
          have hnum0 : inner ℝ (cov.curvatureTensor y U V V) U = 0 := by
            by_cases hU0 : U = 0
            · subst hU0; simp
            · obtain ⟨c, hc⟩ := not_forall_not.mp ((LinearIndependent.pair_iff' hU0).not.mp hUV)
              simp only [← hc, map_smul, cov.curvatureTensor_self, LinearMap.zero_apply, smul_zero,
                inner_zero_left]
          rw [hdet0, mul_zero, hnum0]
    obtain ⟨σX, hσX, hσX0⟩ := exists_contMDiff_section_eq 𝓘(ℝ, ESp n) (ESp n) (∞ : ℕ∞ω)
      (V := TangentSpace 𝓘(ℝ, ESp n)) X
    obtain ⟨σY, hσY, hσY0⟩ := exists_contMDiff_section_eq 𝓘(ℝ, ESp n) (ESp n) (∞ : ℕ∞ω)
      (V := TangentSpace 𝓘(ℝ, ESp n)) Y
    obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_poleOrigin_ne_zero n
    let _ : NormedAddCommGroup (ESp n →L[ℝ] ESp n) := inferInstance
    let _ : NormedSpace ℝ (ESp n →L[ℝ] ESp n) := inferInstance
    let _ : NormedAddCommGroup (ESp n →L[ℝ] ESp n →L[ℝ] ESp n) := inferInstance
    let _ : NormedSpace ℝ (ESp n →L[ℝ] ESp n →L[ℝ] ESp n) := inferInstance
    let _ : NormedAddCommGroup (ESp n →L[ℝ] ESp n →L[ℝ] ESp n →L[ℝ] ESp n) := inferInstance
    let _ : NormedSpace ℝ (ESp n →L[ℝ] ESp n →L[ℝ] ESp n →L[ℝ] ESp n) := inferInstance
    have hR := cov.contMDiff_curvatureTensorCLM (V := fun z : WarpedPoleManifold n ↦
      TangentSpace 𝓘(ℝ, ESp n) z)
    have hnum_cont : ContinuousAt (fun z : WarpedPoleManifold n ↦
        inner ℝ (cov.curvatureTensor z (σX z) (σY z) (σY z)) (σX z)) (poleOrigin n) := by
      have hcd := ContMDiff.inner_bundle (IB := 𝓘(ℝ, ESp n)) (F := ESp n)
        (E := fun z : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) z) (b := id)
        (((hR.clm_bundle_apply hσX).clm_bundle_apply hσY).clm_bundle_apply hσY) hσX
      simpa only [curvatureTensorCLM_apply] using hcd.continuous.continuousAt
    have hgram_cont : ContinuousAt
        (fun z : WarpedPoleManifold n ↦ (Matrix.gram ℝ ![σX z, σY z]).det) (poleOrigin n) := by
      have hi : ∀ σ₁ σ₂ : Π z : WarpedPoleManifold n, TangentSpace 𝓘(ℝ, ESp n) z,
          ContMDiff 𝓘(ℝ, ESp n) (𝓘(ℝ, ESp n).prod 𝓘(ℝ, ESp n)) ∞ (T% σ₁) →
          ContMDiff 𝓘(ℝ, ESp n) (𝓘(ℝ, ESp n).prod 𝓘(ℝ, ESp n)) ∞ (T% σ₂) →
          ContinuousAt (fun z ↦ inner ℝ (σ₁ z) (σ₂ z)) (poleOrigin n) := fun σ₁ σ₂ h1 h2 ↦
        (ContMDiff.inner_bundle (IB := 𝓘(ℝ, ESp n)) (F := ESp n)
          (E := fun z : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) z) (b := id)
          h1 h2).continuous.continuousAt
      have hfun : (fun z : WarpedPoleManifold n ↦ (Matrix.gram ℝ ![σX z, σY z]).det) =
          fun z ↦ inner ℝ (σX z) (σX z) * inner ℝ (σY z) (σY z) -
            inner ℝ (σX z) (σY z) ^ 2 := by
        ext z
        rw [Matrix.real_det_gram_fin_two, real_inner_comm (σY z) (σX z)]
      rw [hfun]
      exact ContinuousAt.sub (ContinuousAt.mul (hi σX σX hσX hσX) (hi σY σY hσY hσY))
        ((hi σX σY hσX hσY).pow 2)
    have hge : 0 ≤ inner ℝ (cov.curvatureTensor (poleOrigin n)
          (σX (poleOrigin n)) (σY (poleOrigin n)) (σY (poleOrigin n))) (σX (poleOrigin n)) +
        (1 / 8 : ℝ) * (Matrix.gram ℝ ![σX (poleOrigin n), σY (poleOrigin n)]).det :=
      ge_of_tendsto' ((hnum_cont.add (continuousAt_const.mul hgram_cont)).tendsto.comp hy_lim)
        fun k ↦ by
          have hk := hnum_ne (y k) (hy_ne k) (σX (y k)) (σY (y k))
          dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
          linarith
    rw [hσX0, hσY0] at hge
    rw [sectionalCurvature_apply,
      le_div_iff₀ (Matrix.posDef_gram_of_linearIndependent hXY).det_pos]
    linarith
  · exact sectionalCurvature_warpedPole_ge_of_ne_zero hx0 hXY

/-- On `WarpedPoleManifold n`, `DistanceHessianComparison` also holds with sectional curvature
parameter `μ = 1 / (2√2)` on every ball `B_R(poleOrigin n)` (Remark 1.9 / Corollary 1.5
comparison). -/
theorem distanceHessianComparison_warpedPole_sectional (n : ℕ) (R : ℝ) :
    DistanceHessianComparison 𝓘(ℝ, ESp n) (poleOrigin n) R (1 / (2 * Real.sqrt 2)) := by
  refine distanceHessianComparison_of_sectionalCurvature_ge fun x _ u v huv ↦ ?_
  have hκ : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hκ]
  exact sectionalCurvature_warpedPole_ge n x huv

/-- **Corollary 1.5(i) vs. Theorem 1.4(i) comparison for Remark 1.9 (`\label{rem4}`)**:
Since `Sec_g ≥ -1 / 8 = -(1 / (2√2))²` everywhere on `WarpedPoleManifold n`, Corollary 1.5(i)
(`norm_mgradient_le_part_i_of_sectionalCurvature_ge`) also applies at `poleOrigin n` with equal
comparison and Ricci parameters `μ = κ = 1 / (2√2)`, yielding `Λ(R, 1 / (2√2), 1 / (2√2), σ_h)`,
whereas `norm_mgradient_le_part_i_warpedPole` uses `DistanceHessianComparison` with `μ = 0` to
obtain the strictly sharper scale `Λ(R, 0, 1 / (2√2), σ_h)`. -/
theorem norm_mgradient_le_part_i_warpedPole_sectional {n : ℕ} (hn : 1 ≤ n)
    {u : WarpedPoleManifold n → ℝ}
    {f : TangentBundle 𝓘(ℝ, ESp n) (WarpedPoleManifold n) → ℝ}
    {R σh m₁ m₂ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, ESp n).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, ESp n) (WarpedPoleManifold n)))
    (hfh : ∀ x ∈ Metric.ball (poleOrigin n) R, ∀ ξ : TangentSpace 𝓘(ℝ, ESp n) x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' (ESp n) x ξ)| ≤
        inner ℝ (horizontalGradient 𝓘(ℝ, ESp n) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, ESp n) 𝓘(ℝ) 1 u (Metric.ball (poleOrigin n) R))
    (hu3 : ContMDiffOn 𝓘(ℝ, ESp n) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, ESp n) u (Metric.ball (poleOrigin n) R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, ESp n) u (Metric.ball (poleOrigin n) R),
      divergence 𝓘(ℝ, ESp n) (meanCurvatureFlux 𝓘(ℝ, ESp n) u) x =
        f (TotalSpace.mk' (ESp n) x (mgradient 𝓘(ℝ, ESp n) u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ Metric.ball (poleOrigin n) R, ∀ ξ : TangentSpace 𝓘(ℝ, ESp n) x, ξ ≠ 0 →
      m₂ * ‖ξ‖ ^ (2 * θ) ≤
        f (TotalSpace.mk' (ESp n) x ξ) ^ 2 -
          m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, ESp n) f x ξ‖ ^ 2) :
    ‖mgradient 𝓘(ℝ, ESp n) u (poleOrigin n)‖ ≤
      gradConstMainI (n + 1) m₁ m₂ θ *
        geomAnalyticScale (n + 1) R (1 / (2 * Real.sqrt 2)) (1 / (2 * Real.sqrt 2)) σh ^
          (1 / (2 * θ)) := by
  have hdim : Module.finrank ℝ (ESp n) = n + 1 := finrank_euclideanSpace_fin
  have h2 : 2 ≤ Module.finrank ℝ (ESp n) := by omega
  have hκ : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmain := norm_mgradient_le_part_i_of_sectionalCurvature_ge (ρ := 1 / (2 * Real.sqrt 2))
    h2 hR (by positivity)
    (fun x _ u v huv ↦ by rw [hκ]; exact sectionalCurvature_warpedPole_ge n x huv)
    hf hfh hu1 hu3 hsol hθ hm₁ hm₂ hA1
  rwa [hdim] at hmain

end CurvatureAndAdmissibility

end Papers.arxiv_2610_24745

end
