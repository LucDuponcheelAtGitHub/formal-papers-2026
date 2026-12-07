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
public import Papers.arxiv_2610_24745.WarpedPoleMetric

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Manifold-Level Geometry and Distance Hessian Comparison for Remark 1.9

Formalizes the polar-coordinate local isometry, radial gradient, radial Hessian, and `μ = 0`
`DistanceHessianComparison` of Remark 1.9 (`\label{rem4}`) of `arXiv:2610.24745v2` on the
complete boundaryless warped-product pole manifold
`WarpedPoleManifold n = (ℝ^{n+1}, dr² + ψ(r)² g_{S^n})` (`ψ(r) = r / (1 + r²)`, built in
`WarpedPoleMetric.lean`):

1. **Polar local Riemannian isometry** `(a, b) ×_ψ S^n → WarpedPoleManifold n` (`0 < a < b`),
   radial gradient `mgradient (dist (poleOrigin n)) x = warpedPoleRadialUnit n x`, and exact
   distance Hessian formula `Hess r = (ψ'(r) / ψ(r)) (g - dr ⊗ dr)` away from `poleOrigin n`.
2. **Distance Hessian comparison with `μ = 0`**:
   `DistanceHessianComparison 𝓘(ℝ, ESp n) (poleOrigin n) R 0` for every `R : ℝ`, using the
   empty cut locus from `WarpedPoleMetric` and `ψ'(r) / ψ(r) ≤ 1 / r`.

Sectional curvature, Ricci bounds, `DistanceHessianComparison` with `μ = 1/(2√2)`, and Theorem
1.4(i) vs. Corollary 1.5(i) admissibility live in `WarpedPoleCurvature.lean`.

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

/-! ### 1. Finite-regularity instances on `WarpedPoleManifold n` -/

instance instIsManifoldOneWarpedPoleManifold (n : ℕ) :
    IsManifold 𝓘(ℝ, ESp n) 1 (WarpedPoleManifold n) :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsManifoldTwoWarpedPoleManifold (n : ℕ) :
    IsManifold 𝓘(ℝ, ESp n) 2 (WarpedPoleManifold n) :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsManifoldOneAddOneWarpedPoleManifold (n : ℕ) :
    IsManifold 𝓘(ℝ, ESp n) (1 + 1) (WarpedPoleManifold n) :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (show (1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsContMDiffRiemannianBundleOneWarpedPoleManifold (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ESp n) 1 (ESp n)
      (fun x : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsContMDiffRiemannianBundleTwoWarpedPoleManifold (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ESp n) 2 (ESp n)
      (fun x : WarpedPoleManifold n ↦ TangentSpace 𝓘(ℝ, ESp n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-! ### 2. Polar local isometry -/

section PolarIsometry

/-- `warpedPoleProfile` (`ψ(r) = r / (1 + r²)`) is `C^∞` on `ℝ`. -/
theorem contDiff_warpedPoleProfile : ContDiff ℝ ∞ warpedPoleProfile := by
  rw [show warpedPoleProfile = fun r : ℝ ↦ r / (1 + r ^ 2) from funext warpedPoleProfile_apply]
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun r ↦ by positivity

/-- `warpedPoleProfile` is strictly positive on `[a, b]` whenever `0 < a`. -/
theorem warpedPoleProfile_pos_on_Icc {a b : ℝ} (ha : 0 < a) :
    ∀ t ∈ Icc a b, 0 < warpedPoleProfile t := fun t ht ↦ by
  rw [warpedPoleProfile_apply]
  exact div_pos (lt_of_lt_of_le ha ht.1) (by positivity)

/-- Canonical polar-coordinate map `[a, b] ×_ψ S^n → WarpedPoleManifold n`, sending
`(r, θ) ↦ r • θ`. -/
def warpedPolePolarMap (a b : ℝ) (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))) :
    WarpedPoleManifold n :=
  WithMetric.toWithMetric (warpedPoleMetric n)
    (flatIccCoord a b p.ofWithMetric.1 • (p.ofWithMetric.2 : ESp n))

@[simp]
theorem warpedPoleVal_warpedPolePolarMap {a b : ℝ} {ha : 0 < a} [Fact (a < b)] {n : ℕ}
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))) :
    warpedPoleVal n (warpedPolePolarMap a b ha n p) =
      flatIccCoord a b p.ofWithMetric.1 • (p.ofWithMetric.2 : ESp n) := by
  rw [warpedPolePolarMap, warpedPoleVal_toWithMetric]

@[simp]
theorem warpedPoleRadius_warpedPolePolarMap {a b : ℝ} {ha : 0 < a} [Fact (a < b)] {n : ℕ}
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha))) :
    warpedPoleRadius n (warpedPolePolarMap a b ha n p) =
      flatIccCoord a b p.ofWithMetric.1 := by
  have ht := p.ofWithMetric.1.ofWithMetric.property
  rw [warpedPoleRadius_def, warpedPoleVal_warpedPolePolarMap, norm_smul, Real.norm_eq_abs,
    norm_eq_of_mem_sphere p.ofWithMetric.2, mul_one, flatIccCoord_def,
    abs_of_nonneg (ha.le.trans ht.1)]

/-- `warpedPolePolarMap` is `C^∞`-smooth. -/
theorem contMDiff_warpedPolePolarMap (a b : ℝ) (ha : 0 < a) [Fact (a < b)] (n : ℕ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (∞ : ℕ∞ω) (warpedPolePolarMap a b ha n) := by
  refine WithMetric.contMDiff_toWithMetric.comp ?_
  have hr : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ) (∞ : ℕ∞ω)
      (fun p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
          contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)) ↦
        flatIccCoord a b p.ofWithMetric.1) :=
    contMDiff_flatIccCoord.comp (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (∞ : ℕ∞ω)
      (fun p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
          contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)) ↦
        (p.ofWithMetric.2 : ESp n)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp WithMetric.contMDiff_ofWithMetric)
  exact hr.smul hθ

private lemma mvfderiv_polarRaw {a b : ℝ} [Fact (a < b)] (n : ℕ)
    (q : WithMetric (flatIccMetric a b) × Metric.sphere (0 : ESp n) 1)
    (w : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) q) :
    mvfderiv ((𝓡∂ 1).prod (𝓡 n))
        (fun z : WithMetric (flatIccMetric a b) × Metric.sphere (0 : ESp n) 1 ↦
          flatIccCoord a b z.1 • (z.2 : ESp n)) q w =
      NormedSpace.fromTangentSpace (flatIccCoord a b q.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) q.1 w.1) • (q.2 : ESp n) +
        flatIccCoord a b q.1 •
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) q.2 w.2 := by
  have hfc_at := (contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).mdifferentiable
    one_ne_zero q.1
  have hθ_at : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ESp n)
      ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) q.2 :=
    (contMDiff_coe_sphere (m := 1) q.2).mdifferentiableAt one_ne_zero
  have h_eq : (fun z : WithMetric (flatIccMetric a b) × Metric.sphere (0 : ESp n) 1 ↦
        flatIccCoord a b z.1 • (z.2 : ESp n)) =
      fun z ↦ (flatIccCoord a b ∘ Prod.fst) z •
        ((((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) ∘ Prod.snd) z) := rfl
  have hsmul := DFunLike.congr_fun
    (mvfderiv_fun_smul (hfc_at.comp q mdifferentiableAt_fst)
      (hθ_at.comp q mdifferentiableAt_snd)) w
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, TauCeti.mvfderiv_comp_snd_apply,
    TauCeti.mvfderiv_comp_fst_apply] at hsmul
  refine (DFunLike.congr_fun
    (congrArg (fun f ↦ mvfderiv ((𝓡∂ 1).prod (𝓡 n)) f q) h_eq) w).trans
    (hsmul.trans ?_)
  exact add_comm _ _

/-- Ambient differential formula for `warpedPolePolarMap`. -/
theorem mvfderiv_warpedPoleVal_warpedPolePolarMap (a b : ℝ) (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    (V : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (warpedPolePolarMap a b ha n p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p V) =
      NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1
            (warpedTangentEquiv p V).1) • (p.ofWithMetric.2 : ESp n) +
        flatIccCoord a b p.ofWithMetric.1 •
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n)
            p.ofWithMetric.2 (warpedTangentEquiv p V).2 := by
  let F₀ : WithMetric (flatIccMetric a b) × Metric.sphere (0 : ESp n) 1 → ESp n :=
    fun z ↦ flatIccCoord a b z.1 • (z.2 : ESp n)
  have hval_at := (contMDiff_warpedPoleVal n (k := (∞ : ℕ∞ω))).mdifferentiable (by simp)
    (warpedPolePolarMap a b ha n p)
  have hpol_at := (contMDiff_warpedPolePolarMap a b ha n).mdifferentiable (by simp) p
  have hcomp_eq : warpedPoleVal n ∘ warpedPolePolarMap a b ha n =
      F₀ ∘ WithMetric.ofWithMetric :=
    funext fun z ↦ warpedPoleVal_warpedPolePolarMap z
  let w := mfderiv ((𝓡∂ 1).prod (𝓡 n)) ((𝓡∂ 1).prod (𝓡 n)) WithMetric.ofWithMetric p V
  have hw : warpedTangentEquiv p V = w :=
    (warpedTangentEquiv_apply p V).trans (tangentSpaceProdEquiv_apply p.ofWithMetric w)
  refine (mvfderiv_comp_apply p hval_at hpol_at V).symm.trans
    ((hcomp_eq ▸ WithMetric.mvfderiv_comp_ofWithMetric_apply F₀ p V).trans
      ((mvfderiv_polarRaw n p.ofWithMetric w).trans ?_))
  rw [← hw]

private lemma fromTangentSpace_mfderiv_flatIccCoord_mul {a b : ℝ} [Fact (a < b)]
    (x : WithMetric (flatIccMetric a b)) (u v : TangentSpace (𝓡∂ 1) x) :
    NormedSpace.fromTangentSpace (flatIccCoord a b x)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x u) *
      NormedSpace.fromTangentSpace (flatIccCoord a b x)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x v) = inner ℝ u v := by
  have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv x u v
  rwa [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm] at hiso

private lemma warped_pole_polar_alg {n : ℕ} {θ dθV dθW : ESp n}
    {r φ ψ ρ_r drV drW drVW dθVW : ℝ} (hθ : ‖θ‖ = 1)
    (hθ_dθV : inner ℝ θ dθV = 0) (hθ_dθW : inner ℝ θ dθW = 0)
    (h_sph : inner ℝ dθV dθW = dθVW) (hdr : drV * drW = drVW)
    (hpsi : φ ^ 2 + r ^ 2 * ψ = 1) (hρ : r * φ = ρ_r) :
    φ ^ 2 * inner ℝ (drV • θ + r • dθV) (drW • θ + r • dθW) +
      ψ * inner ℝ (r • θ) (drV • θ + r • dθV) * inner ℝ (r • θ) (drW • θ + r • dθW) =
      drVW + ρ_r ^ 2 * dθVW := by
  have hθ1 : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hdθV_θ : inner ℝ dθV θ = 0 := by rw [real_inner_comm, hθ_dθV]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hθ1, hθ_dθV, hθ_dθW, hdθV_θ, h_sph, ← hρ]
  linear_combination drV * drW * hpsi + hdr

private lemma inner_mfderiv_warpedPolePolarMap (a b : ℝ) (ha : 0 < a) [Fact (a < b)] (n : ℕ)
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    inner ℝ
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p V)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p W) =
      inner ℝ V W := by
  rw [inner_warpedPole_eq, warpedPoleVal_warpedPolePolarMap,
    mvfderiv_warpedPoleVal_warpedPolePolarMap, mvfderiv_warpedPoleVal_warpedPolePolarMap]
  have hnorm : ‖flatIccCoord a b p.ofWithMetric.1 • (p.ofWithMetric.2 : ESp n)‖ ^ 2 =
      flatIccCoord a b p.ofWithMetric.1 ^ 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere p.ofWithMetric.2, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact (warped_pole_polar_alg
    (norm_eq_of_mem_sphere p.ofWithMetric.2)
    (inner_coe_mvfderiv_subtypeVal_sphere p.ofWithMetric.2 _)
    (inner_coe_mvfderiv_subtypeVal_sphere p.ofWithMetric.2 _)
    (inner_tangentSpace_sphere p.ofWithMetric.2 _ _).symm
    (fromTangentSpace_mfderiv_flatIccCoord_mul p.ofWithMetric.1 _ _)
    (sq_add_mul_warpedProfileAuxPsi_eq_one contDiff_warpedPolePhi warpedPolePhi_zero _)
    (warpedPoleProfile_eq_mul_phi _).symm).trans (inner_warpedIntervalSphere_eq p V W).symm

/-- For every `0 < a < b`, `warpedPolePolarMap a b ha n` is a local Riemannian isometry from
`[a, b] ×_ψ S^n` into `WarpedPoleManifold n`. -/
theorem isLocalRiemannianIsometry_warpedPolePolarMap (a b : ℝ) (ha : 0 < a) [Fact (a < b)]
    (n : ℕ) :
    IsLocalRiemannianIsometry ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n)
      (warpedPolePolarMap a b ha n) where
  contMDiff := contMDiff_warpedPolePolarMap a b ha n
  inner_mfderiv p V W := inner_mfderiv_warpedPolePolarMap a b ha n p V W
  isInvertible_mfderiv p := by
    have hinj : Function.Injective
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p) := by
      intro V W hVW
      have hsq : ‖V - W‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_mfderiv_warpedPolePolarMap a b ha n p,
          map_sub, hVW, sub_self, inner_zero_left]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hfin : Module.finrank ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n p)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) =
        Module.finrank ℝ (ESp n)
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      ring
    let e := LinearEquiv.ofBijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    refine ⟨{ toLinearEquiv := e
              continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
              continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, ?_⟩
    ext v
    rfl

private lemma polar_unit_mvfderiv_alg {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) {y : E} {θ : F} {dr r : ℝ}
    (hdr : dr = 1) (hy : y = 0) :
    dr • θ + r • L y = θ := by
  rw [hdr, hy, map_zero, smul_zero, add_zero, one_smul]

private lemma warped_inner_u_zero_alg {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {x₁ y₁ u : E₁} {x₂ y₂ : E₂} {c iv : ℝ}
    (h1 : y₁ = u) (h2 : y₂ = 0) (heq : iv = inner ℝ x₁ y₁ + c * inner ℝ x₂ y₂) :
    inner ℝ x₁ u = iv := by
  rw [heq, h1, h2, inner_zero_right, mul_zero, add_zero]

private lemma eq_smul_of_finrank_one_inner {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] (h1d : Module.finrank ℝ E₁ = 1)
    {u x : E₁} (hu : ‖u‖ = 1) {r : ℝ} (hr : inner ℝ x u = r) :
    x = r • u := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d x
  rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hr
  rw [← hc, hr]

private lemma inner_smul_unit_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {x y : E} {a b : ℝ} (hx : x = a • u) (hy : y = b • u) :
    inner ℝ x y = a * b := by
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one]

/-- Polar preimage and unit radial tangent lift on `[a, b] ×_ψ S^n` for any point `x ≠ 0`
with `a ≤ warpedPoleRadius n x ≤ b`. -/
theorem exists_warpedPolePolarMap_preimage {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) {a b : ℝ} (ha : 0 < a) [Fact (a < b)]
    (har : a ≤ warpedPoleRadius n x) (hrb : warpedPoleRadius n x ≤ b) :
    ∃ p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
        contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)),
      warpedPolePolarMap a b ha n p = x ∧
      flatIccCoord a b p.ofWithMetric.1 = warpedPoleRadius n x ∧
      ∃ u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1,
        ‖u‖ = 1 ∧
        NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1 u) = 1 ∧
        mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
          ((warpedTangentEquiv p).symm (u, 0)) =
            warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p) := by
  have hx0 : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx
  let r := warpedPoleRadius n x
  have hxnorm : ‖warpedPoleVal n x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  let θ : Metric.sphere (0 : ESp n) 1 :=
    ⟨‖warpedPoleVal n x‖⁻¹ • warpedPoleVal n x, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hxnorm]⟩
  let p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)) :=
    WithMetric.toWithMetric _ (flatIccClamp (a := a) (b := b) r, θ)
  have hcoord : flatIccCoord a b p.ofWithMetric.1 = r :=
    flatIccCoord_flatIccClamp ⟨har, hrb⟩
  have hp_eq : warpedPolePolarMap a b ha n p = x := by
    apply warpedPoleVal_injective n
    rw [warpedPoleVal_warpedPolePolarMap, hcoord]
    dsimp only [p, θ, r]
    rw [warpedPoleRadius_def, smul_smul, mul_inv_cancel₀ hxnorm, one_smul]
  let u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1 :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1).inverse
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (flatIccCoord a b p.ofWithMetric.1)).symm 1)
  have hinv := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).isInvertible_mfderiv
    p.ofWithMetric.1
  have hu_apply : NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1 u) = 1 := by
    dsimp only [u]
    rw [hinv.self_apply_inverse, ContinuousLinearEquiv.apply_symm_apply]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        ← (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv
          p.ofWithMetric.1 u u,
        inner_tangentSpace_vectorSpace, hu_apply]
      norm_num
    nlinarith [norm_nonneg u]
  refine ⟨p, hp_eq, hcoord, u, hu_norm, hu_apply, ?_⟩
  have hsymm := (warpedTangentEquiv p).apply_symm_apply (u, 0)
  have hdr1 : NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1
        (warpedTangentEquiv p ((warpedTangentEquiv p).symm (u, 0))).1) = 1 :=
    (congrArg (fun z ↦ NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1 z))
      (congrArg Prod.fst hsymm)).trans hu_apply
  have hmv' : mvfderiv 𝓘(ℝ, ESp n) (warpedPoleVal n) (warpedPolePolarMap a b ha n p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
        ((warpedTangentEquiv p).symm (u, 0))) = (p.ofWithMetric.2 : ESp n) :=
    (mvfderiv_warpedPoleVal_warpedPolePolarMap a b ha n p _).trans
      (polar_unit_mvfderiv_alg
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) p.ofWithMetric.2).toLinearMap
        hdr1 (congrArg Prod.snd hsymm))
  apply injective_mvfderiv_warpedPoleVal n (warpedPolePolarMap a b ha n p)
  refine hmv'.trans ?_
  rw [hp_eq, mvfderiv_warpedPoleVal_warpedPoleRadialUnit]

/-- Polar-coordinate reduction away from `poleOrigin n`: to prove a property at `x ≠ poleOrigin n`,
it suffices to prove it at `warpedPolePolarMap a b ha n p` for every `0 < a < b`. -/
theorem with_warpedPolePolarMap {n : ℕ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n)
    (P : WarpedPoleManifold n → Prop)
    (hP : ∀ {a b : ℝ} (ha : 0 < a) [Fact (a < b)]
      (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
        contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
      (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1),
      ‖u‖ = 1 →
      NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1 u) = 1 →
      mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
        ((warpedTangentEquiv p).symm (u, 0)) =
          warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p) →
      P (warpedPolePolarMap a b ha n p)) :
    P x := by
  have hr_pos : 0 < warpedPoleRadius n x := warpedPoleRadius_pos_of_ne_zero hx
  have ha : 0 < warpedPoleRadius n x / 2 := half_pos hr_pos
  have : Fact (warpedPoleRadius n x / 2 < warpedPoleRadius n x + 1) := ⟨by linarith⟩
  obtain ⟨p, hp_eq, _, u, hu_norm, hu_apply, hu_eq⟩ :=
    exists_warpedPolePolarMap_preimage (b := warpedPoleRadius n x + 1) hx ha
      (by linarith) (by linarith)
  exact hp_eq ▸ hP ha p u hu_norm hu_apply hu_eq

/-- First-factor component of a polar tangent vector equals its radial inner product along `u`. -/
theorem inner_polar_fst_eq_radial {a b : ℝ} {ha : 0 < a} [Fact (a < b)] {n : ℕ}
    (p : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
      contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)))
    (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1) (hu_norm : ‖u‖ = 1)
    (hu_eq : mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p
      ((warpedTangentEquiv p).symm (u, 0)) =
        warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p))
    (V : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    (warpedTangentEquiv p V).1 =
      inner ℝ (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p V)
        (warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p)) • u := by
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  have hsymm := (warpedTangentEquiv p).apply_symm_apply (u, 0)
  have hiso_u : inner ℝ (warpedTangentEquiv p V).1 u =
      inner ℝ (mfderiv ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) (warpedPolePolarMap a b ha n) p V)
        (warpedPoleRadialUnit n (warpedPolePolarMap a b ha n p)) :=
    warped_inner_u_zero_alg (congrArg Prod.fst hsymm) (congrArg Prod.snd hsymm)
      ((congrArg (inner ℝ _) hu_eq.symm).trans
        ((hiso.inner_mfderiv p V _).trans (inner_warpedIntervalSphere_eq p V _)))
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) p.ofWithMetric.1) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  exact eq_smul_of_finrank_one_inner h1d hu_norm hiso_u

/-- Sequence of non-pole points converging to `poleOrigin n`. -/
theorem exists_tendsto_poleOrigin_ne_zero (n : ℕ) :
    ∃ y : ℕ → WarpedPoleManifold n, (∀ k, y k ≠ poleOrigin n) ∧
      Tendsto y atTop (𝓝 (poleOrigin n)) := by
  let e₀ : ESp n := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : ℕ → WarpedPoleManifold n := fun k ↦ warpedPoleRay n e₀ ((k : ℝ) + 1)⁻¹
  refine ⟨y, fun k hk ↦ ?_, ?_⟩
  · have hrad := congrArg (warpedPoleRadius n) hk
    rw [warpedPoleRadius_def, warpedPoleVal_warpedPoleRay, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), warpedPoleRadius_poleOrigin] at hrad
    exact (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne' hrad
  · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun k : ℕ ↦ warpedPoleRay n e₀ ((k : ℝ) + 1)⁻¹) atTop
        (𝓝 (warpedPoleRay n e₀ 0)) :=
      ((contMDiff_warpedPoleRay n e₀ (k := (∞ : ℕ∞ω))).continuous.tendsto 0).comp h0
    simpa only [y, warpedPoleRay_zero] using hlim

end PolarIsometry

/-! ### 3. Radial gradient, Hessian, and `DistanceHessianComparison ... 0` -/

section DistanceHessian

/-- Smoothness of `warpedPoleRadius n` (hence of `dist (poleOrigin n)`) away from `poleOrigin n`. -/
theorem contMDiffAt_warpedPoleRadius_of_ne_zero {n : ℕ} {x : WarpedPoleManifold n}
    (hx : x ≠ poleOrigin n) :
    ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) (∞ : ℕ∞ω) (warpedPoleRadius n) x := by
  have hx0 : warpedPoleVal n x ≠ 0 := mt warpedPoleVal_eq_zero_iff.mp hx
  have heq : warpedPoleRadius n = fun y ↦ Real.sqrt (‖warpedPoleVal n y‖ ^ 2) :=
    funext fun y ↦ by rw [warpedPoleRadius_def, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  have hpos : 0 < ‖warpedPoleVal n x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hsq : ContMDiff 𝓘(ℝ, ESp n) 𝓘(ℝ) (∞ : ℕ∞ω) (fun y ↦ ‖warpedPoleVal n y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_warpedPoleVal n)
  exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hsq x)

private lemma radial_comp_warpedPolePolarMap_eq {a b : ℝ} (ha : 0 < a) [Fact (a < b)] {n : ℕ}
    {g : ℝ → ℝ} {f : WarpedPoleManifold n → ℝ}
    (hf_eq : ∀ y, y ≠ poleOrigin n → f y = g (warpedPoleRadius n y)) :
    f ∘ warpedPolePolarMap a b ha n = fun q ↦ g (flatIccCoord a b q.ofWithMetric.1) := by
  funext q
  have hq_pos : 0 < warpedPoleRadius n (warpedPolePolarMap a b ha n q) := by
    rw [warpedPoleRadius_warpedPolePolarMap, flatIccCoord_def]
    exact lt_of_lt_of_le ha q.ofWithMetric.1.ofWithMetric.property.1
  have hq_ne : warpedPolePolarMap a b ha n q ≠ poleOrigin n := fun h0 ↦ by
    rw [h0, warpedPoleRadius_poleOrigin] at hq_pos
    exact lt_irrefl 0 hq_pos
  rw [Function.comp_apply, hf_eq _ hq_ne, warpedPoleRadius_warpedPolePolarMap]

/-- Riemannian gradient of a radial function `f(y) = g(r(y))` away from `poleOrigin n`. -/
theorem mgradient_radial_warpedPole_of_ne_zero {n : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {f : WarpedPoleManifold n → ℝ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n)
    (hf_md : MDifferentiableAt 𝓘(ℝ, ESp n) 𝓘(ℝ) f x)
    (hf_eq : ∀ y, y ≠ poleOrigin n → f y = g (warpedPoleRadius n y)) :
    mgradient 𝓘(ℝ, ESp n) f x = deriv g (warpedPoleRadius n x) • warpedPoleRadialUnit n x := by
  revert hf_md
  refine with_warpedPolePolarMap hx
    (fun y ↦ MDifferentiableAt 𝓘(ℝ, ESp n) 𝓘(ℝ) f y →
      mgradient 𝓘(ℝ, ESp n) f y = deriv g (warpedPoleRadius n y) • warpedPoleRadialUnit n y)
    fun {a b} ha [Fact (a < b)] p u hu_norm hu_apply hu_eq hf_md' ↦ ?_
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  rw [← hiso.mfderiv_mgradient_comp hf_md', radial_comp_warpedPolePolarMap_eq ha hf_eq]
  have hm := mgradient_radial_warpedIntervalSphere p (hg _)
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) p.ofWithMetric.1) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d
    (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1)
  have hc_eq : c = deriv g (flatIccCoord a b p.ofWithMetric.1) := by
    have hiso_c := isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)
    have hi := hiso_c.inner_mfderiv p.ofWithMetric.1
      (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1) u
    rw [hiso_c.mfderiv_mgradient_comp (hg _).mdifferentiableAt] at hi
    have hRHS : inner ℝ (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1) u = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hu_symm : mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) p.ofWithMetric.1 u =
        (NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)).symm 1 := by
      apply (NormedSpace.fromTangentSpace (flatIccCoord a b p.ofWithMetric.1)).injective
      rw [hu_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hRHS, hu_symm, inner_mgradient, mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, fderiv_apply_one_eq_deriv] at hi
    exact hi.symm
  have hgrad_p : mgradient ((𝓡∂ 1).prod (𝓡 n))
      (fun q : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
          contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)) ↦
        g (flatIccCoord a b q.ofWithMetric.1)) p =
      deriv g (flatIccCoord a b p.ofWithMetric.1) • (warpedTangentEquiv p).symm (u, 0) := by
    apply (warpedTangentEquiv p).injective
    rw [hm, map_smul, ContinuousLinearEquiv.apply_symm_apply, ← hc, hc_eq]
    exact Prod.ext rfl (smul_zero _).symm
  rw [hgrad_p, map_smul, hu_eq, warpedPoleRadius_warpedPolePolarMap]

/-- Away from `poleOrigin n`, `∇(dist (poleOrigin n)) x = warpedPoleRadialUnit n x`. -/
theorem mgradient_dist_poleOrigin_eq {n : ℕ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n) :
    mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x = warpedPoleRadialUnit n x := by
  have hdist_cd : ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) (∞ : ℕ∞ω) (dist (poleOrigin n)) x := by
    rw [show dist (poleOrigin n) = warpedPoleRadius n from funext (dist_poleOrigin_eq_radius n)]
    exact contMDiffAt_warpedPoleRadius_of_ne_zero hx
  have hgrad := mgradient_radial_warpedPole_of_ne_zero (g := id) differentiable_id hx
    (hdist_cd.mdifferentiableAt (by simp)) fun y _ ↦ dist_poleOrigin_eq_radius n y
  rwa [deriv_id, one_smul] at hgrad

private lemma hessian_radial_alg {g ρ : ℝ → ℝ} {r₀ r₁ iv0 iv1 iv2 vr wr : ℝ} (hr : r₁ = r₀)
    (hρ : ρ r₀ ≠ 0) (h1 : iv1 = vr * wr) (hVW : iv0 = iv1 + ρ r₀ ^ 2 * iv2) :
    deriv (deriv g) r₀ * iv1 + ρ r₀ * deriv ρ r₀ * deriv g r₀ * iv2 =
      deriv (deriv g) r₁ * vr * wr +
        (deriv ρ r₁ / ρ r₁) * deriv g r₁ * (iv0 - vr * wr) := by
  subst hr
  subst h1
  field_simp [hρ]
  linear_combination -deriv ρ r₁ * deriv g r₁ * hVW

/-- Riemannian Hessian of a radial function `f(y) = g(r(y))` away from `poleOrigin n`. -/
theorem hessian_radial_warpedPole_of_ne_zero {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {f : WarpedPoleManifold n → ℝ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n)
    (hf_md : ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) 2 f x)
    (hf_eq : ∀ y, y ≠ poleOrigin n → f y = g (warpedPoleRadius n y))
    (X Y : TangentSpace 𝓘(ℝ, ESp n) x) :
    hessian 𝓘(ℝ, ESp n) f x X Y =
      deriv (deriv g) (warpedPoleRadius n x) *
          inner ℝ X (warpedPoleRadialUnit n x) *
          inner ℝ Y (warpedPoleRadialUnit n x) +
        (deriv warpedPoleProfile (warpedPoleRadius n x) /
            warpedPoleProfile (warpedPoleRadius n x)) *
          deriv g (warpedPoleRadius n x) *
          (inner ℝ X Y -
            inner ℝ X (warpedPoleRadialUnit n x) *
              inner ℝ Y (warpedPoleRadialUnit n x)) := by
  revert hf_md X Y
  refine with_warpedPolePolarMap hx
    (fun y ↦ ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) 2 f y →
      ∀ X' Y' : TangentSpace 𝓘(ℝ, ESp n) y,
        hessian 𝓘(ℝ, ESp n) f y X' Y' =
          deriv (deriv g) (warpedPoleRadius n y) *
              inner ℝ X' (warpedPoleRadialUnit n y) *
              inner ℝ Y' (warpedPoleRadialUnit n y) +
            (deriv warpedPoleProfile (warpedPoleRadius n y) /
                warpedPoleProfile (warpedPoleRadius n y)) *
              deriv g (warpedPoleRadius n y) *
              (inner ℝ X' Y' -
                inner ℝ X' (warpedPoleRadialUnit n y) *
                  inner ℝ Y' (warpedPoleRadialUnit n y)))
    fun {a b} ha [Fact (a < b)] p u hu_norm _ hu_eq hf_md' X' Y' ↦ ?_
  let _ : IsContMDiffRiemannianBundle ((𝓡∂ 1).prod (𝓡 n)) 1
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n))
      (fun q : WithMetric (warpedIntervalSphereMetric a b n warpedPoleProfile
          contDiff_warpedPoleProfile (warpedPoleProfile_pos_on_Icc ha)) ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 n)) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_warpedPolePolarMap a b ha n
  obtain ⟨V, rfl⟩ := hiso.mfderiv_surjective p X'
  obtain ⟨W, rfl⟩ := hiso.mfderiv_surjective p Y'
  have hV1 := inner_polar_fst_eq_radial p u hu_norm hu_eq V
  have hW1 := inner_polar_fst_eq_radial p u hu_norm hu_eq W
  have h1 := inner_smul_unit_eq hu_norm hV1 hW1
  have hVW := (hiso.inner_mfderiv p V W).trans (inner_warpedIntervalSphere_eq p V W)
  have hψ_ne : warpedPoleProfile (flatIccCoord a b p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]
    exact (warpedPoleProfile_pos_on_Icc ha _ p.ofWithMetric.1.ofWithMetric.property).ne'
  refine (hiso.hessian_comp hf_md' V W).symm.trans ?_
  refine (congrFun (congrFun
    (congrArg (fun φ ↦ hessian ((𝓡∂ 1).prod (𝓡 n)) φ p)
      (radial_comp_warpedPolePolarMap_eq ha hf_eq)) V) W).trans ?_
  exact (hessian_radial_warpedIntervalSphere hg p V W).trans
    (hessian_radial_alg (warpedPoleRadius_warpedPolePolarMap p) hψ_ne h1 hVW)

/-- Exact radial distance Hessian formula on `WarpedPoleManifold n` away from `poleOrigin n`:
`Hess r(X, Y) = (ψ'(r) / ψ(r)) (⟪X, Y⟫ - ⟪X, ∇r⟫ ⟪Y, ∇r⟫)`. -/
theorem hessian_dist_poleOrigin_eq {n : ℕ} {x : WarpedPoleManifold n} (hx : x ≠ poleOrigin n)
    (X Y : TangentSpace 𝓘(ℝ, ESp n) x) :
    hessian 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x X Y =
      (deriv warpedPoleProfile (dist (poleOrigin n) x) /
          warpedPoleProfile (dist (poleOrigin n) x)) *
        (inner ℝ X Y -
          inner ℝ X (mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x) *
            inner ℝ Y (mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x)) := by
  have hdist_cd : ContMDiffAt 𝓘(ℝ, ESp n) 𝓘(ℝ) 2 (dist (poleOrigin n)) x := by
    rw [show dist (poleOrigin n) = warpedPoleRadius n from funext (dist_poleOrigin_eq_radius n)]
    exact (contMDiffAt_warpedPoleRadius_of_ne_zero hx).of_le (by simp)
  have hhess := hessian_radial_warpedPole_of_ne_zero (g := id) contDiff_id hx hdist_cd
    (fun y _ ↦ dist_poleOrigin_eq_radius n y) X Y
  have hd1 : deriv id (warpedPoleRadius n x) = 1 := deriv_id _
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (warpedPoleRadius n x) = 0 := by
    rw [deriv_id', deriv_const]
  rw [hd1, hd2, zero_mul, zero_mul, zero_add, mul_one, ← dist_poleOrigin_eq_radius n x,
    ← mgradient_dist_poleOrigin_eq hx] at hhess
  exact hhess

/-- On `WarpedPoleManifold n`, `DistanceHessianComparison` holds with parameter `μ = 0` on every
ball `B_R(poleOrigin n)`. -/
theorem distanceHessianComparison_warpedPole_zero (n : ℕ) (R : ℝ) :
    DistanceHessianComparison 𝓘(ℝ, ESp n) (poleOrigin n) R 0 := by
  rw [distanceHessianComparison_iff]
  refine ⟨fun x hx X ↦ ?_, fun q hq ↦ (cutLocus_warpedPole_eq_empty n ▸ hq.2).elim⟩
  have hx_ne : x ≠ poleOrigin n := fun h ↦ hx.2 (Or.inl h)
  have hr_pos : 0 < dist (poleOrigin n) x := dist_pos.mpr hx_ne.symm
  have hgrad_norm : ‖mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x‖ = 1 := by
    rw [mgradient_dist_poleOrigin_eq hx_ne, norm_warpedPoleRadialUnit hx_ne]
  have hcs : 0 ≤ ‖X‖ ^ 2 - inner ℝ (mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x) X ^ 2 := by
    have h := real_inner_mul_inner_self_le (mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x) X
    rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hgrad_norm, one_pow, one_mul] at h
    exact sub_nonneg.mpr h
  rw [hessian_dist_poleOrigin_eq hx_ne X X, real_inner_self_eq_norm_sq,
    real_inner_comm (mgradient 𝓘(ℝ, ESp n) (dist (poleOrigin n)) x) X, ← sq]
  exact mul_le_mul_of_nonneg_right (warpedPoleProfile_logDeriv_le hr_pos) hcs

end DistanceHessian

end Papers.arxiv_2610_24745

end
