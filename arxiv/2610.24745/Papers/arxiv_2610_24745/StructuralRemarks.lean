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

public import PaperLib.Geometry.Riemannian.WarpedClosedBall
public import Papers.arxiv_2610_24745.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Structural Conditions, Asymptotic Scales, and Warped-Ball Comparison

Formalization of the geometric and analytic remarks on structural conditions, Euclidean scale
rates, and warped-product profile analysis in `arXiv:2610.24745v2` (*Interior gradient estimates
for mean curvature equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu), under
standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- `principalOp_dist_eq`, `DistanceHessianComparison.laplaceBeltrami_dist_le`:
  principal-operator contraction `ℒ r = Δr - Hess r(∇u, ∇u) / W²` and its Laplacian trace bound
  `Δr ≤ (n - 1) c_μ(r)` away from `{p} ∪ Cut(p)`.
- `horizBound_zero_of_inner_nonneg`, `euclideanMixedRHS`, `euclideanMixedRHS_def`,
  `euclideanMixedRHS_apply`, `continuous_euclideanMixedRHS`, `contMDiffOn_euclideanMixedRHS`,
  `horizontalGradient_euclideanMixedRHS`, `horizontalGradient_euclideanMixedRHS_ne_zero`,
  `inner_horizontalGradient_euclideanMixedRHS_self`, `verticalGradient_euclideanMixedRHS`,
  `sq_sub_mul_norm_verticalGradient_sq_euclideanMixedRHS_ge`,
  `exists_euclideanSpace_mixedRHS_witness`, `euclideanMixedRHS_param_pos`,
  `euclideanMixedRHS_regularity`, `euclideanMixedRHS_horizontalGradient`,
  `euclideanMixedRHS_structA1`:
  directionality of the horizontal growth bound (`σ_h = 0` admissible whenever
  `⟪∇^h f(x, ξ), ξ⟫ ≥ 0` even when `∇^h f ≠ 0`) and verification on the non-autonomous Euclidean
  nonlinearity `f(x, ξ) = c ‖ξ‖ + λ ⟪x, ξ⟫` over `B_R(0)`.
- `radialTangentRHS`, `radialTangentRHS_apply`, `radialTangentRHS_reduction`,
  `radialTangentRHS_power_structA1`, `radialTangentRHS_imcf_structA1`,
  `radialTangentRHS_logPow_quotient_le`, `radialTangentRHS_logPow_structA2`,
  `radialTangentRHS_logPow_structA3`, `radialTangentRHS_sublinear_structA4`:
  general Sasaki reduction for fibre-norm radial nonlinearities `f(x, ξ) = Φ(‖ξ‖)` and
  verification of structural regimes `(A1)`–`(A4)` for `c t^θ`, `c √(1 + t²)`,
  `c log^θ(1 + t²)`, and `c t / √(1 + t²)`.
- `geomAnalyticScale_euclidean_zero`, `max_inv_sq_inv_le_xu2026`,
  `max_inv_sq_inv_lt_xu2026`, `isLittleO_rpow_five_twelfths_half`,
  `not_isLittleO_rpow_five_twelfths_third`:
  Euclidean scale comparison `max(R⁻², R⁻¹) ≤ max(R⁻², R⁻²/³)` and strict separation between
  `o(R^{1/2})` and `o(R^{1/3})` entire oscillation growth rates.
- `warpedPoleProfile`, `warpedPoleProfile_apply`, `isSmoothWarpedBallProfile_warpedPoleProfile`,
  `warpedPoleProfile_logDeriv`, `warpedPoleProfile_logDeriv_le`,
  `warpedPoleProfile_radialCurvature`, `warpedPoleProfile_radialCurvature_ge`,
  `warpedPoleProfile_radialCurvature_sqrt_seven`, `warpedPoleProfile_tangentialCurvature`,
  `warpedPoleProfile_tangentialCurvature_pos`, `cutoffScale_warpedPole_eq`,
  `cutoffScale_warpedPole_strict_lt`, `geomAnalyticScale_warpedPole_strict_lt`:
  smooth warped-ball profile `ψ(r) = r / (1 + r²)` on `WarpedClosedBall` and its 1D curvature,
  logarithmic-derivative, and scale comparison calculations (see `WarpedPoleManifold.lean` for
  the full complete boundaryless warped-manifold realization and Theorem 1.4 instantiation).

## Source correspondence

- `mean_curvature_equation.tex` (`arXiv:2610.24745v2`):
  - Remark 1.7 (`\label{rem2}`):
    - Item (1): `principalOp_dist_eq`, `DistanceHessianComparison.laplaceBeltrami_dist_le`.
    - Item (2): `horizBound_zero_of_inner_nonneg`, `euclideanMixedRHS`,
      `euclideanMixedRHS_param_pos`, `euclideanMixedRHS_regularity`,
      `euclideanMixedRHS_horizontalGradient`, `euclideanMixedRHS_structA1`,
      `exists_euclideanSpace_mixedRHS_witness`.
    - Item (3): `radialTangentRHS`, `radialTangentRHS_reduction`,
      `radialTangentRHS_power_structA1`, `radialTangentRHS_imcf_structA1`,
      `radialTangentRHS_logPow_quotient_le`, `radialTangentRHS_logPow_structA2`,
      `radialTangentRHS_logPow_structA3`, `radialTangentRHS_sublinear_structA4`.
  - Remark 1.8 (`\label{rem3}`): `geomAnalyticScale_euclidean_zero`, `max_inv_sq_inv_le_xu2026`,
    `max_inv_sq_inv_lt_xu2026`, `isLittleO_rpow_five_twelfths_half`,
    `not_isLittleO_rpow_five_twelfths_third`.
  - Remark 1.9 (`\label{rem4}`, 1D profile & scale bounds; manifold geometry in
    `WarpedPoleManifold.lean`): `warpedPoleProfile`, `isSmoothWarpedBallProfile_warpedPoleProfile`,
    `warpedPoleProfile_logDeriv`, `warpedPoleProfile_logDeriv_le`,
    `warpedPoleProfile_radialCurvature`, `warpedPoleProfile_radialCurvature_ge`,
    `warpedPoleProfile_radialCurvature_sqrt_seven`, `warpedPoleProfile_tangentialCurvature`,
    `warpedPoleProfile_tangentialCurvature_pos`, `cutoffScale_warpedPole_eq`,
    `cutoffScale_warpedPole_strict_lt`, `geomAnalyticScale_warpedPole_strict_lt`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
  TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Distance contraction identity and Laplacian trace bound -/

section DistanceContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Principal-operator contraction identity on the Riemannian distance function `dist p`:
`ℒ(dist p)(x) = Δ(dist p)(x) - Hess(dist p)(x)(∇u(x), ∇u(x)) / W(x)²`. -/
theorem principalOp_dist_eq (u : M → ℝ) (p x : M) :
    principalOp I u (dist p) x =
      laplaceBeltrami I (dist p) x -
        hessian I (dist p) x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 2 :=
  principalOp_def I u (dist p) x

variable {I}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma sum_inner_sq_tangent_basis {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- Trace consequence of `DistanceHessianComparison`: at any point
`x ∈ B_R(p) \ ({p} ∪ Cut(p))` where `‖∇(dist p)(x)‖ = 1`, taking the trace over an orthonormal
frame gives `Δ(dist p)(x) ≤ (n - 1) c_μ(dist p x)`. -/
theorem DistanceHessianComparison.laplaceBeltrami_dist_le {p : M} {R μ : ℝ}
    (hcomp : DistanceHessianComparison I p R μ) {x : M}
    (hx : x ∈ Metric.ball p R \ ({p} ∪ cutLocus I M p))
    (hgrad : ‖mgradient I (dist p) x‖ = 1) :
    laplaceBeltrami I (dist p) x ≤
      ((Module.finrank ℝ E : ℝ) - 1) * comparisonCot μ (dist p x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast TauCeti.finrank_tangentSpace (I := I) x
  have hnorm_sum : ∑ i, ‖b i‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by
    simp_rw [b.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard]
  have hgrad_sum : ∑ i, inner ℝ (mgradient I (dist p) x) (b i) ^ 2 = 1 := by
    rw [sum_inner_sq_tangent_basis b, hgrad, one_pow]
  rw [laplaceBeltrami_eq_sum_hessian I (dist p) x b]
  calc
    ∑ i, hessian I (dist p) x (b i) (b i)
        ≤ ∑ i, comparisonCot μ (dist p x) *
            (‖b i‖ ^ 2 - inner ℝ (mgradient I (dist p) x) (b i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcomp.hessian_dist_le hx (b i)
    _ = comparisonCot μ (dist p x) *
          ∑ i, (‖b i‖ ^ 2 - inner ℝ (mgradient I (dist p) x) (b i) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
    _ = ((Module.finrank ℝ E : ℝ) - 1) * comparisonCot μ (dist p x) := by
          rw [Finset.sum_sub_distrib, hnorm_sum, hgrad_sum, mul_comm]

end DistanceContraction

/-! ### 2. Horizontal growth directionality and non-autonomous Euclidean model -/

section HorizontalDirectionality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Because the horizontal structural condition bounds only the radial component
`⟪∇^h f(x, ξ), ξ⟫`, nonnegativity `0 ≤ ⟪∇^h f(x, ξ), ξ⟫` suffices for `σ_h = 0` to be
admissible even when `∇^h f(x, ξ) ≠ 0`. -/
theorem horizBound_zero_of_inner_nonneg (f : TangentBundle I M → ℝ) (x : M)
    (ξ : TangentSpace I x) (h : 0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ) :
    -(0 : ℝ) * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ := by
  simpa only [neg_zero, zero_mul] using h

end HorizontalDirectionality

section EuclideanMixedModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Euclidean mixed right-hand side** `f_{c, λ}(x, ξ) = c ‖ξ‖ + λ ⟪x, ξ⟫` on `TE`. -/
def euclideanMixedRHS (c lam : ℝ) (v : TangentBundle 𝓘(ℝ, E) E) : ℝ :=
  c * ‖v.2‖ + lam * inner ℝ v.proj (NormedSpace.fromTangentSpace v.proj v.2)

omit [FiniteDimensional ℝ E] in
theorem euclideanMixedRHS_def (c lam : ℝ) (v : TangentBundle 𝓘(ℝ, E) E) :
    euclideanMixedRHS c lam v =
      c * ‖v.2‖ + lam * inner ℝ v.proj (NormedSpace.fromTangentSpace v.proj v.2) := by
  rw [euclideanMixedRHS]

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem euclideanMixedRHS_apply (c lam : ℝ) (x : E) (ξ : TangentSpace 𝓘(ℝ, E) x) :
    euclideanMixedRHS c lam (TotalSpace.mk' E x ξ) =
      c * ‖ξ‖ + lam * inner ℝ x (NormedSpace.fromTangentSpace x ξ) := by
  rw [euclideanMixedRHS_def]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_inner_pos_tangent :
    ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) E ↦
        inner ℝ v.proj (NormedSpace.fromTangentSpace v.proj v.2)) := fun v ↦ by
  have hchart : ContMDiffAt (𝓘(ℝ, E).tangent) 𝓘(ℝ, E × E) ∞
      (extChartAt (𝓘(ℝ, E).tangent) v) v :=
    contMDiffAt_extChartAt' (mem_chart_source (ModelProd E E) v)
  refine ((contDiff_inner (𝕜 := ℝ) (E := E)).contMDiff.contMDiffAt.comp v
    hchart).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  simp only [Function.comp_apply, FiberBundle.extChartAt, PartialEquiv.trans_apply,
    PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq, extChartAt_model_space_eq_id,
    OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
    trivializationAt_model_space_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_tangentSpace_norm {x : E} {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun η : TangentSpace 𝓘(ℝ, E) x ↦ ‖η‖) ((1 / ‖ξ‖) • innerSL ℝ ξ) ξ := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hcomp : HasFDerivAt (fun η : TangentSpace 𝓘(ℝ, E) x ↦ Real.sqrt (‖η‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)) ξ :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_hasFDerivAt ξ
      (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  rw [show (fun η : TangentSpace 𝓘(ℝ, E) x ↦ Real.sqrt (‖η‖ ^ 2)) = fun η ↦ ‖η‖ from
    funext fun η ↦ Real.sqrt_sq (norm_nonneg η), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Y ↦ ?_)
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

omit [FiniteDimensional ℝ E] in
/-- `euclideanMixedRHS c lam` is continuous on the entire tangent bundle `TE`. -/
theorem continuous_euclideanMixedRHS (c lam : ℝ) :
    Continuous (euclideanMixedRHS (E := E) c lam) := by
  rw [funext (euclideanMixedRHS_def (E := E) c lam)]
  exact (continuous_const.mul continuous_fiberNorm).add
    (continuous_const.mul contMDiff_inner_pos_tangent.continuous)

omit [FiniteDimensional ℝ E] in
/-- `euclideanMixedRHS c lam` is `C^∞` on the slit tangent bundle `TE \ 0_E`. -/
theorem contMDiffOn_euclideanMixedRHS (c lam : ℝ) :
    ContMDiffOn (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞ (euclideanMixedRHS (E := E) c lam)
      (slitTangentBundle 𝓘(ℝ, E) E) := by
  rw [funext (euclideanMixedRHS_def (E := E) c lam)]
  exact (contMDiffOn_const.mul (contMDiffOn_fiberNorm (n := ∞))).add
    (contMDiffOn_const.mul contMDiff_inner_pos_tangent.contMDiffOn)

/-- **Horizontal gradient of `euclideanMixedRHS`:** for `ξ ≠ 0`, `∇^h f_{c, λ}(x, ξ) = λ • ξ`. -/
theorem horizontalGradient_euclideanMixedRHS (c lam : ℝ) (x : E)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ = lam • ξ := by
  have hf_mdiff := mdifferentiableAt_of_contMDiffOn_slitTangentBundle
    ((contMDiffOn_euclideanMixedRHS (E := E) c lam).of_le (by simp)) hξ
  apply (NormedSpace.fromTangentSpace x).injective
  rw [fromTangentSpace_horizontalGradient_model_space hf_mdiff, map_smul]
  let ξ₀ : E := NormedSpace.fromTangentSpace x ξ
  have hslice : (fun y : E ↦ euclideanMixedRHS c lam
      (TotalSpace.mk' E y ((NormedSpace.fromTangentSpace y).symm ξ₀))) =
      fun y : E ↦ c * ‖ξ₀‖ + lam * inner ℝ y ξ₀ := funext fun y ↦ by
    rw [euclideanMixedRHS_apply, norm_tangentSpace_vectorSpace]; simp
  rw [hslice]
  have hlin : HasFDerivAt (fun y : E ↦ inner ℝ y ξ₀) (innerSL ℝ ξ₀) x := by
    rw [show (fun y : E ↦ inner ℝ y ξ₀) = fun y : E ↦ (innerSL ℝ ξ₀) y from
      funext fun y ↦ real_inner_comm ξ₀ y]
    exact (innerSL ℝ ξ₀).hasFDerivAt
  have hfd : HasFDerivAt (fun y : E ↦ c * ‖ξ₀‖ + lam * inner ℝ y ξ₀)
      (0 + lam • innerSL ℝ ξ₀) x :=
    (hasFDerivAt_const (c * ‖ξ₀‖) x).add (hlin.const_smul lam)
  have hgrad : HasGradientAt (fun y : E ↦ c * ‖ξ₀‖ + lam * inner ℝ y ξ₀) (lam • ξ₀) x := by
    rw [HasGradientAt, HasGradientAtFilter]
    exact hfd.congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by
      simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- When `lam ≠ 0` and `ξ ≠ 0`, `horizontalGradient` of `euclideanMixedRHS c lam` is nonzero. -/
theorem horizontalGradient_euclideanMixedRHS_ne_zero {c lam : ℝ} (hlam : lam ≠ 0) (x : E)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ ≠ 0 := by
  rw [horizontalGradient_euclideanMixedRHS c lam x hξ]; exact smul_ne_zero hlam hξ

/-- Pairing `horizontalGradient` of `euclideanMixedRHS c lam` with `ξ` gives `lam * ‖ξ‖ ^ 2`. -/
theorem inner_horizontalGradient_euclideanMixedRHS_self (c lam : ℝ) (x : E)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    inner ℝ (horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ) ξ = lam * ‖ξ‖ ^ 2 := by
  rw [horizontalGradient_euclideanMixedRHS c lam x hξ, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- **Vertical gradient of `euclideanMixedRHS`:** for `ξ ≠ 0`,
`∇^v f_{c, λ}(x, ξ) = (c / ‖ξ‖) • ξ + λ • fromTangentSpace_x⁻¹ x`. -/
theorem verticalGradient_euclideanMixedRHS (c lam : ℝ) (x : E)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    verticalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ =
      (c / ‖ξ‖) • ξ + lam • (NormedSpace.fromTangentSpace x).symm x := by
  let x_tan : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm x
  have hslice : (fun η : TangentSpace 𝓘(ℝ, E) x ↦
      euclideanMixedRHS c lam (TotalSpace.mk' E x η)) =
      fun η : TangentSpace 𝓘(ℝ, E) x ↦ c * ‖η‖ + lam * inner ℝ x_tan η := funext fun η ↦ by
    rw [euclideanMixedRHS_apply]
    exact congrArg (c * ‖η‖ + lam * ·) (inner_tangentSpace_vectorSpace x_tan η).symm
  have hfd : HasFDerivAt
      (fun η : TangentSpace 𝓘(ℝ, E) x ↦ c * ‖η‖ + lam * inner ℝ x_tan η)
      (c • ((1 / ‖ξ‖) • innerSL ℝ ξ) + lam • innerSL ℝ x_tan) ξ :=
    ((hasFDerivAt_tangentSpace_norm hξ).const_smul c).add
      ((innerSL ℝ x_tan).hasFDerivAt.const_smul lam)
  symm; rw [eq_verticalGradient_iff]; intro Y
  change inner ℝ ((c / ‖ξ‖) • ξ + lam • x_tan) Y =
    fderiv ℝ (fun η : TangentSpace 𝓘(ℝ, E) x ↦
      euclideanMixedRHS c lam (TotalSpace.mk' E x η)) ξ Y
  rw [hslice, hfd.fderiv]
  simp only [inner_add_left, real_inner_smul_left, add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]; ring

/-- **Quantitative structural lower bound on `Metric.ball 0 R`:** if `0 ≤ lam`, `lam * R ≤ c`,
`0 ≤ m₁`, `‖x‖ < R`, and `ξ ≠ 0`, then
`f_{c, λ}(x, ξ)² - m₁ ‖ξ‖² ‖∇^v f_{c, λ}(x, ξ)‖² ≥ ((c - λ R)² - m₁ (c + λ R)²) ‖ξ‖²`. -/
theorem sq_sub_mul_norm_verticalGradient_sq_euclideanMixedRHS_ge
    {c lam R m₁ : ℝ} (hlam : 0 ≤ lam) (hc : lam * R ≤ c) (hm₁ : 0 ≤ m₁)
    {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    ((c - lam * R) ^ 2 - m₁ * (c + lam * R) ^ 2) * ‖ξ‖ ^ 2 ≤
      (euclideanMixedRHS c lam (TotalSpace.mk' E x ξ)) ^ 2 -
        m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ‖ ^ 2 := by
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hxR
  have hc_nonneg : 0 ≤ c := (mul_nonneg hlam hR.le).trans hc
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hcs : -(R * ‖ξ‖) ≤ inner ℝ x (NormedSpace.fromTangentSpace x ξ) :=
    neg_le_of_abs_le <| (abs_real_inner_le_norm x _).trans <| by
      rw [← norm_tangentSpace_vectorSpace]
      exact mul_le_mul_of_nonneg_right hxR.le hξ_pos.le
  have hf_lo : (c - lam * R) * ‖ξ‖ ≤ euclideanMixedRHS c lam (TotalSpace.mk' E x ξ) := by
    rw [euclideanMixedRHS_apply]; nlinarith
  have hf_sq : (c - lam * R) ^ 2 * ‖ξ‖ ^ 2 ≤
      (euclideanMixedRHS c lam (TotalSpace.mk' E x ξ)) ^ 2 :=
    (by ring : (c - lam * R) ^ 2 * ‖ξ‖ ^ 2 = ((c - lam * R) * ‖ξ‖) ^ 2).trans_le <|
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc) hξ_pos.le) hf_lo 2
  have hv_norm : ‖verticalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ‖ ≤ c + lam * R := by
    rw [verticalGradient_euclideanMixedRHS c lam x hξ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hc_nonneg, abs_of_pos hξ_pos, div_mul_cancel₀ _ hξ_pos.ne',
      abs_of_nonneg hlam, norm_tangentSpace_vectorSpace]
    simp only [ContinuousLinearEquiv.apply_symm_apply]; nlinarith
  have hv_sq := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
  linarith [hf_sq, mul_le_mul_of_nonneg_left hv_sq (mul_nonneg hm₁ (sq_nonneg ‖ξ‖))]

/-- **Concrete multi-dimensional Euclidean witness (`n ≥ 2`):** on `EuclideanSpace ℝ (Fin n)` with
`2 ≤ n`, there exist a smooth nonlinearity `f` on `slitTangentBundle` (continuous on the whole
tangent bundle) and a nonzero tangent vector `(0, ξ)` over `Metric.ball 0 1` at which `∇^h f ≠ 0`,
`⟪∇^h f(x, η), η⟫ > 0`, and `f(x, η)² - (1 / 16) ‖η‖² ‖∇^v f(x, η)‖² ≥ 3 ‖η‖²` simultaneously on
all of `slitTangentOver 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Metric.ball 0 1)`. -/
theorem exists_euclideanSpace_mixedRHS_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ,
      Continuous f ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent) 𝓘(ℝ) ∞ f
        (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) ∧
      (∃ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)),
        ξ ≠ 0 ∧
        horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f 0 ξ ≠ 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ η : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, η ≠ 0 →
          0 < inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x η) η ∧
          3 * ‖η‖ ^ 2 ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x η) ^ 2 -
            (1 / 16 : ℝ) * ‖η‖ ^ 2 *
              ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x η‖ ^ 2) := by
  let E_n := EuclideanSpace ℝ (Fin n)
  refine ⟨euclideanMixedRHS (E := E_n) 3 1,
    continuous_euclideanMixedRHS 3 1, contMDiffOn_euclideanMixedRHS 3 1, ?_, ?_⟩
  · have hn0 : 0 < n := by omega
    let e₀ : E_n := EuclideanSpace.single ⟨0, hn0⟩ (1 : ℝ)
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have h1 : e₀.ofLp ⟨0, hn0⟩ = 0 := by rw [h0]; rfl
      simp [e₀] at h1
    let ξ : TangentSpace 𝓘(ℝ, E_n) (0 : E_n) := (NormedSpace.fromTangentSpace (0 : E_n)).symm e₀
    have hξ : ξ ≠ 0 := by simpa [ξ] using he₀
    exact ⟨ξ, hξ, horizontalGradient_euclideanMixedRHS_ne_zero one_ne_zero 0 hξ⟩
  · intro x hx η hη
    refine ⟨?_, ?_⟩
    · rw [inner_horizontalGradient_euclideanMixedRHS_self 3 1 x hη, one_mul]
      exact sq_pos_of_pos (norm_pos_iff.mpr hη)
    · have hbd := sq_sub_mul_norm_verticalGradient_sq_euclideanMixedRHS_ge
        (c := 3) (lam := 1) (R := 1) (m₁ := 1 / 16)
        (by norm_num) (by norm_num) (by norm_num) hx hη
      linarith

/-- Positivity of `m₂ = (c - λ R)² - m₁ (c + λ R)²` in the parameter regime `0 < R`, `0 < λ`,
`λ R < c`, and `0 < m₁ < ((c - λ R) / (c + λ R))²`. -/
theorem euclideanMixedRHS_param_pos (c lam R m₁ : ℝ) (hR : 0 < R) (hlam : 0 < lam)
    (hc : lam * R < c) (hm₁_lt : m₁ < ((c - lam * R) / (c + lam * R)) ^ 2) :
    0 < (c - lam * R) ^ 2 - m₁ * (c + lam * R) ^ 2 := by
  have hsum_pos : 0 < c + lam * R := by nlinarith
  have hsq_pos : 0 < (c + lam * R) ^ 2 := sq_pos_of_pos hsum_pos
  have hmul : m₁ * (c + lam * R) ^ 2 < (c - lam * R) ^ 2 := by
    rw [div_pow, lt_div_iff₀ hsq_pos] at hm₁_lt
    exact hm₁_lt
  linarith

omit [FiniteDimensional ℝ E] in
/-- Regularity of the non-autonomous Euclidean nonlinearity `f(x, ξ) = c ‖ξ‖ + λ ⟪x, ξ⟫`:
continuous on the whole tangent bundle and `C^∞` on the slit tangent bundle `TE \ 0_E`. -/
theorem euclideanMixedRHS_regularity (c lam : ℝ) :
    Continuous (euclideanMixedRHS (E := E) c lam) ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (euclideanMixedRHS (E := E) c lam)
        (slitTangentBundle 𝓘(ℝ, E) E) :=
  ⟨continuous_euclideanMixedRHS c lam, contMDiffOn_euclideanMixedRHS c lam⟩

/-- On a Euclidean space `E`, `f(x, ξ) = c ‖ξ‖ + λ ⟪x, ξ⟫` with `0 < λ` and `ξ ≠ 0` has nonzero
horizontal gradient `∇^h f(x, ξ) = λ • ξ ≠ 0` while satisfying `0 ≤ ⟪∇^h f(x, ξ), ξ⟫`, so
`σ_h = 0` is admissible. -/
theorem euclideanMixedRHS_horizontalGradient {c lam : ℝ} (hlam : 0 < lam) (x : E)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ = lam • ξ ∧
      horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ ≠ 0 ∧
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ) ξ := by
  refine ⟨horizontalGradient_euclideanMixedRHS c lam x hξ,
    horizontalGradient_euclideanMixedRHS_ne_zero hlam.ne' x hξ, ?_⟩
  rw [inner_horizontalGradient_euclideanMixedRHS_self c lam x hξ]
  exact mul_nonneg hlam.le (sq_nonneg _)

/-- Verification of structural condition `(A1)` with `θ = 1` on `Metric.ball (0 : E) R` for
`f(x, ξ) = c ‖ξ‖ + λ ⟪x, ξ⟫` when `0 < R`, `0 < λ`, `λ R < c`, and `0 < m₁`. -/
theorem euclideanMixedRHS_structA1 {c lam R m₁ : ℝ} (hlam : 0 < lam) (hc : lam * R < c)
    (hm₁_pos : 0 < m₁) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {ξ : TangentSpace 𝓘(ℝ, E) x} (hξ : ξ ≠ 0) :
    ((c - lam * R) ^ 2 - m₁ * (c + lam * R) ^ 2) * ‖ξ‖ ^ 2 ≤
      (euclideanMixedRHS c lam (TotalSpace.mk' E x ξ)) ^ 2 -
        m₁ * ‖ξ‖ ^ 2 *
          ‖verticalGradient 𝓘(ℝ, E) (euclideanMixedRHS c lam) x ξ‖ ^ 2 :=
  sq_sub_mul_norm_verticalGradient_sq_euclideanMixedRHS_ge hlam.le hc.le hm₁_pos.le hx hξ

end EuclideanMixedModel

/-! ### 3. Fibre-norm radial models `f(x, ξ) = Φ(‖ξ‖)` -/

section RadialTangentModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fibre-norm radial tangent-bundle nonlinearity `(x, ξ) ↦ Φ(‖ξ‖)` on `TM`. -/
def radialTangentRHS (Φ : ℝ → ℝ) (v : TangentBundle I M) : ℝ :=
  Φ ‖v.2‖

theorem radialTangentRHS_def (Φ : ℝ → ℝ) (v : TangentBundle I M) :
    radialTangentRHS I Φ v = Φ ‖v.2‖ := by
  rfl

variable {I}

@[simp, grind =]
theorem radialTangentRHS_apply (Φ : ℝ → ℝ) (x : M) (ξ : TangentSpace I x) :
    radialTangentRHS I Φ (TotalSpace.mk' E x ξ) = Φ ‖ξ‖ := by
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma differentiableAt_of_contDiffOn_Ioi {Φ : ℝ → ℝ} (hΦ1 : ContDiffOn ℝ 1 Φ (Ioi 0))
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ Φ t :=
  (hΦ1.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero

/-- General Sasaki gradient reduction for radial tangent-norm nonlinearities `f(x, ξ) = Φ(‖ξ‖)`:
if `Φ ∈ C([0, ∞)) ∩ C¹((0, ∞))`, then `f ∈ C⁰(TM) ∩ C¹(TM \ 0_M)`, `∇^h f = 0`,
`∇^v f(x, ξ) = (Φ'(‖ξ‖) / ‖ξ‖) • ξ`, and `‖∇^v f(x, ξ)‖ = |Φ'(‖ξ‖)|` for every `ξ ≠ 0`. -/
theorem radialTangentRHS_reduction {Φ : ℝ → ℝ} (hΦ0 : ContinuousOn Φ (Ici 0))
    (hΦ1 : ContDiffOn ℝ 1 Φ (Ioi 0)) :
    Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        verticalGradient I (radialTangentRHS I Φ) x ξ = (deriv Φ ‖ξ‖ / ‖ξ‖) • ξ ∧
        ‖verticalGradient I (radialTangentRHS I Φ) x ξ‖ = |deriv Φ ‖ξ‖| := by
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨Manifold.continuous_comp_fiberNorm hΦ0,
    Manifold.contMDiffOn_comp_fiberNorm (n := 1) hΦ1, fun x ξ hξ ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ Φ ‖ξ‖ :=
    differentiableAt_of_contDiffOn_Ioi hΦ1 (norm_pos_iff.mpr hξ)
  exact ⟨Manifold.horizontalGradient_comp_fiberNorm_eq_zero hξ hdiff,
    Manifold.verticalGradient_comp_fiberNorm hξ hdiff,
    Manifold.norm_verticalGradient_comp_fiberNorm hξ hdiff⟩

private lemma deriv_power_radial {c θ t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ c * s ^ θ) t = c * (θ * t ^ (θ - 1)) :=
  ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c).deriv

/-- Power profile `Φ(t) = c t^θ` (`0 < c`, `0 < θ`, `0 < m₁ < 1 / θ²`): satisfies regularity,
`∇^h f = 0`, and global structural condition `(A1)` on `TM \ 0_M` with
`m₂ = c² (1 - m₁ θ²) > 0`. -/
theorem radialTangentRHS_power_structA1 {c θ m₁ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hm₁_lt : m₁ < 1 / θ ^ 2) :
    let Φ : ℝ → ℝ := fun t ↦ c * t ^ θ
    let m₂ : ℝ := c ^ 2 * (1 - m₁ * θ ^ 2)
    0 < m₂ ∧
      Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        m₂ * ‖ξ‖ ^ (2 * θ) ≤
          (radialTangentRHS I Φ (TotalSpace.mk' E x ξ)) ^ 2 -
            m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I (radialTangentRHS I Φ) x ξ‖ ^ 2 := by
  intro Φ m₂
  have hm₂ : 0 < m₂ := by
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    have hmul : m₁ * θ ^ 2 < 1 := (lt_div_iff₀ hθ2).mp hm₁_lt
    exact mul_pos (sq_pos_of_pos hc) (by linarith)
  have hΦ0 : ContinuousOn Φ (Ici 0) :=
    (continuous_const.mul (Real.continuous_rpow_const hθ.le)).continuousOn
  have hΦ1 : ContDiffOn ℝ 1 Φ (Ioi 0) := fun t ht ↦
    ((contDiffAt_const (n := 1)).mul
      (Real.contDiffAt_rpow_const_of_ne (n := 1)
        (ne_of_gt (mem_Ioi.mp ht)))).contDiffWithinAt
  obtain ⟨hcont, hsmooth, hred⟩ := radialTangentRHS_reduction (I := I) (M := M) hΦ0 hΦ1
  refine ⟨hm₂, hcont, hsmooth, fun x ξ hξ ↦ ?_⟩
  obtain ⟨hh, _, hv_norm⟩ := hred x ξ hξ
  refine ⟨hh, ?_⟩
  set t : ℝ := ‖ξ‖
  have ht : 0 < t := norm_pos_iff.mpr hξ
  have hd : deriv Φ t = c * (θ * t ^ (θ - 1)) := deriv_power_radial ht
  have htr : t * t ^ (θ - 1) = t ^ θ := by
    calc
      t * t ^ (θ - 1) = t ^ (1 : ℝ) * t ^ (θ - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (θ - 1)) := (Real.rpow_add ht 1 (θ - 1)).symm
      _ = t ^ θ := by ring_nf
  have habs_mul : t * |deriv Φ t| = c * θ * t ^ θ := by
    rw [hd, abs_of_pos (mul_pos hc (mul_pos hθ (Real.rpow_pos_of_pos ht _)))]
    calc
      t * (c * (θ * t ^ (θ - 1))) = c * θ * (t * t ^ (θ - 1)) := by ring
      _ = c * θ * t ^ θ := by rw [htr]
  have hpow : (t ^ θ) ^ 2 = t ^ (2 * θ) := by
    rw [← Real.rpow_natCast (t ^ θ) 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat, mul_comm]
  rw [radialTangentRHS_apply, hv_norm]
  change m₂ * t ^ (2 * θ) ≤ (Φ t) ^ 2 - m₁ * t ^ 2 * |deriv Φ t| ^ 2
  calc
    m₂ * t ^ (2 * θ) = c ^ 2 * (1 - m₁ * θ ^ 2) * (t ^ θ) ^ 2 := by rw [← hpow]
    _ = (c * t ^ θ) ^ 2 - m₁ * (c * θ * t ^ θ) ^ 2 := by ring
    _ = (Φ t) ^ 2 - m₁ * (t * |deriv Φ t|) ^ 2 := by rw [← habs_mul]
    _ ≤ (Φ t) ^ 2 - m₁ * t ^ 2 * |deriv Φ t| ^ 2 := by rw [mul_pow]; ring_nf; exact le_rfl

private lemma deriv_imcf_radial (c t : ℝ) :
    deriv (fun s : ℝ ↦ c * Real.sqrt (1 + s ^ 2)) t = c * t / Real.sqrt (1 + t ^ 2) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t |>.pow 2).const_add (1 : ℝ)
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ c * Real.sqrt (1 + s ^ 2))
      (c * ((2 * t) / (2 * Real.sqrt (1 + t ^ 2)))) t :=
    (h1.sqrt hpos).const_mul c
  rw [hd.deriv]
  have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hsq]

/-- Inverse-mean-curvature elliptic regularization profile `Φ(t) = c √(1 + t²)`
(`0 < c`, `0 < m₁ < 1`): satisfies regularity, `∇^h f = 0`, and global structural condition
`(A1)` on `TM \ 0_M` with `θ = 1` and `m₂ = c² (1 - m₁) > 0`. -/
theorem radialTangentRHS_imcf_structA1 {c m₁ : ℝ} (hc : 0 < c) (hm₁_pos : 0 < m₁)
    (hm₁_lt : m₁ < 1) :
    let Φ : ℝ → ℝ := fun t ↦ c * Real.sqrt (1 + t ^ 2)
    let m₂ : ℝ := c ^ 2 * (1 - m₁)
    0 < m₂ ∧
      Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        m₂ * ‖ξ‖ ^ (2 * (1 : ℝ)) ≤
          (radialTangentRHS I Φ (TotalSpace.mk' E x ξ)) ^ 2 -
            m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I (radialTangentRHS I Φ) x ξ‖ ^ 2 := by
  intro Φ m₂
  have hm₂ : 0 < m₂ := mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hm₁_lt)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity)
  obtain ⟨hcont, hsmooth, hred⟩ := radialTangentRHS_reduction (I := I) (M := M)
    hΦ_cd.continuous.continuousOn ((hΦ_cd.of_le (by simp)).contDiffOn (s := Ioi 0))
  refine ⟨hm₂, hcont, hsmooth, fun x ξ hξ ↦ ?_⟩
  obtain ⟨hh, _, hv_norm⟩ := hred x ξ hξ
  refine ⟨hh, ?_⟩
  set t : ℝ := ‖ξ‖
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hd : deriv Φ t = c * t / Real.sqrt (1 + t ^ 2) := deriv_imcf_radial c t
  have hΦ_sq : (Φ t) ^ 2 = c ^ 2 * (1 + t ^ 2) := by
    dsimp only [Φ]; rw [mul_pow, Real.sq_sqrt hden_pos.le]
  have hd_sq : |deriv Φ t| ^ 2 = c ^ 2 * t ^ 2 / (1 + t ^ 2) := by
    rw [sq_abs, hd, div_pow, mul_pow, Real.sq_sqrt hden_pos.le]
  have hrpow : t ^ (2 * (1 : ℝ)) = t ^ 2 := by norm_num
  rw [radialTangentRHS_apply, hv_norm]
  change m₂ * t ^ (2 * (1 : ℝ)) ≤ (Φ t) ^ 2 - m₁ * t ^ 2 * |deriv Φ t| ^ 2
  rw [hrpow, hΦ_sq, hd_sq]
  dsimp only [m₂]
  have hmul_le : m₁ * t ^ 2 * (c ^ 2 * t ^ 2 / (1 + t ^ 2)) ≤ m₁ * t ^ 2 * c ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg c]
  nlinarith [sq_nonneg c, sq_nonneg t]

private lemma deriv_logPow_radial {c θ t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ c * Real.log (1 + s ^ 2) ^ θ) t =
      c * (θ * Real.log (1 + t ^ 2) ^ (θ - 1) * (2 * t / (1 + t ^ 2))) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t |>.pow 2).const_add (1 : ℝ)
  have hpos1 : (1 + t ^ 2) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t :=
    h1.log hpos1
  have hL_pos : 0 < Real.log (1 + t ^ 2) := Real.log_pos (by nlinarith)
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ θ) (θ * Real.log (1 + t ^ 2) ^ (θ - 1))
      (Real.log (1 + t ^ 2)) :=
    Real.hasDerivAt_rpow_const (Or.inl hL_pos.ne')
  exact ((hp.comp t hlog).const_mul c).deriv

private lemma logPow_radial_regularity {c θ : ℝ} (hθ : 0 < θ) :
    let Φ : ℝ → ℝ := fun t ↦ c * Real.log (1 + t ^ 2) ^ θ
    ContinuousOn Φ (Ici 0) ∧ ContDiffOn ℝ 1 Φ (Ioi 0) := by
  intro Φ
  have hlog_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.log (1 + t ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).log fun t ↦ by positivity
  refine ⟨(continuous_const.mul
    ((Real.continuous_rpow_const hθ.le).comp hlog_cd.continuous)).continuousOn, fun t ht ↦ ?_⟩
  have hL_pos : 0 < Real.log (1 + t ^ 2) := Real.log_pos (by nlinarith [mem_Ioi.mp ht])
  exact ((contDiffAt_const (n := 1)).mul
    ((Real.contDiffAt_rpow_const_of_ne (n := 1) hL_pos.ne').comp t
      ((hlog_cd.of_le (by simp)).contDiffAt (x := t)))).contDiffWithinAt

/-- Fundamental logarithmic quotient bound for `Φ(t) = c log^θ(1 + t²)` (`0 < c`, `0 < θ`,
`0 < t`): `(1 + t²) log(1 + t²) |Φ'(t)|² / Φ(t)² = 4 θ² t² / ((1 + t²) log(1 + t²)) ≤ 4 θ²`. -/
theorem radialTangentRHS_logPow_quotient_le {c θ t : ℝ} (hc : 0 < c) (hθ : 0 < θ) (ht : 0 < t) :
    let Φ : ℝ → ℝ := fun s ↦ c * Real.log (1 + s ^ 2) ^ θ
    ((1 + t ^ 2) * Real.log (1 + t ^ 2) * |deriv Φ t| ^ 2) / (Φ t) ^ 2 =
        (4 * θ ^ 2 * t ^ 2) / ((1 + t ^ 2) * Real.log (1 + t ^ 2)) ∧
      (4 * θ ^ 2 * t ^ 2) / ((1 + t ^ 2) * Real.log (1 + t ^ 2)) ≤ 4 * θ ^ 2 := by
  intro Φ
  set L : ℝ := Real.log (1 + t ^ 2)
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hL_pos : 0 < L := Real.log_pos (by nlinarith)
  have hd : deriv Φ t = c * (θ * L ^ (θ - 1) * (2 * t / (1 + t ^ 2))) := deriv_logPow_radial ht
  have hL_mul : L * L ^ (θ - 1) = L ^ θ := by
    calc
      L * L ^ (θ - 1) = L ^ (1 : ℝ) * L ^ (θ - 1) := by rw [Real.rpow_one]
      _ = L ^ (1 + (θ - 1)) := (Real.rpow_add hL_pos 1 (θ - 1)).symm
      _ = L ^ θ := by ring_nf
  have hL_rel : L * (L ^ (θ - 1)) ^ 2 = L ^ θ * L ^ (θ - 1) := by
    calc
      L * (L ^ (θ - 1)) ^ 2 = (L * L ^ (θ - 1)) * L ^ (θ - 1) := by ring
      _ = L ^ θ * L ^ (θ - 1) := by rw [hL_mul]
  have hΦ_sq : (Φ t) ^ 2 = c ^ 2 * L * (L ^ θ * L ^ (θ - 1)) := by
    dsimp only [Φ]
    calc
      (c * L ^ θ) ^ 2 = c ^ 2 * (L ^ θ * L ^ θ) := by ring
      _ = c ^ 2 * (L ^ θ * (L * L ^ (θ - 1))) := by rw [hL_mul]
      _ = c ^ 2 * L * (L ^ θ * L ^ (θ - 1)) := by ring
  have hd_sq : |deriv Φ t| ^ 2 =
      c ^ 2 * θ ^ 2 * (L ^ (θ - 1)) ^ 2 * (4 * t ^ 2 / (1 + t ^ 2) ^ 2) := by
    rw [sq_abs, hd]; field_simp [hden_pos.ne']; ring
  have hc_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hL_pow_ne : L ^ θ * L ^ (θ - 1) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne'
  refine ⟨?_, ?_⟩
  · rw [hd_sq, hΦ_sq]
    have hnum : (1 + t ^ 2) * L *
        (c ^ 2 * θ ^ 2 * (L ^ (θ - 1)) ^ 2 * (4 * t ^ 2 / (1 + t ^ 2) ^ 2)) =
        (c ^ 2 * L ^ θ * L ^ (θ - 1)) * (4 * θ ^ 2 * t ^ 2) / (1 + t ^ 2) := by
      calc
        (1 + t ^ 2) * L *
            (c ^ 2 * θ ^ 2 * (L ^ (θ - 1)) ^ 2 * (4 * t ^ 2 / (1 + t ^ 2) ^ 2))
            = c ^ 2 * θ ^ 2 * (L * (L ^ (θ - 1)) ^ 2) *
                ((1 + t ^ 2) * (4 * t ^ 2 / (1 + t ^ 2) ^ 2)) := by ring
        _ = c ^ 2 * θ ^ 2 * (L ^ θ * L ^ (θ - 1)) *
              ((1 + t ^ 2) * (4 * t ^ 2 / (1 + t ^ 2) ^ 2)) := by rw [hL_rel]
        _ = (c ^ 2 * L ^ θ * L ^ (θ - 1)) * (4 * θ ^ 2 * t ^ 2) / (1 + t ^ 2) := by
              field_simp [hden_pos.ne']
    rw [hnum]
    field_simp [hc_ne, hL_pos.ne', hL_pow_ne, hden_pos.ne']
  · have hlog_lb : t ^ 2 / (1 + t ^ 2) ≤ L := by
      have h1 := Real.one_sub_inv_le_log_of_pos hden_pos
      have hid : 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) := by field_simp [hden_pos.ne']; ring
      rwa [hid] at h1
    have hmul : t ^ 2 ≤ (1 + t ^ 2) * L := by
      linarith [(div_le_iff₀ hden_pos).mp hlog_lb,
        show L * (1 + t ^ 2) = (1 + t ^ 2) * L from mul_comm _ _]
    rw [div_le_iff₀ (mul_pos hden_pos hL_pos)]
    nlinarith [sq_nonneg θ]

/-- Superlinear logarithmic profile `Φ(t) = c log^θ(1 + t²)` (`0 < c`, `1 < θ`,
`0 < m₁ < 1 / (4 θ²)`): satisfies regularity, `∇^h f = 0`, and global structural condition
`(A2)` on `TM \ 0_M` with `m₂ = c² (1 - 4 m₁ θ²) > 0` and `m₃ = c`. -/
theorem radialTangentRHS_logPow_structA2 {c θ m₁ : ℝ} (hc : 0 < c) (hθ : 1 < θ)
    (hm₁_pos : 0 < m₁) (hm₁_lt : m₁ < 1 / (4 * θ ^ 2)) :
    let Φ : ℝ → ℝ := fun t ↦ c * Real.log (1 + t ^ 2) ^ θ
    let m₂ : ℝ := c ^ 2 * (1 - 4 * m₁ * θ ^ 2)
    0 < m₂ ∧
      Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤
          (radialTangentRHS I Φ (TotalSpace.mk' E x ξ)) ^ 2 -
            m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) *
              ‖verticalGradient I (radialTangentRHS I Φ) x ξ‖ ^ 2 ∧
        |radialTangentRHS I Φ (TotalSpace.mk' E x ξ)| ≤ c * Real.log (1 + ‖ξ‖ ^ 2) ^ θ := by
  intro Φ m₂
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hm₂ : 0 < m₂ := by
    have h4 : 0 < 4 * θ ^ 2 := by positivity
    have hmul : 4 * m₁ * θ ^ 2 < 1 := by
      have h := (lt_div_iff₀ h4).mp hm₁_lt
      linarith
    exact mul_pos (sq_pos_of_pos hc) (by linarith)
  obtain ⟨hΦ0, hΦ1⟩ := logPow_radial_regularity (c := c) hθ_pos
  obtain ⟨hcont, hsmooth, hred⟩ := radialTangentRHS_reduction (I := I) (M := M) hΦ0 hΦ1
  refine ⟨hm₂, hcont, hsmooth, fun x ξ hξ ↦ ?_⟩
  obtain ⟨hh, _, hv_norm⟩ := hred x ξ hξ
  set t : ℝ := ‖ξ‖
  have ht : 0 < t := norm_pos_iff.mpr hξ
  set L : ℝ := Real.log (1 + t ^ 2)
  have hL_pos : 0 < L := Real.log_pos (by nlinarith)
  have hΦ_pos : 0 < Φ t := mul_pos hc (Real.rpow_pos_of_pos hL_pos _)
  obtain ⟨hq_eq, hq_le⟩ := radialTangentRHS_logPow_quotient_le hc hθ_pos ht
  have hnum_le : (1 + t ^ 2) * L * |deriv Φ t| ^ 2 ≤ 4 * θ ^ 2 * (Φ t) ^ 2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos hΦ_pos), hq_eq]
    exact hq_le
  have hpow : (L ^ θ) ^ 2 = L ^ (2 * θ) := by
    rw [← Real.rpow_natCast (L ^ θ) 2, ← Real.rpow_mul hL_pos.le, Nat.cast_ofNat, mul_comm]
  refine ⟨hh, ?_, ?_⟩
  · rw [radialTangentRHS_apply, hv_norm]
    change m₂ * L ^ (2 * θ) ≤ (Φ t) ^ 2 - m₁ * (1 + t ^ 2) * L * |deriv Φ t| ^ 2
    have h1 : m₁ * (1 + t ^ 2) * L * |deriv Φ t| ^ 2 ≤ m₁ * (4 * θ ^ 2 * (Φ t) ^ 2) := by
      calc
        m₁ * (1 + t ^ 2) * L * |deriv Φ t| ^ 2
            = m₁ * ((1 + t ^ 2) * L * |deriv Φ t| ^ 2) := by ring
        _ ≤ m₁ * (4 * θ ^ 2 * (Φ t) ^ 2) := mul_le_mul_of_nonneg_left hnum_le hm₁_pos.le
    rw [← hpow]
    dsimp only [Φ, m₂] at h1 ⊢
    nlinarith
  · rw [radialTangentRHS_apply]
    change |Φ t| ≤ c * L ^ θ
    rw [abs_of_pos hΦ_pos]

/-- Subcritical logarithmic profile `Φ(t) = c log^θ(1 + t²)` (`0 < c`, `0 < θ ≤ 1`): satisfies
regularity, `∇^h f = 0`, and global structural condition `(A3)` on `TM \ 0_M` with `m₁ = c`. -/
theorem radialTangentRHS_logPow_structA3 {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    let Φ : ℝ → ℝ := fun t ↦ c * Real.log (1 + t ^ 2) ^ θ
    Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        |radialTangentRHS I Φ (TotalSpace.mk' E x ξ)| = c * Real.log (1 + ‖ξ‖ ^ 2) ^ θ := by
  intro Φ
  obtain ⟨hΦ0, hΦ1⟩ := logPow_radial_regularity (c := c) hθ
  obtain ⟨hcont, hsmooth, hred⟩ := radialTangentRHS_reduction (I := I) (M := M) hΦ0 hΦ1
  refine ⟨hcont, hsmooth, fun x ξ hξ ↦ ?_⟩
  obtain ⟨hh, _, _⟩ := hred x ξ hξ
  have hL_pos : 0 < Real.log (1 + ‖ξ‖ ^ 2) :=
    Real.log_pos (by nlinarith [norm_pos_iff.mpr hξ])
  refine ⟨hh, ?_⟩
  rw [radialTangentRHS_apply]
  exact abs_of_pos (mul_pos hc (Real.rpow_pos_of_pos hL_pos _))

private lemma deriv_sublinear_radial (c t : ℝ) :
    deriv (fun s : ℝ ↦ c * s / Real.sqrt (1 + s ^ 2)) t =
      c / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t |>.pow 2).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t :=
    h1.sqrt hden_pos.ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ c * s / Real.sqrt (1 + s ^ 2))
      ((c * Real.sqrt (1 + t ^ 2) - c * t * ((2 * t) / (2 * Real.sqrt (1 + t ^ 2)))) /
        (Real.sqrt (1 + t ^ 2)) ^ 2) t := by
    refine (((hasDerivAt_id t).const_mul c).div hsqrt hsq_pos.ne').congr_deriv ?_
    simp only [id_eq, mul_one]
  rw [hdiv.deriv]
  field_simp [hden_pos.ne', hsq_pos.ne']
  rw [Real.sq_sqrt hden_pos.le]
  ring

/-- Sublinear bounded profile `Φ(t) = c t / √(1 + t²)` (`0 < c`, `0 < m₁ ≤ 1`): satisfies
regularity, `∇^h f = 0`, `|Φ'(t)| = c / (1 + t²)^{3/2}`, `|Φ(t)| ≤ c`, and global structural
condition `(A4)` on `TM \ 0_M` with `m₂ = c`. -/
theorem radialTangentRHS_sublinear_structA4 {c m₁ : ℝ} (hc : 0 < c) (hm₁_pos : 0 < m₁)
    (hm₁_le : m₁ ≤ 1) :
    let Φ : ℝ → ℝ := fun t ↦ c * t / Real.sqrt (1 + t ^ 2)
    Continuous (radialTangentRHS I (M := M) Φ) ∧
      ContMDiffOn I.tangent 𝓘(ℝ) 1 (radialTangentRHS I (M := M) Φ) (slitTangentBundle I M) ∧
      ∀ (x : M) (ξ : TangentSpace I x), ξ ≠ 0 →
        horizontalGradient I (radialTangentRHS I Φ) x ξ = 0 ∧
        |radialTangentRHS I Φ (TotalSpace.mk' E x ξ)| ≤ c ∧
        0 ≤ (radialTangentRHS I Φ (TotalSpace.mk' E x ξ)) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient I (radialTangentRHS I Φ) x ξ‖ ^ 2 := by
  intro Φ
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (contDiff_const.mul contDiff_id).div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity)
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨hcont, hsmooth, hred⟩ := radialTangentRHS_reduction (I := I) (M := M)
    hΦ_cd.continuous.continuousOn ((hΦ_cd.of_le (by simp)).contDiffOn (s := Ioi 0))
  refine ⟨hcont, hsmooth, fun x ξ hξ ↦ ?_⟩
  obtain ⟨hh, _, hv_norm⟩ := hred x ξ hξ
  set t : ℝ := ‖ξ‖
  have ht : 0 < t := norm_pos_iff.mpr hξ
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hd : deriv Φ t = c / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := deriv_sublinear_radial c t
  have hmod : |Φ t| ≤ c := by
    dsimp only [Φ]
    rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos ht, abs_of_pos hsq_pos,
      div_le_iff₀ hsq_pos]
    have ht_le : t ≤ Real.sqrt (1 + t ^ 2) :=
      (Real.sqrt_sq ht.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    exact mul_le_mul_of_nonneg_left ht_le hc.le
  have hΦ_sq : (Φ t) ^ 2 = c ^ 2 * t ^ 2 / (1 + t ^ 2) := by
    dsimp only [Φ]; rw [div_pow, mul_pow, Real.sq_sqrt hden_pos.le]
  have hd_sq : |deriv Φ t| ^ 2 = c ^ 2 / (1 + t ^ 2) ^ 3 := by
    rw [sq_abs, hd, div_pow, mul_pow, Real.sq_sqrt hden_pos.le]
    ring
  have hid : (Φ t) ^ 2 - m₁ * (1 + t ^ 2) ^ 2 * Real.log (1 + t ^ 2) * |deriv Φ t| ^ 2 =
      (c ^ 2 / (1 + t ^ 2)) * (t ^ 2 - m₁ * Real.log (1 + t ^ 2)) := by
    rw [hΦ_sq, hd_sq]
    field_simp [hden_pos.ne']
  have hlog_ub : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos hden_pos]
  have hdiff_nonneg : 0 ≤ t ^ 2 - m₁ * Real.log (1 + t ^ 2) := by
    have hL_nonneg : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by linarith [sq_nonneg t])
    nlinarith
  refine ⟨hh, ?_, ?_⟩
  · rw [radialTangentRHS_apply]; exact hmod
  · rw [radialTangentRHS_apply, hv_norm]
    change 0 ≤ (Φ t) ^ 2 - m₁ * (1 + t ^ 2) ^ 2 * Real.log (1 + t ^ 2) * |deriv Φ t| ^ 2
    rw [hid]
    exact mul_nonneg (div_nonneg (sq_nonneg c) hden_pos.le) hdiff_nonneg

end RadialTangentModels

/-! ### 4. Euclidean scale comparison and asymptotic growth-rate separation -/

section EuclideanScaleComparison

/-- On Euclidean space (`μ = κ = 0`) with autonomous nonlinearity (`σ_h = 0`), the
geometric-analytic scale simplifies to `Λ(R, 0, 0, 0) = 1 / R²` for every `0 < R`. -/
theorem geomAnalyticScale_euclidean_zero (n : ℕ) {R : ℝ} (_hR : 0 < R) :
    geomAnalyticScale n R 0 0 0 = 1 / R ^ 2 := by
  rw [geomAnalyticScale_def, cutoffScale_def]
  ring

/-- For `1 ≤ R`, the Euclidean scale `max(1 / R², 1 / R)` improves upon
`max(1 / R², 1 / R^{2/3})`. -/
theorem max_inv_sq_inv_le_xu2026 {R : ℝ} (hR : 1 ≤ R) :
    max (1 / R ^ 2) (1 / R) ≤ max (1 / R ^ 2) (1 / R ^ ((2 : ℝ) / 3)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hrpow_pos : 0 < R ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hR_pos _
  have hrpow_le : R ^ ((2 : ℝ) / 3) ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (2 : ℝ) / 3 ≤ 1)
  exact max_le_max le_rfl (one_div_le_one_div_of_le hrpow_pos hrpow_le)

/-- For `1 < R`, the Euclidean scale improvement `max(1 / R², 1 / R) < max(1 / R², 1 / R^{2/3})`
is strict. -/
theorem max_inv_sq_inv_lt_xu2026 {R : ℝ} (hR : 1 < R) :
    max (1 / R ^ 2) (1 / R) < max (1 / R ^ 2) (1 / R ^ ((2 : ℝ) / 3)) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hrpow_pos : 0 < R ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hR_pos _
  have hrpow_lt : R ^ ((2 : ℝ) / 3) < R := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hR (by norm_num : (2 : ℝ) / 3 < 1)
  have h1 : 1 / R < 1 / R ^ ((2 : ℝ) / 3) := one_div_lt_one_div_of_lt hrpow_pos hrpow_lt
  have h2 : 1 / R ^ 2 < 1 / R := one_div_lt_one_div_of_lt hR_pos (by nlinarith)
  rw [max_eq_right h2.le, max_eq_right (h2.trans h1).le]
  exact h1

/-- Strict growth-rate separation: `R^{5/12} = o(R^{1/2})` as `R → ∞` (so `L = o(R^{1/2})`
admits oscillation growth `L(R) = R^{5/12}`). -/
theorem isLittleO_rpow_five_twelfths_half :
    (fun R : ℝ ↦ R ^ ((5 : ℝ) / 12)) =o[Filter.atTop] (fun R : ℝ ↦ R ^ ((1 : ℝ) / 2)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hev : (fun R : ℝ ↦ R ^ ((5 : ℝ) / 12) / R ^ ((1 : ℝ) / 2)) =ᶠ[Filter.atTop]
        fun R : ℝ ↦ R ^ (-(1 : ℝ) / 12) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [← Real.rpow_sub hR]
      norm_num
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).congr' <| by
      filter_upwards [hev] with R hR
      simpa [neg_div] using hR.symm
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR hzero
    exact absurd hzero (Real.rpow_pos_of_pos hR _).ne'

/-- Strict growth-rate separation: `R^{5/12}` is not `o(R^{1/3})` as `R → ∞`, showing that the
`L = o(R^{1/2})` Liouville threshold is strictly wider than `L = o(R^{1/3})`. -/
theorem not_isLittleO_rpow_five_twelfths_third :
    ¬ ((fun R : ℝ ↦ R ^ ((5 : ℝ) / 12)) =o[Filter.atTop] (fun R : ℝ ↦ R ^ ((1 : ℝ) / 3))) := by
  intro ho
  obtain ⟨R, hR1, hle⟩ :=
    ((Filter.eventually_gt_atTop (1 : ℝ)).and (ho.def zero_lt_one)).exists
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _), one_mul] at hle
  exact not_lt_of_ge hle
    (Real.rpow_lt_rpow_of_exponent_lt hR1 (by norm_num : (1 : ℝ) / 3 < 5 / 12))

end EuclideanScaleComparison

/-! ### 5. Warped-product pole metric `ψ(r) = r / (1 + r²)` -/

section WarpedPoleExample

/-- Smooth warped-ball radial profile `ψ(r) = r / (1 + r²)` defining a complete smooth
rotationally symmetric metric `dr² + ψ(r)² g_{S^{n-1}}` across the pole `r = 0`. -/
def warpedPoleProfile (r : ℝ) : ℝ :=
  r / (1 + r ^ 2)

theorem warpedPoleProfile_def (r : ℝ) : warpedPoleProfile r = r / (1 + r ^ 2) := by
  rfl

@[simp]
theorem warpedPoleProfile_apply (r : ℝ) : warpedPoleProfile r = r / (1 + r ^ 2) := by
  rfl

/-- For every outer radius `R > 0`, `warpedPoleProfile` satisfies `IsSmoothWarpedBallProfile R`,
so `TauCeti.Manifold.WarpedClosedBall n (isSmoothWarpedBallProfile_warpedPoleProfile hR)` is a
smooth `(n + 1)`-dimensional Riemannian manifold carrying `dr² + ψ(r)² g_{S^n}` across the pole
`r = 0`. -/
theorem isSmoothWarpedBallProfile_warpedPoleProfile {R : ℝ} (hR : 0 < R) :
    TauCeti.Manifold.IsSmoothWarpedBallProfile R warpedPoleProfile := by
  let b : ContDiffBump (-1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun t ↦ (1 - b t) * (1 + t)⁻¹
  have hφ_nonneg : ∀ t : ℝ, 0 ≤ t → φ t = (1 + t)⁻¹ := fun t ht ↦ by
    have hdist : 1 / 2 ≤ dist t (-1 : ℝ) := by
      rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      linarith
    simp [φ, b.zero_of_le_dist hdist]
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    by_cases ht₀ : t₀ = -1
    · subst ht₀
      have hev : φ =ᶠ[𝓝 (-1 : ℝ)] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
        have hb1 : b t = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
        simp [φ, hb1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : 1 + t₀ ≠ 0 := by intro h; apply ht₀; linarith
      exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul
        ((contDiffAt_const.add contDiffAt_id).inv hne)
  rw [isSmoothWarpedBallProfile_iff]
  refine ⟨hR, φ, hφ_cd, by simp [hφ_nonneg 0 le_rfl], fun t ht ↦ ?_, fun r ↦ ?_⟩
  · rw [hφ_nonneg t ht.1]
    exact inv_pos.mpr (by linarith [ht.1])
  · rw [hφ_nonneg (r ^ 2) (sq_nonneg r), warpedPoleProfile_apply, div_eq_mul_inv]

private lemma deriv_warpedPoleProfile (r : ℝ) :
    deriv warpedPoleProfile r = (1 - r ^ 2) / (1 + r ^ 2) ^ 2 := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r |>.pow 2).const_add (1 : ℝ)
  have hd : HasDerivAt warpedPoleProfile
      ((1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
    (hasDerivAt_id r).div h1 hden
  rw [hd.deriv]
  ring

private lemma deriv_deriv_warpedPoleProfile (r : ℝ) :
    deriv (deriv warpedPoleProfile) r = 2 * r * (r ^ 2 - 3) / (1 + r ^ 2) ^ 3 := by
  rw [show deriv warpedPoleProfile = fun s : ℝ ↦ (1 - s ^ 2) / (1 + s ^ 2) ^ 2 from
    funext deriv_warpedPoleProfile]
  have hden : (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r |>.pow 2)).congr_deriv ?_
    simp
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r |>.pow 2).const_add (1 : ℝ)
  have hden_d : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2)
      (2 * (1 + r ^ 2) ^ (2 - 1) * (2 * r)) r :=
    h1.pow 2
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / (1 + s ^ 2) ^ 2)
      ((-2 * r * (1 + r ^ 2) ^ 2 - (1 - r ^ 2) * (2 * (1 + r ^ 2) ^ (2 - 1) * (2 * r))) /
        ((1 + r ^ 2) ^ 2) ^ 2) r :=
    hnum.div hden_d hden
  rw [hd.deriv]
  have hbase : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hbase]
  ring

/-- Warped-product logarithmic derivative identity
`ψ'(r) / ψ(r) = (1 - r²) / (r (1 + r²))` for `r ≠ 0`. -/
theorem warpedPoleProfile_logDeriv {r : ℝ} (hr : r ≠ 0) :
    deriv warpedPoleProfile r / warpedPoleProfile r = (1 - r ^ 2) / (r * (1 + r ^ 2)) := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  rw [deriv_warpedPoleProfile, warpedPoleProfile_apply]
  field_simp [hr, hden]

/-- One-dimensional warped-product logarithmic derivative comparison bound
`ψ'(r) / ψ(r) ≤ c_0(r) = 1 / r` for `0 < r` (see `WarpedPoleManifold.lean` for the corresponding
manifold-level `DistanceHessianComparison` with `μ = 0`). -/
theorem warpedPoleProfile_logDeriv_le {r : ℝ} (hr : 0 < r) :
    deriv warpedPoleProfile r / warpedPoleProfile r ≤ comparisonCot 0 r := by
  rw [warpedPoleProfile_logDeriv hr.ne', comparisonCot_zero_left_eq_one_div,
    div_le_div_iff₀ (mul_pos hr (by positivity)) hr]
  nlinarith [sq_nonneg r, mul_nonneg hr.le (sq_nonneg r)]

/-- Radial sectional curvature identity for `ψ(r) = r / (1 + r²)`:
`K_rad = -ψ''(r) / ψ(r) = -1/8 + (r² - 7)² / (8 (1 + r²)²)` for `r ≠ 0`. -/
theorem warpedPoleProfile_radialCurvature {r : ℝ} (hr : r ≠ 0) :
    -deriv (deriv warpedPoleProfile) r / warpedPoleProfile r =
      -(1 / 8 : ℝ) + (r ^ 2 - 7) ^ 2 / (8 * (1 + r ^ 2) ^ 2) := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  rw [deriv_deriv_warpedPoleProfile, warpedPoleProfile_apply]
  field_simp [hr, hden]
  ring

/-- Uniform radial sectional curvature lower bound `-1/8 ≤ -ψ''(r) / ψ(r)` for `r ≠ 0`. -/
theorem warpedPoleProfile_radialCurvature_ge {r : ℝ} (hr : r ≠ 0) :
    -(1 / 8 : ℝ) ≤ -deriv (deriv warpedPoleProfile) r / warpedPoleProfile r := by
  rw [warpedPoleProfile_radialCurvature hr]
  have hnonneg : 0 ≤ (r ^ 2 - 7) ^ 2 / (8 * (1 + r ^ 2) ^ 2) := by positivity
  linarith

/-- Sharpness of `-1/8` as the uniform radial sectional curvature lower bound: at `r = √7`,
`-ψ''(√7) / ψ(√7) = -1/8`. -/
theorem warpedPoleProfile_radialCurvature_sqrt_seven :
    -deriv (deriv warpedPoleProfile) (Real.sqrt 7) / warpedPoleProfile (Real.sqrt 7) =
      -(1 / 8 : ℝ) := by
  have hr : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [warpedPoleProfile_radialCurvature hr, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Tangential sectional curvature identity for `ψ(r) = r / (1 + r²)`:
`K_tan = (1 - ψ'(r)²) / ψ(r)² = (6 + 5 r² + 4 r⁴ + r⁶) / (1 + r²)²` for `r ≠ 0`. -/
theorem warpedPoleProfile_tangentialCurvature {r : ℝ} (hr : r ≠ 0) :
    (1 - deriv warpedPoleProfile r ^ 2) / warpedPoleProfile r ^ 2 =
      (6 + 5 * r ^ 2 + 4 * r ^ 4 + r ^ 6) / (1 + r ^ 2) ^ 2 := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  rw [deriv_warpedPoleProfile, warpedPoleProfile_apply]
  field_simp [hr, hden]
  ring

/-- Strict positivity `0 < K_tan` of tangential sectional curvatures for `r ≠ 0`, confirming that
`-1/8 = -(1 / (2√2))²` is the optimal uniform sectional curvature lower bound. -/
theorem warpedPoleProfile_tangentialCurvature_pos {r : ℝ} (hr : r ≠ 0) :
    0 < (1 - deriv warpedPoleProfile r ^ 2) / warpedPoleProfile r ^ 2 := by
  rw [warpedPoleProfile_tangentialCurvature hr]
  positivity

/-- Distance-cutoff scale evaluation `K(R, 0) = 1 / R²` for `0 < R`. -/
theorem cutoffScale_warpedPole_eq {R : ℝ} (_hR : 0 < R) :
    cutoffScale R 0 = 1 / R ^ 2 := by
  rw [cutoffScale_def]
  ring

/-- Strict distance-cutoff improvement `K(R, 0) < K(R, 1 / (2√2))` for `0 < R`, comparing the
direct distance comparison parameter `μ = 0` against the sectional-curvature parameter
`μ = 1 / (2√2)`. -/
theorem cutoffScale_warpedPole_strict_lt {R : ℝ} (hR : 0 < R) :
    cutoffScale R 0 < cutoffScale R (1 / (2 * Real.sqrt 2)) := by
  have hμ_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  rw [cutoffScale_def, cutoffScale_def]
  exact div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hR)

/-- Strict geometric-analytic scale improvement
`Λ(R, 0, 1 / (2√2), σ_h) < Λ(R, 1 / (2√2), 1 / (2√2), σ_h)` for `0 < R`, retaining the Ricci
curvature contribution `κ = 1 / (2√2)` while improving the distance contribution to `μ = 0`. -/
theorem geomAnalyticScale_warpedPole_strict_lt (n : ℕ) {R : ℝ} (hR : 0 < R) (σh : ℝ) :
    geomAnalyticScale n R 0 (1 / (2 * Real.sqrt 2)) σh <
      geomAnalyticScale n R (1 / (2 * Real.sqrt 2)) (1 / (2 * Real.sqrt 2)) σh := by
  rw [geomAnalyticScale_def, geomAnalyticScale_def]
  linarith [cutoffScale_warpedPole_strict_lt hR]

end WarpedPoleExample

end Papers.arxiv_2610_24745
