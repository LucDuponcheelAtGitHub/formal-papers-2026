module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Riemannian.CutLocusHessian
public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.StructuralCalculus
public import Papers.arxiv_2610_24745.StructuralRemarks

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Sectional-Curvature Reduction and Concrete Euclidean PDE Witnesses

Sectional-curvature-to-comparison reduction and concrete non-constant Euclidean graph solutions
for `arXiv:2610.24745v2` (*Interior gradient estimates for mean curvature equations on Riemannian
manifolds*, by Weiyang Li and Fanheng Xu), formalized under standard Lean axioms.

## Main declarations
- `ricci_lower_bound_of_sectionalCurvature_ge`,
  `distanceHessianComparison_of_sectionalCurvature_ge`,
  `isContinuousRiemannianBundle_euclideanSpace`, `sectionalCurvature_zero_euclideanSpace`,
  `ricci_zero_euclideanSpace`, `distanceHessianComparison_euclideanSpace`: Remark 1.2 & Section 4.
- `euclideanMinimalGraph`, `contMDiff_euclideanMinimalGraph`, `gradNormSq_euclideanMinimalGraph`,
  `divergence_meanCurvatureFlux_euclideanMinimalGraph`,
  `isWeakMeanCurvatureSol_euclideanMinimalGraph`, `oscillationOn_ball_euclideanMinimalGraph`:
  non-constant affine minimal graph `u(x) = x₀` on `ℝ²` (`f ≡ 0`, `osc_{B_R(0)} u = 2 R`).
- `euclideanCapGraph`, `contMDiffOn_euclideanCapGraph`, `gradNormSq_euclideanCapGraph_zero`,
  `divergence_meanCurvatureFlux_euclideanCapGraph`, `isBounded_image_ball_euclideanCapGraph`,
  `euclideanCapGraph_regimeA4`, `euclideanCapGradWeight`, `euclideanWeightedRadialRHS`,
  `euclideanCapGraph_regimeA1`, `euclideanCapGraph_regimeA2`: cylindrical cap witnesses on
  `B_{1/2}(0) ⊆ ℝ²` (`‖∇u(0)‖² = 1 / 3 > 0`) for regimes `(A4)`, `(A1)`, and `(A2)`.
- `euclideanLogRHS`, `euclideanLogRHS_regularity_and_structA3`,
  `exists_euclidean_regimeA3_solution`: local `C^∞` non-constant witness on `B_{r₀}(0) ⊆ ℝ²` for
  `f(x, ξ) = log(1 + ‖ξ‖²)` in regime `(A3)`.

## Formalization notes

None.
-/

public noncomputable section
namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Sectional-curvature reduction and flat Euclidean geometry (Remark 1.2 & Section 4) -/

section SectionalCurvatureReduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A sectional curvature lower bound `Sec_g ≥ -ρ²` on `B_R(p)` implies the Ricci lower bound
`Ric_g(X, X) ≥ -(n - 1) ρ² ‖X‖²` on `B_R(p)`. -/
theorem ricci_lower_bound_of_sectionalCurvature_ge {p : M} {R ρ : ℝ}
    (hK : ∀ x ∈ Metric.ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) :
    ∀ x ∈ Metric.ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * ρ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X := fun x hx X ↦ by
  linarith [Manifold.ricciTensor_ge_of_sectionalCurvature_ge (hK x hx) X]

/-- On a complete boundaryless smooth Riemannian manifold, `Sec_g ≥ -ρ²` on `B_R(p)` implies
`DistanceHessianComparison I p R ρ` away from `Cut(p)` and via Calabi upper supports at `Cut(p)`. -/
theorem distanceHessianComparison_of_sectionalCurvature_ge
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] {p : M} {R ρ : ℝ}
    (hK : ∀ x ∈ Metric.ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) :
    DistanceHessianComparison I p R ρ := by
  rw [distanceHessianComparison_iff]; refine ⟨fun x hx X ↦ ?_, fun q hq ↦ ?_⟩
  · have hx_ne : x ≠ p := fun h ↦ hx.2 (Or.inl h)
    have hx_cut : x ∉ cutLocus I M p := fun h ↦ hx.2 (Or.inr h); rw [comparisonCot_def]
    refine Manifold.hessian_dist_le_curvatureCotangent_sub_sq_of_notMem_cutLocus hx_ne hx_cut
      (fun hpos ↦ absurd hpos (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg ρ)))) ?_ X
    intro v u t ht w hlin
    have hx_img : x ∈ riemannianExp I M p '' cutDomain I M p := not_not.mp hx_cut
    have hv_pos : 0 < ‖v‖ := by
      have hv_norm : ‖v‖ = dist p x := by
        rw [← dist_riemannianExp_eq_norm_of_mem_cutDomain (riemannianLog_mem hx_img),
          riemannianExp_riemannianLog hx_img]
      exact hv_norm.symm ▸ dist_pos.mpr hx_ne.symm
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hy_ball : riemannianExp I M p (t • u) ∈ Metric.ball p R := by
      rw [Metric.mem_ball, dist_comm]
      have hxp : dist p x < R := by simpa only [Metric.mem_ball, dist_comm] using hx.1
      calc dist p (riemannianExp I M p (t • u)) ≤ ‖t • u‖ := dist_riemannianExp_le p (t • u)
        _ = t := by rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
        _ < R := ht.2.trans hxp
    exact hK _ hy_ball w _ hlin
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hq_ne : q ≠ p := fun hqp ↦
      hq.2 ⟨0, zero_mem_cutDomain p, by rw [riemannianExp_zero, hqp]⟩
    obtain ⟨U, rSupp, hU_open, hqU, hU_sub, hr_smooth, hr_ge, hr_eq, -, hr_hess⟩ :=
      Manifold.exists_calabi_upperSupport_of_sectionalCurvature_ge_mem_ball
        hK hq.1 hq_ne (fun hpos ↦ absurd hpos (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg ρ)))) hε
    refine ⟨U, rSupp, hU_open, hqU, hU_sub, hr_smooth, hr_ge, hr_eq, fun X ↦ ?_⟩
    rw [comparisonCot_def]; linarith [(hr_hess X).1, mul_nonneg (mem_Ioi.mp hε).le (sq_nonneg ‖X‖)]
end SectionalCurvatureReduction

section FlatEuclideanGeometry
/-- Continuous Riemannian bundle instance witness on `EuclideanSpace ℝ (Fin n)`. -/
theorem isContinuousRiemannianBundle_euclideanSpace (n : ℕ) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ∞)
/-- Vanishing sectional curvature of flat `EuclideanSpace ℝ (Fin n)`. -/
theorem sectionalCurvature_zero_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x u v = 0 := by
  simp [sectionalCurvature_apply]
/-- Vanishing Ricci curvature of flat `EuclideanSpace ℝ (Fin n)`. -/
theorem ricci_zero_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (X : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).ricciTensor x X X = 0 := by
  rw [ricciTensor_leviCivitaConnection_model_space]; simp
/-- Distance Hessian comparison holds with `μ = 0` on every ball `B_R(p)` in `ℝⁿ`. -/
theorem distanceHessianComparison_euclideanSpace (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    DistanceHessianComparison 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p R 0 :=
  distanceHessianComparison_of_sectionalCurvature_ge fun x _ u v _ ↦ by
    rw [sectionalCurvature_zero_euclideanSpace]; norm_num
end FlatEuclideanGeometry

/-! ### 2. Inner-product directional calculus and Witness (v): Minimal graph (`f ≡ 0`) -/

section DirectionalModelCalculus
section AbstractInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_comp_innerSL (e₀ : E) {J : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ J) {U : Set E} (hmaps : MapsTo (innerSL ℝ e₀) U J) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ψ (innerSL ℝ e₀ x)) U :=
  contMDiffOn_iff_contDiffOn.mpr (hψ.comp (innerSL ℝ e₀).contDiff.contDiffOn hmaps)
private lemma mgradient_comp_innerSL_of_hasDerivAt (e₀ : E) {ψ : ℝ → ℝ} {x : E} {d : ℝ}
    (hψ : HasDerivAt ψ d (innerSL ℝ e₀ x)) :
    mgradient 𝓘(ℝ, E) (fun y : E ↦ ψ (innerSL ℝ e₀ y)) x =
      (NormedSpace.fromTangentSpace x).symm (d • e₀) := by
  have hfd : HasFDerivAt (fun y : E ↦ ψ (innerSL ℝ e₀ y)) (d • innerSL ℝ e₀) x :=
    hψ.comp_hasFDerivAt x (innerSL ℝ e₀).hasFDerivAt
  symm; rw [eq_mgradient_iff]; intro X; rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    hfd.fderiv, inner_tangentSpace_vectorSpace]; simp [real_inner_smul_left]
private lemma gradNormSq_comp_innerSL_of_hasDerivAt {e₀ : E} (he₀ : ‖e₀‖ = 1)
    {ψ : ℝ → ℝ} {x : E} {d : ℝ} (hψ : HasDerivAt ψ d (innerSL ℝ e₀ x)) :
    gradNormSq 𝓘(ℝ, E) (fun y : E ↦ ψ (innerSL ℝ e₀ y)) x = d ^ 2 := by
  rw [gradNormSq_def, mgradient_comp_innerSL_of_hasDerivAt e₀ hψ, norm_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
private lemma divergence_of_eventuallyEq_innerSL_smul {e₀ : E} (he₀ : ‖e₀‖ = 1)
    {φ : ℝ → ℝ} {x : E} {d : ℝ} (hφ : HasDerivAt φ d (innerSL ℝ e₀ x))
    {X : (y : E) → TangentSpace 𝓘(ℝ, E) y} (hX_md : MDiffAt (T% X) x)
    (hev : ∀ᶠ y in 𝓝 x, X y = φ (innerSL ℝ e₀ y) • (NormedSpace.fromTangentSpace y).symm e₀) :
    divergence 𝓘(ℝ, E) X x = d := by
  let C : (y : E) → TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm e₀
  have hC_md : MDiffAt (T% C) x := ((contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)
    (V := fun _ : E ↦ e₀)).2 contDiffAt_const).mdifferentiableAt (by simp)
  have hdivC : divergence 𝓘(ℝ, E) C x = 0 := by
    rw [divergence_def, show C = fun _ : E ↦ e₀ from rfl, leviCivitaConnection_const_model_space]
    simp
  let g : E → ℝ := fun y ↦ φ (innerSL ℝ e₀ y); have hg_fd : HasFDerivAt g (d • innerSL ℝ e₀) x :=
    hφ.comp_hasFDerivAt x (innerSL ℝ e₀).hasFDerivAt
  have hg_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x := hg_fd.differentiableAt.mdifferentiableAt
  have hcongr : divergence 𝓘(ℝ, E) X x = divergence 𝓘(ℝ, E) (g • C) x := by
    rw [divergence_def, divergence_def,
      (leviCivitaConnection 𝓘(ℝ, E) E).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hX_md (hg_md.smul_section hC_md) Filter.univ_mem hev]
  rw [hcongr, divergence_smul_function 𝓘(ℝ, E) g C x hg_md hC_md, hdivC, mul_zero, zero_add,
    mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hg_fd.fderiv]; simp [C, he₀]
omit [FiniteDimensional ℝ E] in
private lemma contMDiff_proj_model_space {w_base : E → ℝ} (hw : ContDiff ℝ ∞ w_base) :
    ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞ (fun v : TangentBundle 𝓘(ℝ, E) E ↦ w_base v.proj) :=
  fun v ↦ ((hw.comp contDiff_fst).contMDiff.contMDiffAt.comp v
    (contMDiffAt_extChartAt' (mem_chart_source (ModelProd E E) v))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, FiberBundle.extChartAt, PartialEquiv.trans_apply,
        PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq, extChartAt_model_space_eq_id,
        OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
        trivializationAt_model_space_apply])
end AbstractInnerProduct

local notation "Plane2" => EuclideanSpace ℝ (Fin 2)
local instance instIsContinuousRiemannianBundleEuclidean2 :
    IsContinuousRiemannianBundle Plane2 (fun x : Plane2 ↦ TangentSpace 𝓘(ℝ, Plane2) x) :=
  isContinuousRiemannianBundle_euclideanSpace 2

private def e2Unit0 : Plane2 := EuclideanSpace.single 0 1
private lemma norm_e2Unit0 : ‖e2Unit0‖ = 1 := by simp [e2Unit0]
private lemma innerSL_e2Unit0_apply (x : Plane2) :
    innerSL ℝ e2Unit0 x = EuclideanSpace.proj (𝕜 := ℝ) 0 x := by
  simp [e2Unit0, EuclideanSpace.inner_single_left]
private lemma proj0_mem_Ioo_of_mem_ball {x : Plane2} {R : ℝ} (hx : x ∈ Metric.ball 0 R) :
    EuclideanSpace.proj (𝕜 := ℝ) 0 x ∈ Ioo (-R) R := by
  have habs : |EuclideanSpace.proj (𝕜 := ℝ) 0 x| ≤ ‖x‖ := by
    simpa [e2Unit0, EuclideanSpace.inner_single_left] using abs_real_inner_le_norm e2Unit0 x
  exact abs_lt.mp (habs.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx))
private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Non-constant affine minimal graph `u(x) = x₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanMinimalGraph (x : EuclideanSpace ℝ (Fin 2)) : ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0 x
@[simp, grind =] theorem euclideanMinimalGraph_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanMinimalGraph x = EuclideanSpace.proj (𝕜 := ℝ) 0 x := by rfl
private lemma euclideanMinimalGraph_eq_innerSL :
    euclideanMinimalGraph = fun x : Plane2 ↦ id (innerSL ℝ e2Unit0 x) :=
  funext fun x ↦ by rw [euclideanMinimalGraph_apply, innerSL_e2Unit0_apply, id_eq]
/-- Global `C^∞` regularity of `euclideanMinimalGraph`. -/
theorem contMDiff_euclideanMinimalGraph :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ euclideanMinimalGraph := by
  rw [euclideanMinimalGraph_eq_innerSL]
  exact contMDiff_iff_contDiff.mpr (innerSL ℝ e2Unit0).contDiff
/-- Unit squared gradient norm `‖∇u(x)‖² = 1` everywhere on `ℝ²` (in particular `> 0` at `0`). -/
theorem gradNormSq_euclideanMinimalGraph (x : EuclideanSpace ℝ (Fin 2)) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph x = 1 := by
  rw [euclideanMinimalGraph_eq_innerSL,
    gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hasDerivAt_id _)]; norm_num
/-- Pointwise minimal-graph PDE `div(∇u / W)(x) = 0` everywhere on `ℝ²`. -/
theorem divergence_meanCurvatureFlux_euclideanMinimalGraph (x : EuclideanSpace ℝ (Fin 2)) :
    divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph) x = 0 := by
  have hu_at : ContMDiffAt 𝓘(ℝ, Plane2) 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) euclideanMinimalGraph x :=
    (contMDiff_euclideanMinimalGraph.of_le (by simp)).contMDiffAt
  have hfl_md := (contMDiffAt_meanCurvatureFlux (k := 1) hu_at).mdifferentiableAt one_ne_zero
  refine divergence_of_eventuallyEq_innerSL_smul norm_e2Unit0 (φ := fun _ ↦ (Real.sqrt 2)⁻¹)
    (hasDerivAt_const _ _) hfl_md (Eventually.of_forall fun y ↦ ?_)
  rw [meanCurvatureFlux_def, areaFactor_def, gradNormSq_euclideanMinimalGraph,
    euclideanMinimalGraph_eq_innerSL,
    mgradient_comp_innerSL_of_hasDerivAt e2Unit0 (hasDerivAt_id _), one_smul]; norm_num
/-- Global weak minimal-surface solution property (`f = 0`) on `ℝ²` and on every ball `B_R(0)`. -/
theorem isWeakMeanCurvatureSol_euclideanMinimalGraph :
    IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph 0 univ ∧
      ∀ R : ℝ, IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph 0
        (Metric.ball 0 R) := by
  have huniv : IsWeakMeanCurvatureSol 𝓘(ℝ, Plane2) euclideanMinimalGraph 0 univ :=
    isWeakMeanCurvatureSol_of_classical (f := 0) isOpen_univ
      (contMDiff_euclideanMinimalGraph.of_le (by norm_num)).contMDiffOn fun x _ ↦
        divergence_meanCurvatureFlux_euclideanMinimalGraph x
  exact ⟨huniv, fun R ↦ huniv.mono (subset_univ _)⟩
/-- Exact linear oscillation growth `osc_{B_R(0)} u = 2 R` for `0 < R` (Remark 1.10(1) witness). -/
theorem oscillationOn_ball_euclideanMinimalGraph {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (euclideanMinimalGraph '' Metric.ball 0 R) ∧
      oscillationOn euclideanMinimalGraph (Metric.ball 0 R) = 2 * R := by
  have himg : euclideanMinimalGraph '' Metric.ball (0 : Plane2) R = Ioo (-R) R := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩; rw [euclideanMinimalGraph_apply]; exact proj0_mem_Ioo_of_mem_ball hx
    · intro ht; refine ⟨t • e2Unit0, ?_, by simp [euclideanMinimalGraph_apply, e2Unit0]⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_e2Unit0, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ht
  have hbd := himg ▸ Metric.isBounded_Ioo (-R) R
  exact ⟨hbd, by rw [oscillationOn_eq_diam hbd, himg, Real.diam_Ioo (by linarith)]; ring⟩

/-! ### 3. Witness (iv): Cylindrical cap `u_cap` and constant-mean-curvature regime `(A4)` -/
/-- Non-constant cylindrical cap `u_cap(x) = -√(4 - (x₀ + 1)²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanCapGraph (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sqrt (4 - (EuclideanSpace.proj (𝕜 := ℝ) 0 x + 1) ^ 2)
@[simp, grind =] theorem euclideanCapGraph_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanCapGraph x = -Real.sqrt (4 - (EuclideanSpace.proj (𝕜 := ℝ) 0 x + 1) ^ 2) := by rfl
private lemma euclideanCapGraph_eq_innerSL :
    euclideanCapGraph = fun x : Plane2 ↦ -Real.sqrt (4 - (innerSL ℝ e2Unit0 x + 1) ^ 2) :=
  funext fun x ↦ by rw [euclideanCapGraph_apply, innerSL_e2Unit0_apply]
private lemma four_sub_add_one_sq_pos {s : ℝ} (hs : s ∈ Ioo (-3 / 4 : ℝ) (3 / 4)) :
    0 < 4 - (s + 1) ^ 2 := by nlinarith [hs.1, hs.2]
private lemma hasDerivAt_four_sub_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 - (t + 1) ^ 2) (-(2 * (s + 1))) s := by
  refine ((((hasDerivAt_id' s).add_const 1).pow 2).const_sub 4).congr_deriv ?_; ring
private lemma hasDerivAt_capProfile {s : ℝ} (hs : s ∈ Ioo (-3 / 4 : ℝ) (3 / 4)) :
    HasDerivAt (fun t : ℝ ↦ -Real.sqrt (4 - (t + 1) ^ 2))
      ((s + 1) / Real.sqrt (4 - (s + 1) ^ 2)) s := by
  have hpos := four_sub_add_one_sq_pos hs
  refine ((hasDerivAt_four_sub_sq s).sqrt hpos.ne').neg.congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
/-- `C^∞` smoothness of `euclideanCapGraph` on `B_{3/4}(0)` and hence on `B_{1/2}(0)`. -/
theorem contMDiffOn_euclideanCapGraph :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ euclideanCapGraph (Metric.ball 0 (3 / 4)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ euclideanCapGraph
        (Metric.ball 0 (1 / 2)) := by
  have hψ : ContDiffOn ℝ ∞ (fun t : ℝ ↦ -Real.sqrt (4 - (t + 1) ^ 2))
      (Ioo (-3 / 4 : ℝ) (3 / 4)) := fun s hs ↦
    ((Real.contDiffAt_sqrt (four_sub_add_one_sq_pos hs).ne').comp s
      (contDiffAt_const.sub ((contDiffAt_id.add contDiffAt_const).pow 2))).neg.contDiffWithinAt
  have h34 : ContMDiffOn 𝓘(ℝ, Plane2) 𝓘(ℝ) ∞ euclideanCapGraph (Metric.ball 0 (3 / 4)) := by
    rw [euclideanCapGraph_eq_innerSL]; exact contMDiffOn_comp_innerSL e2Unit0 hψ fun x hx ↦ by
      rw [innerSL_e2Unit0_apply]; simpa only [neg_div] using proj0_mem_Ioo_of_mem_ball hx
  exact ⟨h34, h34.mono (Metric.ball_subset_ball (by norm_num))⟩
/-- Nonvanishing gradient at the origin: `gradNormSq u_cap 0 = 1 / 3 > 0`. -/
theorem gradNormSq_euclideanCapGraph_zero :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 = 1 / 3 := by
  have h0 : innerSL ℝ e2Unit0 (0 : Plane2) ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by simp; norm_num
  rw [euclideanCapGraph_eq_innerSL,
    gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hasDerivAt_capProfile h0)]
  simp only [map_zero, zero_add, one_pow]; norm_num [Real.sq_sqrt]
private lemma norm_mgradient_euclideanCapGraph {x : Plane2} (hx : x ∈ Metric.ball 0 (3 / 4)) :
    ‖mgradient 𝓘(ℝ, Plane2) euclideanCapGraph x‖ = (EuclideanSpace.proj (𝕜 := ℝ) 0 x + 1) /
      Real.sqrt (4 - (EuclideanSpace.proj (𝕜 := ℝ) 0 x + 1) ^ 2) := by
  have hs : innerSL ℝ e2Unit0 x ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
    rw [innerSL_e2Unit0_apply]; simpa only [neg_div] using proj0_mem_Ioo_of_mem_ball hx
  have hd_pos : 0 < (innerSL ℝ e2Unit0 x + 1) / Real.sqrt (4 - (innerSL ℝ e2Unit0 x + 1) ^ 2) :=
    div_pos (by linarith [hs.1]) (Real.sqrt_pos.mpr (four_sub_add_one_sq_pos hs))
  rw [euclideanCapGraph_eq_innerSL,
    mgradient_comp_innerSL_of_hasDerivAt e2Unit0 (hasDerivAt_capProfile hs),
    norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
    norm_e2Unit0, mul_one, Real.norm_of_nonneg hd_pos.le, innerSL_e2Unit0_apply]
private lemma meanCurvatureFlux_euclideanCapGraph_eq {x : Plane2} (hx : x ∈ Metric.ball 0 (3 / 4)) :
    meanCurvatureFlux 𝓘(ℝ, Plane2) euclideanCapGraph x =
      ((innerSL ℝ e2Unit0 x + 1) / 2) • (NormedSpace.fromTangentSpace x).symm e2Unit0 := by
  have hs : innerSL ℝ e2Unit0 x ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
    rw [innerSL_e2Unit0_apply]; simpa only [neg_div] using proj0_mem_Ioo_of_mem_ball hx
  have hpos := four_sub_add_one_sq_pos hs
  have h1z : 1 + gradNormSq 𝓘(ℝ, Plane2) euclideanCapGraph x =
      4 / (4 - (innerSL ℝ e2Unit0 x + 1) ^ 2) := by
    rw [euclideanCapGraph_eq_innerSL,
      gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hasDerivAt_capProfile hs),
      div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  have hW : areaFactor 𝓘(ℝ, Plane2) euclideanCapGraph x =
      2 / Real.sqrt (4 - (innerSL ℝ e2Unit0 x + 1) ^ 2) := by
    rw [areaFactor_def, h1z, Real.sqrt_div (by positivity), sqrt_four_eq_two]
  rw [meanCurvatureFlux_def, hW, euclideanCapGraph_eq_innerSL,
    mgradient_comp_innerSL_of_hasDerivAt e2Unit0 (hasDerivAt_capProfile hs), map_smul, smul_smul]
  congr 1; field_simp [(Real.sqrt_pos.mpr hpos).ne']
/-- Constant upward mean curvature `div(∇u_cap / W)(x) = 1 / 2` on `B_{1/2}(0)`. -/
theorem divergence_meanCurvatureFlux_euclideanCapGraph {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball 0 (1 / 2)) :
    divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph) x = 1 / 2 := by
  have hx34 : x ∈ Metric.ball (0 : Plane2) (3 / 4) := Metric.ball_subset_ball (by norm_num) hx
  have hu_at : ContMDiffAt 𝓘(ℝ, Plane2) 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) euclideanCapGraph x :=
    ((contMDiffOn_euclideanCapGraph.1.of_le (by simp)) x hx34).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hx34)
  have hfl_md := (contMDiffAt_meanCurvatureFlux (k := 1) hu_at).mdifferentiableAt one_ne_zero
  have hd : HasDerivAt (fun s : ℝ ↦ (s + 1) / 2) (1 / 2) (innerSL ℝ e2Unit0 x) := by
    simpa using ((hasDerivAt_id' (innerSL ℝ e2Unit0 x)).add_const 1).div_const 2
  refine divergence_of_eventuallyEq_innerSL_smul norm_e2Unit0 hd hfl_md ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx34] with y hy
    using meanCurvatureFlux_euclideanCapGraph_eq hy
/-- Bounded image `u_cap '' B_{1/2}(0)` (finite oscillation `L < ∞`). -/
theorem isBounded_image_ball_euclideanCapGraph :
    Bornology.IsBounded (euclideanCapGraph '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
  isBounded_image_ball_of_continuousOn_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    contMDiffOn_euclideanCapGraph.1.continuousOn
/-- Joint intended-domain witness for regime `(A4)` (`m₁ = 1`, `m₂ = 1 / 2`, `σ_h = 0`). -/
theorem euclideanCapGraph_regimeA4 :
    let f_const : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ ↦ 1 / 2
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph f_const
        (Metric.ball 0 (1 / 2)) ∧ Continuous f_const ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent) 𝓘(ℝ) 1 f_const
        (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x, ξ ≠ 0 →
          horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_const x ξ = 0 ∧
          |f_const (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)| ≤ 1 / 2 ∧
          0 ≤ (f_const (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)) ^ 2 -
            (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
              ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_const x ξ‖ ^ 2 := by
  intro f_const
  have hweak :
      IsWeakMeanCurvatureSol 𝓘(ℝ, Plane2) euclideanCapGraph f_const (Metric.ball 0 (1 / 2)) :=
    isWeakMeanCurvatureSol_of_classical Metric.isOpen_ball
      (contMDiffOn_euclideanCapGraph.2.of_le (by norm_num)) fun x hx ↦
        divergence_meanCurvatureFlux_euclideanCapGraph hx
  refine ⟨by rw [gradNormSq_euclideanCapGraph_zero]; norm_num, hweak, continuous_const,
    contMDiffOn_const, fun x _ ξ _ ↦ ?_⟩
  have hf_proj : f_const = fun v : TangentBundle 𝓘(ℝ, Plane2) Plane2 ↦
      (fun _ : Plane2 ↦ (1 / 2 : ℝ)) v.proj := rfl
  have hh : horizontalGradient 𝓘(ℝ, Plane2) f_const x ξ = 0 := by
    rw [hf_proj, Manifold.horizontalGradient_comp_proj_of_contMDiff contMDiff_const,
      mgradient_const]; rfl
  have hv := Manifold.verticalGradient_comp_proj (fun _ : Plane2 ↦ (1 / 2 : ℝ)) x ξ
  exact ⟨hh, by dsimp [f_const]; norm_num, by rw [hv, norm_zero]; dsimp [f_const]; norm_num⟩

/-! ### 4. Witnesses (i) & (ii): Non-autonomous weighted radial models for `(A1)` and `(A2)` -/
private def capBump : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
/-- Globally `C^∞`, strictly positive scalar weight `τ : ℝ → ℝ` agreeing with `‖∇u_cap‖` on
`B_{1/2}(0)`. -/
def euclideanCapGradWeight (s : ℝ) : ℝ :=
  let χ : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  (χ s * s + 1) / Real.sqrt (4 - (χ s * s + 1) ^ 2)
theorem euclideanCapGradWeight_def (s : ℝ) : euclideanCapGradWeight s =
    let χ : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
    (χ s * s + 1) / Real.sqrt (4 - (χ s * s + 1) ^ 2) := by rfl
private lemma euclideanCapGradWeight_eq_capBump (s : ℝ) :
    euclideanCapGradWeight s = (capBump s * s + 1) / Real.sqrt (4 - (capBump s * s + 1) ^ 2) := by
  rw [euclideanCapGradWeight_def]; rfl
private lemma capBump_mul_mem_Ioo (s : ℝ) : capBump s * s ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
  have habs : |capBump s * s| < 3 / 4 := by
    by_cases hs : |s| < 3 / 4
    · rw [abs_mul, abs_of_nonneg capBump.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg s) capBump.le_one).trans_lt hs
    · rw [capBump.zero_of_le_dist (by simpa [capBump, Real.dist_eq] using not_lt.mp hs)]; norm_num
  exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
private lemma contDiff_euclideanCapGradWeight : ContDiff ℝ ∞ euclideanCapGradWeight := by
  rw [funext euclideanCapGradWeight_eq_capBump]
  have hcl : ContDiff ℝ ∞ (fun s : ℝ ↦ capBump s * s + 1) :=
    (capBump.contDiff.mul contDiff_id).add contDiff_const
  have hpos := fun s : ℝ ↦ four_sub_add_one_sq_pos (capBump_mul_mem_Ioo s)
  exact hcl.div ((contDiff_const.sub (hcl.pow 2)).sqrt fun s ↦ (hpos s).ne')
    fun s ↦ (Real.sqrt_pos.mpr (hpos s)).ne'
private lemma euclideanCapGradWeight_pos (s : ℝ) : 0 < euclideanCapGradWeight s := by
  rw [euclideanCapGradWeight_eq_capBump]; have hs := capBump_mul_mem_Ioo s
  exact div_pos (by linarith [hs.1]) (Real.sqrt_pos.mpr (four_sub_add_one_sq_pos hs))
private lemma euclideanCapGradWeight_eventuallyEq_of_mem_Ioo {s : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    euclideanCapGradWeight =ᶠ[𝓝 s] fun t : ℝ ↦ (t + 1) / Real.sqrt (4 - (t + 1) ^ 2) := by
  have hs_ball : s ∈ Metric.ball (0 : ℝ) capBump.rIn := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by change -(5 / 8 : ℝ) < s; linarith [hs.1], by change s < 5 / 8; linarith [hs.2]⟩
  filter_upwards [capBump.eventuallyEq_one_of_mem_ball hs_ball] with t ht
  have ht1 : capBump t = 1 := ht; rw [euclideanCapGradWeight_eq_capBump, ht1, one_mul]
private lemma euclideanCapGradWeight_bounds_and_deriv {s : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    1 / 4 < euclideanCapGradWeight s ∧ euclideanCapGradWeight s < 3 / 2 ∧
      ∃ d : ℝ, HasDerivAt euclideanCapGradWeight d s ∧ 0 < d ∧ d < 4 := by
  have hev := euclideanCapGradWeight_eventuallyEq_of_mem_Ioo hs
  have heq : euclideanCapGradWeight s = (s + 1) / Real.sqrt (4 - (s + 1) ^ 2) := hev.self_of_nhds
  have h1_lt : 1 < 4 - (s + 1) ^ 2 := by nlinarith [hs.1, hs.2]
  have hlt_4 : 4 - (s + 1) ^ 2 < 4 := by nlinarith [hs.1, hs.2]
  have hsq_gt_1 : 1 < Real.sqrt (4 - (s + 1) ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h1_lt
  have hsq_lt_2 : Real.sqrt (4 - (s + 1) ^ 2) < 2 :=
    sqrt_four_eq_two ▸ Real.sqrt_lt_sqrt (by linarith) hlt_4
  have hpos : 0 < 4 - (s + 1) ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (4 - (s + 1) ^ 2) := by linarith
  have hd0 : HasDerivAt (fun t : ℝ ↦ (t + 1) / Real.sqrt (4 - (t + 1) ^ 2))
      (4 / ((4 - (s + 1) ^ 2) * Real.sqrt (4 - (s + 1) ^ 2))) s := by
    refine (((hasDerivAt_id' s).add_const 1).div ((hasDerivAt_four_sub_sq s).sqrt hpos.ne')
      hsq_pos.ne').congr_deriv ?_
    field_simp [hpos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
  exact ⟨by rw [heq, lt_div_iff₀ (by linarith)]; linarith [hs.1],
    by rw [heq, div_lt_iff₀ (by linarith)]; linarith [hs.2], _, hd0.congr_of_eventuallyEq hev,
    by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
/-- Non-autonomous weighted radial nonlinearity `f(x, ξ) = (2 Φ(τ(x₀)))⁻¹ Φ(‖ξ‖)` on `ℝ²`. -/
def euclideanWeightedRadialRHS (Φ : ℝ → ℝ)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (2 * Φ (euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 v.proj)))⁻¹ * Φ ‖v.2‖
@[simp, grind =] theorem euclideanWeightedRadialRHS_apply (Φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    euclideanWeightedRadialRHS Φ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ) =
      (2 * Φ (euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x)))⁻¹ * Φ ‖ξ‖ := by rfl

private lemma euclideanWeightedRadialRHS_planar_calculus {Φ : ℝ → ℝ}
    (hΦ0 : ContinuousOn Φ (Ici 0)) (hΦ_smooth : ContDiffOn ℝ ∞ Φ (Ioi 0))
    (hΦ_pos : ∀ t > 0, 0 < Φ t) : let f := euclideanWeightedRadialRHS Φ
    Continuous f ∧
      ContMDiffOn (𝓘(ℝ, Plane2).tangent) 𝓘(ℝ) 1 f (slitTangentBundle 𝓘(ℝ, Plane2) Plane2) ∧
      IsWeakMeanCurvatureSol 𝓘(ℝ, Plane2) euclideanCapGraph f (Metric.ball 0 (1 / 2)) ∧
      ∀ x ∈ Metric.ball (0 : Plane2) (1 / 2), ∀ ξ : TangentSpace 𝓘(ℝ, Plane2) x, ξ ≠ 0 →
        1 / 4 < euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x) ∧
        euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x) < 3 / 2 ∧
        ‖verticalGradient 𝓘(ℝ, Plane2) f x ξ‖ =
          (2 * Φ (euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x)))⁻¹ *
            ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ∧
        -(4 * (|deriv Φ (euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x))| /
            Φ (euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x))) *
          ‖ξ‖ * |f (TotalSpace.mk' Plane2 x ξ)|) ≤
          inner ℝ (horizontalGradient 𝓘(ℝ, Plane2) f x ξ) ξ := by
  intro f; let w_1d : ℝ → ℝ := fun s ↦ (2 * Φ (euclideanCapGradWeight s))⁻¹
  have hτ_pos := euclideanCapGradWeight_pos
  have hw_pos : ∀ s : ℝ, 0 < w_1d s := fun s ↦ inv_pos.mpr (mul_pos two_pos (hΦ_pos _ (hτ_pos s)))
  have hw_cd : ContDiff ℝ ∞ w_1d := contDiff_iff_contDiffAt.mpr fun s ↦
    ((contDiffAt_const (c := (2 : ℝ))).mul ((hΦ_smooth.contDiffAt (isOpen_Ioi.mem_nhds
      (hτ_pos s))).comp s contDiff_euclideanCapGradWeight.contDiffAt)).inv
      (mul_pos two_pos (hΦ_pos _ (hτ_pos s))).ne'
  have hw_proj := contMDiff_proj_model_space (hw_cd.comp (innerSL ℝ e2Unit0).contDiff)
  obtain ⟨hcont_rad, hsm_rad, _⟩ :=
    radialTangentRHS_reduction (I := 𝓘(ℝ, Plane2)) (M := Plane2) hΦ0 (hΦ_smooth.of_le (by simp))
  have hf_prod : f = fun v ↦ w_1d (innerSL ℝ e2Unit0 v.proj) * radialTangentRHS 𝓘(ℝ, Plane2) Φ v :=
    funext fun ⟨x, ξ⟩ ↦ by dsimp only [f, w_1d]; rw [euclideanWeightedRadialRHS_apply,
      innerSL_e2Unit0_apply, radialTangentRHS_apply]
  have hcont_f : Continuous f := by rw [hf_prod]; exact hw_proj.continuous.mul hcont_rad
  have hsm_f :
      ContMDiffOn (𝓘(ℝ, Plane2).tangent) 𝓘(ℝ) 1 f (slitTangentBundle 𝓘(ℝ, Plane2) Plane2) := by
    rw [hf_prod]; exact (hw_proj.of_le (by simp)).contMDiffOn.mul hsm_rad
  have hweak : IsWeakMeanCurvatureSol 𝓘(ℝ, Plane2) euclideanCapGraph f (Metric.ball 0 (1 / 2)) := by
    refine isWeakMeanCurvatureSol_of_classical Metric.isOpen_ball
      (contMDiffOn_euclideanCapGraph.2.of_le (by norm_num)) fun x hx ↦ ?_
    have hs : EuclideanSpace.proj (𝕜 := ℝ) 0 x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      simpa only [neg_div] using proj0_mem_Ioo_of_mem_ball hx
    have hwt : euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x) =
        ‖mgradient 𝓘(ℝ, Plane2) euclideanCapGraph x‖ :=
      (euclideanCapGradWeight_eventuallyEq_of_mem_Ioo hs).self_of_nhds.trans
        (norm_mgradient_euclideanCapGraph (Metric.ball_subset_ball (by norm_num) hx)).symm
    have hΦ_ne : Φ ‖mgradient 𝓘(ℝ, Plane2) euclideanCapGraph x‖ ≠ 0 :=
      (hΦ_pos _ (by rw [← hwt]; exact hτ_pos _)).ne'
    rw [divergence_meanCurvatureFlux_euclideanCapGraph hx]; dsimp only [f]
    rw [euclideanWeightedRadialRHS_apply, hwt]; field_simp [hΦ_ne]
  refine ⟨hcont_f, hsm_f, hweak, fun x hx ξ hξ ↦ ?_⟩; set s : ℝ := innerSL ℝ e2Unit0 x
  have hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rw [show s = _ from innerSL_e2Unit0_apply x]
    simpa only [neg_div] using proj0_mem_Ioo_of_mem_ball hx
  obtain ⟨hlo, hhi, d_τ, hd_τ, hd_τ_pos, hd_τ_lt⟩ := euclideanCapGradWeight_bounds_and_deriv hs
  set τs : ℝ := euclideanCapGradWeight s; have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hslice_diff : DifferentiableAt ℝ (fun η : TangentSpace 𝓘(ℝ, Plane2) x ↦ Φ ‖η‖) ξ :=
    ((hΦ_smooth.contDiffAt (isOpen_Ioi.mem_nhds hξ_pos)).differentiableAt (by simp)).comp ξ
      ((contDiffAt_norm (n := 1) ℝ hξ).differentiableAt one_ne_zero)
  have hv_eq : verticalGradient 𝓘(ℝ, Plane2) f x ξ =
      w_1d s • verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ := by
    symm; rw [Manifold.eq_verticalGradient_iff]; intro Y
    have hslice_f : (fun η ↦ f (TotalSpace.mk' Plane2 x η)) = fun η ↦ w_1d s * Φ ‖η‖ :=
      funext fun η ↦ by
        dsimp only [f, w_1d, s]; rw [euclideanWeightedRadialRHS_apply, innerSL_e2Unit0_apply]
    rw [real_inner_smul_left, Manifold.inner_verticalGradient_eq_fderiv, hslice_f,
      fderiv_const_mul hslice_diff, smul_apply, smul_eq_mul]; simp [radialTangentRHS_apply]
  have hv_norm : ‖verticalGradient 𝓘(ℝ, Plane2) f x ξ‖ =
      w_1d s * ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ := by
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (hw_pos s).le]
  have hΦτ_pos : 0 < Φ τs := hΦ_pos τs (hτ_pos s)
  have hΦ_diff : HasDerivAt Φ (deriv Φ τs) τs :=
    ((hΦ_smooth.contDiffAt (isOpen_Ioi.mem_nhds (hτ_pos s))).differentiableAt (by simp)).hasDerivAt
  have hd_w1d : HasDerivAt w_1d (-(deriv Φ τs * d_τ / (2 * (Φ τs) ^ 2))) s := by
    refine (((hΦ_diff.comp s hd_τ).const_mul 2).inv (mul_pos two_pos hΦτ_pos).ne').congr_deriv ?_
    dsimp only [Function.comp_apply, τs] at hΦτ_pos ⊢; field_simp [hΦτ_pos.ne']
  let d_slice : ℝ := -(deriv Φ τs * d_τ / (2 * (Φ τs) ^ 2)) * Φ ‖ξ‖
  have hh_vec : NormedSpace.fromTangentSpace x (horizontalGradient 𝓘(ℝ, Plane2) f x ξ) =
      d_slice • e2Unit0 := by
    rw [Manifold.fromTangentSpace_horizontalGradient_model_space
      (Manifold.mdifferentiableAt_of_contMDiffOn_slitTangentBundle hsm_f hξ)]
    let ξ₀ : Plane2 := NormedSpace.fromTangentSpace x ξ
    have hsl : (fun y ↦ f (TotalSpace.mk' Plane2 y ((NormedSpace.fromTangentSpace y).symm ξ₀))) =
        fun y : Plane2 ↦ w_1d (innerSL ℝ e2Unit0 y) * Φ ‖ξ‖ := funext fun y ↦ by
      dsimp only [f, w_1d, ξ₀]
      rw [euclideanWeightedRadialRHS_apply, innerSL_e2Unit0_apply, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, ← norm_tangentSpace_vectorSpace]
    rw [hsl]
    have hd_mul : HasDerivAt (fun r : ℝ ↦ w_1d r * Φ ‖ξ‖) d_slice (innerSL ℝ e2Unit0 x) :=
      hd_w1d.mul_const (Φ ‖ξ‖)
    have hfd : HasFDerivAt (fun y : Plane2 ↦ w_1d (innerSL ℝ e2Unit0 y) * Φ ‖ξ‖)
        (d_slice • innerSL ℝ e2Unit0) x :=
      hd_mul.comp_hasFDerivAt x (innerSL ℝ e2Unit0).hasFDerivAt
    have hgr : HasGradientAt (fun y : Plane2 ↦ w_1d (innerSL ℝ e2Unit0 y) * Φ ‖ξ‖)
        (d_slice • e2Unit0) x := by
      rw [HasGradientAt, HasGradientAtFilter]; exact hfd.congr_fderiv <|
        ContinuousLinearMap.ext fun u ↦ by simp [InnerProductSpace.toDual_apply_apply]
    exact hgr.gradient
  have hh_norm : ‖horizontalGradient 𝓘(ℝ, Plane2) f x ξ‖ ≤
      4 * (|deriv Φ τs| / Φ τs) * |f (TotalSpace.mk' Plane2 x ξ)| := by
    have hΦξ_pos : 0 < Φ ‖ξ‖ := hΦ_pos ‖ξ‖ hξ_pos
    have hf_pos : 0 < f (TotalSpace.mk' Plane2 x ξ) := by
      dsimp only [f]; rw [euclideanWeightedRadialRHS_apply, ← innerSL_e2Unit0_apply]
      exact mul_pos (hw_pos s) hΦξ_pos
    rw [norm_tangentSpace_vectorSpace, hh_vec, norm_smul, norm_e2Unit0, mul_one, Real.norm_eq_abs,
      abs_of_pos hf_pos]
    dsimp only [f]; rw [euclideanWeightedRadialRHS_apply, ← innerSL_e2Unit0_apply]
    change |d_slice| ≤ 4 * (|deriv Φ τs| / Φ τs) * ((2 * Φ τs)⁻¹ * Φ ‖ξ‖); dsimp only [d_slice]
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hd_τ_pos, abs_of_pos hΦξ_pos,
      abs_of_pos (mul_pos two_pos (sq_pos_of_pos hΦτ_pos)),
      show |deriv Φ τs| * d_τ / (2 * Φ τs ^ 2) * Φ ‖ξ‖ =
        d_τ * ((|deriv Φ τs| / Φ τs) * ((2 * Φ τs)⁻¹ * Φ ‖ξ‖)) by field_simp [hΦτ_pos.ne']]
    have hprod_nn : 0 ≤ (|deriv Φ τs| / Φ τs) * ((2 * Φ τs)⁻¹ * Φ ‖ξ‖) :=
      mul_nonneg (div_nonneg (abs_nonneg (deriv Φ τs)) hΦτ_pos.le)
        (mul_nonneg (inv_nonneg.mpr (mul_pos two_pos hΦτ_pos).le) hΦξ_pos.le)
    linarith [mul_le_mul_of_nonneg_right hd_τ_lt.le hprod_nn]
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (horizontalGradient 𝓘(ℝ, Plane2) f x ξ) ξ)
  have hgoal : 1 / 4 < τs ∧ τs < 3 / 2 ∧ ‖verticalGradient 𝓘(ℝ, Plane2) f x ξ‖ =
        (2 * Φ τs)⁻¹ * ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ∧
      -(4 * (|deriv Φ τs| / Φ τs) * ‖ξ‖ * |f (TotalSpace.mk' Plane2 x ξ)|) ≤
        inner ℝ (horizontalGradient 𝓘(ℝ, Plane2) f x ξ) ξ :=
    ⟨hlo, hhi, hv_norm, by linarith [mul_le_mul_of_nonneg_right hh_norm hξ_pos.le]⟩
  simpa only [τs, s, innerSL_e2Unit0_apply] using hgoal

/-- Joint intended-domain witness for regime `(A1)` (`Φ(t) = √(1 + t²)`, `θ = 1`, `m₁ = 1 / 2`,
`m₂ = 1 / 32`, `σ_h = 4`) using `euclideanCapGraph` on `B_{1/2}(0)`. -/
theorem euclideanCapGraph_regimeA1 :
    let Φ : ℝ → ℝ := fun t ↦ 1 * Real.sqrt (1 + t ^ 2); let f_imcf := euclideanWeightedRadialRHS Φ
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph f_imcf
        (Metric.ball 0 (1 / 2)) ∧ Continuous f_imcf ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent) 𝓘(ℝ) 1 f_imcf
        (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x, ξ ≠ 0 →
          -(4 * ‖ξ‖ * |f_imcf (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)|) ≤
            inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_imcf x ξ) ξ ∧
          (1 / 32 : ℝ) * ‖ξ‖ ^ (2 * (1 : ℝ)) ≤
            (f_imcf (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)) ^ 2 - (1 / 2 : ℝ) * ‖ξ‖ ^ 2 *
              ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_imcf x ξ‖ ^ 2 := by
  intro Φ f_imcf; have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity)
  obtain ⟨hcont, hsm, hweak, hcalc⟩ := euclideanWeightedRadialRHS_planar_calculus
    hΦ_cd.continuous.continuousOn hΦ_cd.contDiffOn
    (fun t _ ↦ by dsimp [Φ]; exact mul_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨_, _, _, hrad⟩ := radialTangentRHS_imcf_structA1 (I := 𝓘(ℝ, Plane2)) (M := Plane2)
    (c := 1) (m₁ := 1 / 2) one_pos (by norm_num) (by norm_num)
  refine ⟨by rw [gradNormSq_euclideanCapGraph_zero]; norm_num, hweak, hcont, hsm,
    fun x hx ξ hξ ↦ ?_⟩; obtain ⟨hτ_lo, hτ_hi, hv_norm, hh_bd⟩ := hcalc x hx ξ hξ
  set τs : ℝ := euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x)
  have hτ_pos : 0 < τs := by linarith
  have hden_pos : 0 < 1 + τs ^ 2 := by positivity
  have hd_Φ : deriv Φ τs = τs / Real.sqrt (1 + τs ^ 2) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * τs) τs := by
      simpa using ((hasDerivAt_id' τs).pow 2).const_add (1 : ℝ)
    refine ((h1.sqrt hden_pos.ne').const_mul 1).deriv.trans ?_
    field_simp [(Real.sqrt_pos.mpr hden_pos).ne']
  have hquot_le : |deriv Φ τs| / Φ τs ≤ 1 := by
    dsimp only [Φ]; rw [one_mul, hd_Φ, abs_div, abs_of_pos hτ_pos,
      abs_of_pos (Real.sqrt_pos.mpr hden_pos), div_div, Real.mul_self_sqrt hden_pos.le,
      div_le_one hden_pos]; nlinarith [sq_nonneg (τs - 1)]
  have hΦτ_lt : Φ τs < 2 := by
    dsimp only [Φ]; rw [one_mul, ← sqrt_four_eq_two]
    exact Real.sqrt_lt_sqrt hden_pos.le (by nlinarith [hτ_lo, hτ_hi])
  have hw_gt : 1 / 4 < (2 * Φ τs)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (mul_pos two_pos (by dsimp [Φ]; positivity))]; linarith
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ‖ξ‖ * |f_imcf (TotalSpace.mk' Plane2 x ξ)| := by positivity
    have hmul : 4 * (|deriv Φ τs| / Φ τs) * ‖ξ‖ * |f_imcf (TotalSpace.mk' Plane2 x ξ)| ≤
        4 * ‖ξ‖ * |f_imcf (TotalSpace.mk' Plane2 x ξ)| := by nlinarith
    dsimp only [f_imcf] at hmul ⊢; linarith
  · have hrad_ineq : (1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (1 : ℝ)) ≤ (Φ ‖ξ‖) ^ 2 - (1 / 2 : ℝ) * ‖ξ‖ ^ 2 *
        ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ^ 2 := by
      have h := (hrad x ξ hξ).2; rw [radialTangentRHS_apply] at h; linarith
    have h132 : (1 / 32 : ℝ) ≤ ((2 * Φ τs)⁻¹) ^ 2 * (1 / 2) := by nlinarith [hw_gt]
    calc (1 / 32 : ℝ) * ‖ξ‖ ^ (2 * (1 : ℝ))
        ≤ ((2 * Φ τs)⁻¹) ^ 2 * ((1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (1 : ℝ))) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h132
            (Real.rpow_nonneg (norm_nonneg ξ) _)
      _ ≤ ((2 * Φ τs)⁻¹) ^ 2 * ((Φ ‖ξ‖) ^ 2 - (1 / 2 : ℝ) * ‖ξ‖ ^ 2 *
            ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrad_ineq (sq_nonneg _)
      _ = (f_imcf (TotalSpace.mk' Plane2 x ξ)) ^ 2 -
            (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, Plane2) f_imcf x ξ‖ ^ 2 := by
          dsimp only [f_imcf]; rw [euclideanWeightedRadialRHS_apply, hv_norm]
          change _ = ((2 * Φ τs)⁻¹ * Φ ‖ξ‖) ^ 2 - _; ring

/-- Joint intended-domain witness for regime `(A2)` (`Φ(t) = log²(1 + t²)`, `θ = 2`,
`m₁ = 1 / 32`, `m₂ = 1 / 1000`, `m₃ = 2048`, `σ_h = 64`) using `euclideanCapGraph` on `B_{1/2}`. -/
theorem euclideanCapGraph_regimeA2 :
    let Φ : ℝ → ℝ := fun t ↦ 1 * Real.log (1 + t ^ 2) ^ (2 : ℝ)
    let f := euclideanWeightedRadialRHS Φ
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph f
        (Metric.ball 0 (1 / 2)) ∧ Continuous f ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent) 𝓘(ℝ) 1 f
        (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x, ξ ≠ 0 →
          -(64 * ‖ξ‖ * |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)|) ≤
            inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x ξ) ξ ∧
          (1 / 1000 : ℝ) * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * (2 : ℝ)) ≤
            (f (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)) ^ 2 -
              (1 / 32 : ℝ) * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) *
                ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x ξ‖ ^ 2 ∧
          |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)| ≤
            2048 * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) := by
  intro Φ f; have hΦ_eq_sq : Φ = fun t : ℝ ↦ Real.log (1 + t ^ 2) ^ 2 := funext fun t ↦ by simp [Φ]
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    rw [hΦ_eq_sq]; exact ((contDiff_const.add (contDiff_id.pow 2)).log fun t ↦ by positivity).pow 2
  have hΦ_pos : ∀ t > 0, 0 < Φ t := fun t ht ↦ by
    dsimp [Φ]; exact mul_pos one_pos (Real.rpow_pos_of_pos (Real.log_pos (by nlinarith)) _)
  obtain ⟨hcont, hsm, hweak, hcalc⟩ := euclideanWeightedRadialRHS_planar_calculus
    hΦ_cd.continuous.continuousOn hΦ_cd.contDiffOn hΦ_pos
  obtain ⟨_, _, _, hrad⟩ := radialTangentRHS_logPow_structA2 (I := 𝓘(ℝ, Plane2)) (M := Plane2)
    (c := 1) (θ := 2) (m₁ := 1 / 32) one_pos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by rw [gradNormSq_euclideanCapGraph_zero]; norm_num, hweak, hcont, hsm,
    fun x hx ξ hξ ↦ ?_⟩; obtain ⟨hτ_lo, hτ_hi, hv_norm, hh_bd⟩ := hcalc x hx ξ hξ
  set τs : ℝ := euclideanCapGradWeight (EuclideanSpace.proj (𝕜 := ℝ) 0 x)
  have hτ_pos : 0 < τs := by linarith
  have hden_pos : 0 < 1 + τs ^ 2 := by positivity
  have hL_pos : 0 < Real.log (1 + τs ^ 2) := Real.log_pos (by nlinarith)
  have hL_lb := div_one_add_le_log_one_add (sq_nonneg τs)
  have hd_Φ : deriv Φ τs = 4 * τs * Real.log (1 + τs ^ 2) / (1 + τs ^ 2) := by
    rw [hΦ_eq_sq]; have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * τs) τs := by
      simpa using ((hasDerivAt_id' τs).pow 2).const_add (1 : ℝ)
    refine (((h1.log hden_pos.ne').pow 2).deriv).trans ?_; field_simp [hden_pos.ne']; ring
  have hquot_le : |deriv Φ τs| / Φ τs ≤ 16 := by
    have hmul_lb : τs ^ 2 ≤ (1 + τs ^ 2) * Real.log (1 + τs ^ 2) := by
      linarith [(div_le_iff₀ hden_pos).mp hL_lb]
    have h4τ : 4 * τs ≤ 16 * ((1 + τs ^ 2) * Real.log (1 + τs ^ 2)) := by
      nlinarith [mul_pos hτ_pos (show 0 < 4 * τs - 1 by linarith), hmul_lb]
    rw [hd_Φ, congrFun hΦ_eq_sq τs, abs_div, abs_of_pos (by positivity), abs_of_pos hden_pos,
      div_div, div_le_iff₀ (mul_pos hden_pos (sq_pos_of_pos hL_pos))]
    linarith [show 4 * τs * Real.log (1 + τs ^ 2) ≤
      16 * ((1 + τs ^ 2) * Real.log (1 + τs ^ 2) ^ 2) by
      simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right h4τ hL_pos.le]
  have hΦτ_pos : 0 < Φ τs := hΦ_pos τs hτ_pos; have hw_lt : (2 * Φ τs)⁻¹ ≤ 2048 := by
    have hL_gt := ((lt_div_iff₀ hden_pos).mpr (by nlinarith [hτ_lo, hτ_hi] :
      1 / 64 * (1 + τs ^ 2) < τs ^ 2)).trans_le hL_lb
    rw [inv_le_comm₀ (mul_pos two_pos hΦτ_pos) (by norm_num), congrFun hΦ_eq_sq τs]
    nlinarith [hL_gt]
  have hw_gt : 1 / 18 < (2 * Φ τs)⁻¹ := by
    have hL_lt3 : Real.log (1 + τs ^ 2) < 3 := by
      nlinarith [log_one_add_le_self (sq_nonneg τs), hτ_lo, hτ_hi]
    rw [one_div, inv_lt_inv₀ (by norm_num) (mul_pos two_pos hΦτ_pos), congrFun hΦ_eq_sq τs]
    nlinarith [hL_pos, hL_lt3]
  have h1_le_ξ : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  refine ⟨?_, ?_, ?_⟩
  · have hnn : 0 ≤ ‖ξ‖ * |f (TotalSpace.mk' Plane2 x ξ)| := by positivity
    have hmul : 4 * (|deriv Φ τs| / Φ τs) * ‖ξ‖ * |f (TotalSpace.mk' Plane2 x ξ)| ≤
        64 * ‖ξ‖ * |f (TotalSpace.mk' Plane2 x ξ)| := by nlinarith
    dsimp only [f] at hmul ⊢; linarith
  · obtain ⟨_, hrad_A2, _⟩ := hrad x ξ hξ
    have hrad_ineq : (1 / 2 : ℝ) * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * (2 : ℝ)) ≤
        (Φ ‖ξ‖) ^ 2 - (1 / 32 : ℝ) * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) *
          ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ^ 2 := by
      rw [radialTangentRHS_apply] at hrad_A2; linarith
    have h1000 : (1 / 1000 : ℝ) ≤ ((2 * Φ τs)⁻¹) ^ 2 * (1 / 2) := by nlinarith [hw_gt]
    calc (1 / 1000 : ℝ) * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * (2 : ℝ))
        ≤ ((2 * Φ τs)⁻¹) ^ 2 * ((1 / 2 : ℝ) * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * (2 : ℝ))) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1000
            (Real.rpow_nonneg (Real.log_nonneg h1_le_ξ) _)
      _ ≤ ((2 * Φ τs)⁻¹) ^ 2 * ((Φ ‖ξ‖) ^ 2 - (1 / 32 : ℝ) * (1 + ‖ξ‖ ^ 2) *
            Real.log (1 + ‖ξ‖ ^ 2) *
              ‖verticalGradient 𝓘(ℝ, Plane2) (radialTangentRHS 𝓘(ℝ, Plane2) Φ) x ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrad_ineq (sq_nonneg _)
      _ = (f (TotalSpace.mk' Plane2 x ξ)) ^ 2 - (1 / 32 : ℝ) * (1 + ‖ξ‖ ^ 2) *
            Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient 𝓘(ℝ, Plane2) f x ξ‖ ^ 2 := by
          dsimp only [f]; rw [euclideanWeightedRadialRHS_apply, hv_norm]
          change _ = ((2 * Φ τs)⁻¹ * Φ ‖ξ‖) ^ 2 - _; ring
  · have hf_pos : 0 < (2 * Φ τs)⁻¹ * Φ ‖ξ‖ :=
      mul_pos (inv_pos.mpr (mul_pos two_pos hΦτ_pos)) (hΦ_pos ‖ξ‖ (norm_pos_iff.mpr hξ))
    dsimp only [f]; rw [euclideanWeightedRadialRHS_apply]
    change |(2 * Φ τs)⁻¹ * Φ ‖ξ‖| ≤ 2048 * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ)
    rw [abs_of_pos hf_pos, show Φ ‖ξ‖ = Real.log (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) by dsimp [Φ]; ring]
    exact mul_le_mul_of_nonneg_right hw_lt (Real.rpow_nonneg (Real.log_nonneg h1_le_ξ) _)

/-! ### 5. Witness (iii): Autonomous logarithmic nonlinearity and local ODE solution for `(A3)` -/
/-- Autonomous logarithmic nonlinearity `f_log(x, ξ) = log(1 + ‖ξ‖²)` (`m₁ = 1`, `θ = 1`). -/
def euclideanLogRHS :
    TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) → ℝ :=
  radialTangentRHS 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t ↦ 1 * Real.log (1 + t ^ 2) ^ (1 : ℝ))
theorem euclideanLogRHS_def : euclideanLogRHS = radialTangentRHS 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (fun t ↦ 1 * Real.log (1 + t ^ 2) ^ (1 : ℝ)) := by rfl
@[simp, grind =] theorem euclideanLogRHS_apply (x : EuclideanSpace ℝ (Fin 2))
    (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    euclideanLogRHS (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ) = Real.log (1 + ‖ξ‖ ^ 2) := by
  rw [euclideanLogRHS_def, radialTangentRHS_apply, one_mul, Real.rpow_one]
/-- Regularity, `∇^h f = 0`, and exact log-modulus condition `(A3)` for `euclideanLogRHS`. -/
theorem euclideanLogRHS_regularity_and_structA3 : Continuous euclideanLogRHS ∧
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent) 𝓘(ℝ) 1 euclideanLogRHS
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      ξ ≠ 0 → horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanLogRHS x ξ = 0 ∧
        |euclideanLogRHS (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)| =
          1 * Real.log (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) := by
  rw [euclideanLogRHS_def]
  exact radialTangentRHS_logPow_structA3 (I := 𝓘(ℝ, Plane2)) (M := Plane2) one_pos one_pos
private lemma contDiffOn_infty_of_deriv_step {U : Set ℝ} (hU : IsOpen U) {F g : ℝ → ℝ}
    (hF : ∀ s ∈ U, HasDerivAt F (g s) s)
    (hg : ∀ n : ℕ, (∀ s ∈ U, ContDiffAt ℝ n F s) → ∀ s ∈ U, ContDiffAt ℝ n g s) :
    ContDiffOn ℝ ∞ F U := by
  have hspan : (fun t : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t)) =
      fun t : ℝ ↦ g t • ContinuousLinearMap.id ℝ ℝ :=
    funext fun t ↦ ContinuousLinearMap.ext fun x ↦ mul_comm x (g t)
  have hall : ∀ (n : ℕ), ∀ s ∈ U, ContDiffAt ℝ n F s := fun n ↦ by
    induction n with
    | zero =>
      exact fun s hs ↦ contDiffAt_zero.mpr
        ⟨U, hU.mem_nhds hs, fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      refine fun s hs ↦ contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t),
          ⟨U, hU.mem_nhds hs, fun t ht ↦ (hF t ht).hasFDerivAt⟩, ?_⟩
      rw [hspan]; exact (hg n ih s hs).smul contDiffAt_const
  exact fun s hs ↦ (contDiffAt_infty.mpr fun n ↦ hall n s hs).contDiffWithinAt
/-- Existence of a local `C^∞` non-constant solution `u` on `B_{r₀}(0) ⊆ ℝ²` (`r₀ > 0`) with
`gradNormSq u 0 = 1 / 3 > 0`, bounded oscillation, and classical and weak solution properties for
`euclideanLogRHS` (`f(x, ξ) = log(1 + ‖ξ‖²)`). -/
theorem exists_euclidean_regimeA3_solution : ∃ (r₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
    0 < r₀ ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ u (Metric.ball 0 r₀) ∧
      gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u 0 = 1 / 3 ∧
      Bornology.IsBounded (u '' Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.ball 0 r₀, divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u) x =
        euclideanLogRHS (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u x))) ∧
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u euclideanLogRHS
        (Metric.ball 0 r₀) := by
  let J : Set ℝ := Ioo (1 / 4 : ℝ) (3 / 4); let Ψ : ℝ → ℝ := fun τ ↦ -Real.log (1 - τ ^ 2)
  let g_inv : ℝ → ℝ := fun τ ↦ (Ψ τ)⁻¹
  have h1sub : ∀ τ ∈ J, 0 < 1 - τ ^ 2 ∧ 1 - τ ^ 2 < 1 := fun τ hτ ↦
    ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  have hΨ_pos : ∀ τ ∈ J, 0 < Ψ τ := fun τ hτ ↦
    neg_pos.mpr (Real.log_neg (h1sub τ hτ).1 (h1sub τ hτ).2)
  have hg_pos : ∀ τ ∈ J, 0 < g_inv τ := fun τ hτ ↦ inv_pos.mpr (hΨ_pos τ hτ)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ J := fun τ hτ ↦
    ((Real.contDiffAt_log.mpr (h1sub τ hτ).1.ne').comp τ
      (contDiffAt_const.sub (contDiffAt_id.pow 2))).neg.contDiffWithinAt
  have hg_cont : ContinuousOn g_inv J := hΨ_cd.continuousOn.inv₀ fun τ hτ ↦ (hΨ_pos τ hτ).ne'
  let S : ℝ → ℝ := fun τ ↦ ∫ r in (1 / 2 : ℝ)..τ, g_inv r
  have hhalf_J : (1 / 2 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have hS_strict : ∀ τ ∈ J, HasStrictDerivAt S (g_inv τ) τ := fun τ hτ ↦
    intervalIntegral.integral_hasStrictDerivAt_right
      (hg_cont.mono ((convex_Ioo (1 / 4 : ℝ) (3 / 4)).ordConnected.uIcc_subset
        hhalf_J hτ)).intervalIntegrable (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hτ))
  have hS_half : S (1 / 2) = 0 := intervalIntegral.integral_same
  let hstrict_half :=
    (hS_strict (1 / 2) hhalf_J).hasStrictFDerivAt_equiv (hg_pos (1 / 2) hhalf_J).ne'
  let e : OpenPartialHomeomorph ℝ ℝ := hstrict_half.toOpenPartialHomeomorph S; let w := e.symm
  have h0_target : (0 : ℝ) ∈ e.target := by
    simpa only [e, hS_half] using hstrict_half.image_mem_toOpenPartialHomeomorph_target
  have hw0 : w 0 = 1 / 2 := by
    simpa only [w, e, hS_half, ← HasStrictFDerivAt.localInverse_def] using
      hstrict_half.localInverse_apply_image
  have hw0_J : w 0 ∈ J := by rw [hw0]; exact hhalf_J
  have hnhds : e.target ∩ w ⁻¹' J ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (e.open_target.mem_nhds h0_target)
      ((e.continuousAt_symm h0_target).preimage_mem_nhds (isOpen_Ioo.mem_nhds hw0_J))
  obtain ⟨R_w, hRw_pos, hRw_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  let U_w : Set ℝ := Metric.ball (0 : ℝ) R_w
  have hw_maps : MapsTo w U_w J := fun s hs ↦ (hRw_sub hs).2
  have hw_deriv : ∀ s ∈ U_w, HasDerivAt w (Ψ (w s)) s := fun s hs ↦ by
    simpa only [w, g_inv, inv_inv] using e.hasDerivAt_symm (hRw_sub hs).1
      (hg_pos (w s) (hw_maps hs)).ne' (hS_strict (w s) (hw_maps hs)).hasDerivAt
  have hw_cd : ContDiffOn ℝ ∞ w U_w :=
    contDiffOn_infty_of_deriv_step Metric.isOpen_ball hw_deriv fun n ih s hs ↦
      (((hΨ_cd (w s) (hw_maps hs)).contDiffAt (isOpen_Ioo.mem_nhds (hw_maps hs))).of_le
        (by simp)).comp s (ih s hs); let q_log : ℝ → ℝ := fun s ↦ w s / Real.sqrt (1 - (w s) ^ 2)
  have hq_cd : ContDiffOn ℝ ∞ q_log U_w := fun s hs ↦ by
    have hpos := (h1sub (w s) (hw_maps hs)).1
    have hw_at := (hw_cd s hs).contDiffAt (Metric.isOpen_ball.mem_nhds hs)
    exact (hw_at.div ((Real.contDiffAt_sqrt hpos.ne').comp s
      (contDiffAt_const.sub (hw_at.pow 2))) (Real.sqrt_pos.mpr hpos).ne').contDiffWithinAt
  let ψ_log : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, q_log τ
  have h0_Uw : (0 : ℝ) ∈ U_w := Metric.mem_ball_self hRw_pos
  have hψ_deriv : ∀ s ∈ U_w, HasDerivAt ψ_log (q_log s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cd.continuousOn.mono
      ((convex_ball (0 : ℝ) R_w).ordConnected.uIcc_subset h0_Uw hs)).intervalIntegrable
      (hq_cd.continuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball s hs)
      (hq_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs))
  have hψ_cd : ContDiffOn ℝ ∞ ψ_log U_w :=
    contDiffOn_infty_of_deriv_step Metric.isOpen_ball hψ_deriv fun n _ s hs ↦
      ((hq_cd s hs).contDiffAt (Metric.isOpen_ball.mem_nhds hs)).of_le (by simp)
  let r₀ : ℝ := R_w / 2; have hr₀_lt : r₀ < R_w := half_lt_self hRw_pos
  let u : Plane2 → ℝ := fun x ↦ ψ_log (innerSL ℝ e2Unit0 x)
  have hmaps_Rw : MapsTo (innerSL ℝ e2Unit0) (Metric.ball (0 : Plane2) R_w) U_w := fun x hx ↦ by
    rw [innerSL_e2Unit0_apply]
    simpa only [U_w, Real.ball_eq_Ioo, zero_sub, zero_add] using proj0_mem_Ioo_of_mem_ball hx
  have hu_Rw := contMDiffOn_comp_innerSL e2Unit0 hψ_cd hmaps_Rw
  have hu_r0 := hu_Rw.mono (Metric.ball_subset_ball hr₀_lt.le)
  have hgs_zero : gradNormSq 𝓘(ℝ, Plane2) u 0 = 1 / 3 := by
    have h0_in : innerSL ℝ e2Unit0 (0 : Plane2) ∈ U_w := by simpa using h0_Uw
    rw [gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hψ_deriv _ h0_in)]
    dsimp only [q_log]; rw [map_zero, hw0, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hflux_Rw : ∀ y ∈ Metric.ball (0 : Plane2) R_w, meanCurvatureFlux 𝓘(ℝ, Plane2) u y =
      w (innerSL ℝ e2Unit0 y) • (NormedSpace.fromTangentSpace y).symm e2Unit0 := fun y hy ↦ by
    have hs := hmaps_Rw hy; have hpos := (h1sub (w (innerSL ℝ e2Unit0 y)) (hw_maps hs)).1
    have h1z : 1 + gradNormSq 𝓘(ℝ, Plane2) u y = 1 / (1 - (w (innerSL ℝ e2Unit0 y)) ^ 2) := by
      rw [gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hψ_deriv _ hs)]
      dsimp only [q_log]; rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
    have hW : areaFactor 𝓘(ℝ, Plane2) u y = 1 / Real.sqrt (1 - (w (innerSL ℝ e2Unit0 y)) ^ 2) := by
      rw [areaFactor_def, h1z, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [meanCurvatureFlux_def, hW,
      mgradient_comp_innerSL_of_hasDerivAt e2Unit0 (hψ_deriv _ hs), map_smul, smul_smul]
    congr 1; dsimp only [q_log]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hclass : ∀ x ∈ Metric.ball (0 : Plane2) r₀,
      divergence 𝓘(ℝ, Plane2) (meanCurvatureFlux 𝓘(ℝ, Plane2) u) x =
        euclideanLogRHS (TotalSpace.mk' Plane2 x (mgradient 𝓘(ℝ, Plane2) u x)) := fun x hx ↦ by
    have hx_Rw := Metric.ball_subset_ball hr₀_lt.le hx; have hs := hmaps_Rw hx_Rw
    have hpos := (h1sub (w (innerSL ℝ e2Unit0 x)) (hw_maps hs)).1
    have hu_at : ContMDiffAt 𝓘(ℝ, Plane2) 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) u x :=
      ((hu_Rw.of_le (by simp)) x hx_Rw).contMDiffAt (Metric.isOpen_ball.mem_nhds hx_Rw)
    have hfl_md := (contMDiffAt_meanCurvatureFlux (k := 1) hu_at).mdifferentiableAt one_ne_zero
    have hdiv : divergence 𝓘(ℝ, Plane2) (meanCurvatureFlux 𝓘(ℝ, Plane2) u) x =
        Ψ (w (innerSL ℝ e2Unit0 x)) := by
      refine divergence_of_eventuallyEq_innerSL_smul norm_e2Unit0 (hw_deriv _ hs) hfl_md ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_Rw] with y hy using hflux_Rw y hy
    have h1z : 1 + ‖mgradient 𝓘(ℝ, Plane2) u x‖ ^ 2 = (1 - (w (innerSL ℝ e2Unit0 x)) ^ 2)⁻¹ := by
      rw [← gradNormSq_def, gradNormSq_comp_innerSL_of_hasDerivAt norm_e2Unit0 (hψ_deriv _ hs)]
      dsimp only [q_log]; rw [div_pow, Real.sq_sqrt hpos.le, ← one_div]; field_simp [hpos.ne']; ring
    rw [hdiv, euclideanLogRHS_apply, h1z, Real.log_inv]
  exact ⟨r₀, u, half_pos hRw_pos, hu_r0, hgs_zero,
    isBounded_image_ball_of_continuousOn_ball hr₀_lt hu_Rw.continuousOn, hclass,
    isWeakMeanCurvatureSol_of_classical Metric.isOpen_ball (hu_r0.of_le (by norm_num)) hclass⟩

end DirectionalModelCalculus
end Papers.arxiv_2610_24745
