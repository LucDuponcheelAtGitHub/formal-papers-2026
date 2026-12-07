module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import Papers.arxiv_2602_15328.LinearNetwork
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Auxiliary Gaussian Random Field and Resistance Metric Variogram

Constructs the canonical product probability space `(AuxSpace L, auxMeasure L vStar)` and the
auxiliary Gaussian random field
`A(s) = A_0(s) + ∑ e, A_e(s)`
from Section 2 of the paper, where `A_0` is the linear interpolation of a centered multivariate
Gaussian vector with covariance `(L.modifiedLaplacian vStar)⁻¹` and `{A_e}` are independent
rescaled standard Brownian bridges along each edge segment.

## Main declarations

* `AuxSpace`, `auxMeasure`, `auxBase`, `edgeBridgeScale`, `auxEdge`, `auxEdgeSum`, `auxGRF`:
  canonical probability space and components of the auxiliary GRF (`\eqref{auxiliary}`).
* `isGaussianProcess_auxBase`, `isGaussianProcess_auxEdge`, `isGaussianProcess_auxEdgeSum`,
  `isGaussianProcess_auxGRF`: Gaussian-process laws for the components and sum.
* `integral_auxGRF`, `covariance_auxGRF`: zero mean and explicit covariance decomposition.
* `edgeBridgeCov`, `edgeBridgeVar`: explicit covariance and variogram formulas for each edge
  Brownian bridge component.
* `resistanceMetricFor`, `LinearNetwork.resistanceMetric`, `LinearNetwork.resistanceMetric_eq`,
  `variance_sub_auxGRF_eq_resistanceMetric`: variogram definition `\eqref{metric}`, explicit
  `vStar`-invariant formula, and agreement for every reference vertex `vStar`.
* `hasLaw_sub_auxGRF`: `A(s) - A(t) ~ N(0, d_R(s, t))`.
* `LinearNetwork.resistanceMetric_vertex`: agreement of `LinearNetwork.resistanceMetric` on
  vertices with discrete electrical `effectiveResistance`.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, `\eqref{auxiliary}`, `\eqref{metric}`, lines 254–286)
and Appendix A (line 696) of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace LinearNetwork

/-! ### 1. Canonical Product Probability Space -/

/-- Canonical sample space for the auxiliary GRF on `L`: vertex Gaussian vector together with
one continuous path on `[0, 1]` per edge. -/
abbrev AuxSpace (L : LinearNetwork) : Type :=
  EuclideanSpace ℝ L.vertices × (L.graph.edgeFinset → C(unitInterval, ℝ))

/-- Canonical product probability measure `(N(0, Δ(v*)⁻¹)) × ∏_e stdBrownianBridgeMeasure`
on `AuxSpace L`. -/
def auxMeasure (L : LinearNetwork) (vStar : L.vertices) : Measure (AuxSpace L) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ L.vertices) (L.modifiedLaplacianInv vStar)).prod
    (Measure.pi fun _ : L.graph.edgeFinset ↦
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))

/-- Definitional expansion of `auxMeasure`. -/
theorem auxMeasure_def (L : LinearNetwork) (vStar : L.vertices) :
    auxMeasure L vStar =
      (multivariateGaussian (0 : EuclideanSpace ℝ L.vertices)
        (L.modifiedLaplacianInv vStar)).prod
        (Measure.pi fun _ : L.graph.edgeFinset ↦
          (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) := rfl

/-- `auxMeasure L vStar` is a probability measure. -/
scoped instance instIsProbabilityMeasureAuxMeasure (L : LinearNetwork) (vStar : L.vertices) :
    IsProbabilityMeasure (auxMeasure L vStar) := by
  rw [auxMeasure_def]; infer_instance

private lemma auxMeasure_map_fst (L : LinearNetwork) (vStar : L.vertices) :
    (auxMeasure L vStar).map Prod.fst =
      multivariateGaussian (0 : EuclideanSpace ℝ L.vertices) (L.modifiedLaplacianInv vStar) := by
  rw [auxMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma auxMeasure_map_snd (L : LinearNetwork) (vStar : L.vertices) :
    (auxMeasure L vStar).map Prod.snd =
      Measure.pi fun _ : L.graph.edgeFinset ↦
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  rw [auxMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma auxMeasure_map_edge (L : LinearNetwork) (vStar : L.vertices)
    (e : L.graph.edgeFinset) :
    (auxMeasure L vStar).map (fun ω : AuxSpace L ↦ ω.2 e) =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have hcomp : (fun ω : AuxSpace L ↦ ω.2 e) = (fun f ↦ f e) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply e) measurable_snd, auxMeasure_map_snd]
  exact (measurePreserving_eval _ e).map_eq

/-! ### 2. Base Interpolation Field `A₀` -/

/-- Linearly interpolated vertex Gaussian field `A_0(s)` on `L.Point`. -/
def auxBase (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) : ℝ :=
  ∑ v : L.vertices, L.interpWeight s v * ω.1 v

/-- Definitional expansion of `auxBase`. -/
theorem auxBase_def (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) :
    auxBase L s ω = ∑ v : L.vertices, L.interpWeight s v * ω.1 v := rfl

/-- At a vertex `u`, `auxBase L (L.vertex u) ω = ω.1 u`. -/
@[simp, grind =]
theorem auxBase_vertex (L : LinearNetwork) (u : L.vertices) (ω : AuxSpace L) :
    auxBase L (L.vertex u) ω = ω.1 u := by
  rw [auxBase_def, L.interpWeight_vertex]
  simp [Pi.single_apply]

/-- Inner-product representation `auxBase L s ω = ⟪toLp 2 (L.interpWeight s), ω.1⟫`. -/
theorem auxBase_eq_inner (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) :
    auxBase L s ω = ⟪WithLp.toLp 2 (L.interpWeight s), ω.1⟫ := by
  rw [auxBase_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]

/-- `auxBase L s` is measurable on `AuxSpace L`. -/
theorem measurable_auxBase (L : LinearNetwork) (s : L.Point) :
    Measurable (auxBase L s) := by
  have h : auxBase L s = fun ω ↦ ⟪WithLp.toLp 2 (L.interpWeight s), ω.1⟫ :=
    funext (auxBase_eq_inner L s)
  rw [h]
  exact (continuous_const.inner continuous_fst).measurable

private noncomputable def auxBaseRestrictCLM (L : LinearNetwork) (I : Finset L.Point) :
    EuclideanSpace ℝ L.vertices →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun s ↦ innerSL ℝ (WithLp.toLp 2 (L.interpWeight s.1))

private lemma auxBase_restrict_eq (L : LinearNetwork) (I : Finset L.Point) :
    (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxBase L s ω)) =
      (auxBaseRestrictCLM L I) ∘ Prod.fst := by
  ext ω s
  simp [auxBaseRestrictCLM, auxBase_eq_inner, Finset.restrict]

/-- `auxBase L` is a Gaussian process under `auxMeasure L vStar`. -/
theorem isGaussianProcess_auxBase (L : LinearNetwork) (vStar : L.vertices) :
    IsGaussianProcess (auxBase L) (auxMeasure L vStar) where
  hasGaussianLaw I := by
    rw [auxBase_restrict_eq]
    have hlaw_fst : HasGaussianLaw (Prod.fst : AuxSpace L → EuclideanSpace ℝ L.vertices)
        (auxMeasure L vStar) := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      rw [auxMeasure_map_fst]
      infer_instance
    exact hlaw_fst.map (auxBaseRestrictCLM L I)

/-- `auxBase L s` has expectation `0`. -/
theorem integral_auxBase (L : LinearNetwork) (vStar : L.vertices) (s : L.Point) :
    ∫ ω, auxBase L s ω ∂auxMeasure L vStar = 0 := by
  have hint : ∀ v : L.vertices,
      Integrable (fun ω : AuxSpace L ↦ L.interpWeight s v * ω.1 v) (auxMeasure L vStar) := by
    intro v
    have hfst : Integrable (fun u : EuclideanSpace ℝ L.vertices ↦ u v)
        ((auxMeasure L vStar).map Prod.fst) := by
      rw [auxMeasure_map_fst]
      have hid : HasGaussianLaw (id : EuclideanSpace ℝ L.vertices → EuclideanSpace ℝ L.vertices)
          (multivariateGaussian (0 : EuclideanSpace ℝ L.vertices)
            (L.modifiedLaplacianInv vStar)) := IsGaussian.hasGaussianLaw_id
      exact ((hid.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ))).eval v).integrable
    exact (hfst.comp_measurable measurable_fst).const_mul (L.interpWeight s v)
  simp_rw [auxBase_def]
  rw [integral_finsetSum Finset.univ fun v _ ↦ hint v]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [integral_const_mul]
  have hev : ∫ ω : AuxSpace L, ω.1 v ∂auxMeasure L vStar =
      ∫ u : EuclideanSpace ℝ L.vertices, u v ∂((auxMeasure L vStar).map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun u : EuclideanSpace ℝ L.vertices ↦ u v)
        ((auxMeasure L vStar).map Prod.fst))).symm
  rw [hev, auxMeasure_map_fst, TauCeti.Probability.integral_eval_multivariateGaussian]
  simp

/-- Covariance of `auxBase L` under `auxMeasure L vStar`:
`cov[A₀(s), A₀(t)] = w_sᵀ Δ(v*)⁻¹ w_t`. -/
theorem covariance_auxBase (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    cov[auxBase L s, auxBase L t; auxMeasure L vStar] =
      L.interpWeight s ⬝ᵥ (L.modifiedLaplacianInv vStar).mulVec (L.interpWeight t) := by
  have hs : auxBase L s = (fun u : EuclideanSpace ℝ L.vertices ↦
      ⟪WithLp.toLp 2 (L.interpWeight s), (1 : Matrix L.vertices L.vertices ℝ).toEuclideanLin
        u⟫) ∘ Prod.fst := by
    ext ω; simp [auxBase_eq_inner]
  have ht : auxBase L t = (fun u : EuclideanSpace ℝ L.vertices ↦
      ⟪WithLp.toLp 2 (L.interpWeight t), (1 : Matrix L.vertices L.vertices ℝ).toEuclideanLin
        u⟫) ∘ Prod.fst := by
    ext ω; simp [auxBase_eq_inner]
  rw [hs, ht, ← covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable,
    auxMeasure_map_fst,
    TauCeti.Probability.covariance_inner_matrix_multivariateGaussian 0
      (L.posDef_modifiedLaplacianInv vStar).posSemidef 1 1]
  simp

/-! ### 3. Edge Brownian Bridge Fields `A_e` and Their Sum -/

/-- Rescaling amplitude `√|ℓ_e|` on closed segment `ℓ_e` and `0` elsewhere on `L`. -/
def edgeBridgeScale (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) : ℝ :=
  @ite ℝ (s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) (Classical.propDecidable _)
    (Real.sqrt (L.edgeLen e)) 0

/-- Definitional expansion of `edgeBridgeScale`. -/
theorem edgeBridgeScale_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    edgeBridgeScale L e s =
      @ite ℝ (s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) (Classical.propDecidable _)
        (Real.sqrt (L.edgeLen e)) 0 := rfl

/-- Along any vertex `u`, `edgeBridgeScale` is `0` unless `u` is an endpoint of `e`. -/
theorem edgeBridgeScale_vertex_eq_zero_of_ne (L : LinearNetwork) (e : L.graph.edgeFinset)
    {u : L.vertices} (hs : u ≠ L.edgeSrc e) (ht : u ≠ L.edgeTgt e) :
    edgeBridgeScale L e (L.vertex u) = 0 := by
  rw [edgeBridgeScale_def]
  split_ifs with hmem
  · exfalso; rcases (L.mem_segment_vertex_iff e u).mp hmem with rfl | rfl <;> contradiction
  · rfl

/-- Edge Brownian bridge component `A_e(s)` on `L.Point`: equal to `√|ℓ_e| * B_e(segParam e s)`
along segment `ℓ_e` and `0` on `L \ ℓ_e`. -/
def auxEdge (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) (ω : AuxSpace L) : ℝ :=
  edgeBridgeScale L e s * ω.2 e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩

/-- Definitional expansion of `auxEdge`. -/
theorem auxEdge_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point)
    (ω : AuxSpace L) :
    auxEdge L e s ω =
      edgeBridgeScale L e s * ω.2 e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩ := rfl

/-- Piecewise `ite` form of `auxEdge` matching Equation `(1)` of the source paper. -/
theorem auxEdge_eq_ite (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point)
    (ω : AuxSpace L) :
    auxEdge L e s ω =
      @ite ℝ (s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) (Classical.propDecidable _)
        (Real.sqrt (L.edgeLen e) * ω.2 e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) 0 := by
  rw [auxEdge_def, edgeBridgeScale_def]; split_ifs <;> simp

/-- `auxEdge L e s` is measurable on `AuxSpace L`. -/
theorem measurable_auxEdge (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    Measurable (auxEdge L e s) := by
  have h : auxEdge L e s = fun ω : AuxSpace L ↦
      edgeBridgeScale L e s * ω.2 e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩ := rfl
  have hev : Measurable (fun ω : AuxSpace L ↦
      ω.2 e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) :=
    (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply e).comp measurable_snd)
  rw [h]
  exact measurable_const.mul hev

private lemma ae_eval_zero_stdBrownianBridgeMeasure :
    ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 0 = 0 := by
  have hlaw : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ γ 0) = Measure.dirac 0 := by
    have hvar : (⟨((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)),
        mul_nonneg (0 : unitInterval).2.1 (sub_nonneg.mpr (0 : unitInterval).2.2)⟩ : ℝ≥0) =
        (0 : ℝ≥0) := by
      apply NNReal.coe_injective
      change (0 : ℝ) * (1 - 0) = 0
      ring
    rw [(hasLaw_eval_stdBrownianBridgeMeasure (0 : unitInterval)).map_eq, hvar,
      gaussianReal_zero_var]
  have hnull : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {γ | γ 0 ≠ 0} = 0 := by
    have hpre : ({γ : C(unitInterval, ℝ) | γ 0 ≠ 0} : Set C(unitInterval, ℝ)) =
        (fun γ : C(unitInterval, ℝ) ↦ γ 0) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply (ContinuousMap.measurable_eval 0)
      (measurableSet_singleton (0 : ℝ)).compl, hlaw]
    simp
  exact ae_iff.mpr (by simpa [ne_eq] using hnull)

private lemma ae_eval_one_stdBrownianBridgeMeasure :
    ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 1 = 0 := by
  have hlaw : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ γ 1) = Measure.dirac 0 := by
    have hvar : (⟨((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ)),
        mul_nonneg (1 : unitInterval).2.1 (sub_nonneg.mpr (1 : unitInterval).2.2)⟩ : ℝ≥0) =
        (0 : ℝ≥0) := by
      apply NNReal.coe_injective
      change (1 : ℝ) * (1 - 1) = 0
      ring
    rw [(hasLaw_eval_stdBrownianBridgeMeasure (1 : unitInterval)).map_eq, hvar,
      gaussianReal_zero_var]
  have hnull : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {γ | γ 1 ≠ 0} = 0 := by
    have hpre : ({γ : C(unitInterval, ℝ) | γ 1 ≠ 0} : Set C(unitInterval, ℝ)) =
        (fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply (ContinuousMap.measurable_eval 1)
      (measurableSet_singleton (0 : ℝ)).compl, hlaw]
    simp
  exact ae_iff.mpr (by simpa [ne_eq] using hnull)

/-- At every vertex `u : L.vertices`, `auxEdge L e (L.vertex u) = 0` almost surely. -/
theorem auxEdge_vertex_ae_eq_zero (L : LinearNetwork) (vStar : L.vertices)
    (e : L.graph.edgeFinset) (u : L.vertices) :
    auxEdge L e (L.vertex u) =ᵐ[auxMeasure L vStar] 0 := by
  by_cases hsrc : u = L.edgeSrc e
  · subst hsrc
    have hcomp : ∀ ω : AuxSpace L, auxEdge L e (L.vertex (L.edgeSrc e)) ω =
        Real.sqrt (L.edgeLen e) * (ω.2 e) 0 := fun ω ↦ by
      rw [auxEdge_eq_ite]
      split_ifs with hmem
      · congr 2; ext1; exact L.segParam_vertex_src e
      · exact absurd (left_mem_segment ℝ _ _) hmem
    have hae : ∀ᵐ ω : AuxSpace L ∂auxMeasure L vStar, (ω.2 e) 0 = 0 := by
      have hmap : MeasurePreserving (fun ω : AuxSpace L ↦ ω.2 e) (auxMeasure L vStar)
          stdBrownianBridgeMeasure :=
        ⟨((measurable_pi_apply e).comp measurable_snd), auxMeasure_map_edge L vStar e⟩
      exact hmap.quasiMeasurePreserving.ae ae_eval_zero_stdBrownianBridgeMeasure
    filter_upwards [hae] with ω hω
    rw [hcomp ω, hω, mul_zero]; rfl
  · by_cases htgt : u = L.edgeTgt e
    · subst htgt
      have hcomp : ∀ ω : AuxSpace L, auxEdge L e (L.vertex (L.edgeTgt e)) ω =
          Real.sqrt (L.edgeLen e) * (ω.2 e) 1 := fun ω ↦ by
        rw [auxEdge_eq_ite]
        split_ifs with hmem
        · congr 2; ext1; exact L.segParam_vertex_tgt e
        · exact absurd (right_mem_segment ℝ _ _) hmem
      have hae : ∀ᵐ ω : AuxSpace L ∂auxMeasure L vStar, (ω.2 e) 1 = 0 := by
        have hmap : MeasurePreserving (fun ω : AuxSpace L ↦ ω.2 e) (auxMeasure L vStar)
            stdBrownianBridgeMeasure :=
          ⟨((measurable_pi_apply e).comp measurable_snd), auxMeasure_map_edge L vStar e⟩
        exact hmap.quasiMeasurePreserving.ae ae_eval_one_stdBrownianBridgeMeasure
      filter_upwards [hae] with ω hω
      rw [hcomp ω, hω, mul_zero]; rfl
    · refine ae_of_all _ fun ω ↦ ?_
      rw [auxEdge_def, edgeBridgeScale_vertex_eq_zero_of_ne L e hsrc htgt, zero_mul]; rfl

/-- Each edge Brownian bridge field `auxEdge L e` is a Gaussian process under `auxMeasure L vStar`.
-/
theorem isGaussianProcess_auxEdge (L : LinearNetwork) (vStar : L.vertices)
    (e : L.graph.edgeFinset) :
    IsGaussianProcess (auxEdge L e) (auxMeasure L vStar) := by
  have hmap_gp : IsGaussianProcess
      (fun (s : L.Point) (γ : C(unitInterval, ℝ)) ↦
        edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩)
      stdBrownianBridgeMeasure :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.comp_right
      (fun s : L.Point ↦ (⟨L.segParam e s, L.segParam_mem_Icc e s⟩ : unitInterval))).smul
      (edgeBridgeScale L e)
  refine ⟨fun I ↦ ?_⟩
  have hlaw := hmap_gp.hasGaussianLaw I
  have heq : (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxEdge L e s ω)) =
      (fun γ : C(unitInterval, ℝ) ↦ I.restrict
        (fun s ↦ edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩)) ∘
      (fun ω : AuxSpace L ↦ ω.2 e) := rfl
  have hm_e : Measurable (fun ω : AuxSpace L ↦ ω.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hm_r : Measurable (fun γ : C(unitInterval, ℝ) ↦ I.restrict
      (fun s ↦ edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩)) :=
    measurable_pi_iff.mpr fun s ↦ measurable_const.mul (ContinuousMap.measurable_eval _)
  refine ⟨(hm_r.comp hm_e).aemeasurable, ?_⟩
  rw [heq, ← Measure.map_map hm_r hm_e, auxMeasure_map_edge]
  exact hlaw.isGaussian_map

/-- `auxEdge L e s` has expectation `0`. -/
theorem integral_auxEdge (L : LinearNetwork) (vStar : L.vertices) (e : L.graph.edgeFinset)
    (s : L.Point) : ∫ ω, auxEdge L e s ω ∂auxMeasure L vStar = 0 := by
  have hm_e : Measurable (fun ω : AuxSpace L ↦ ω.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hm_f : Measurable (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) :=
    measurable_const.mul (ContinuousMap.measurable_eval _)
  change ∫ ω : AuxSpace L, (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) (ω.2 e)
    ∂auxMeasure L vStar = 0
  rw [← integral_map hm_e.aemeasurable hm_f.aestronglyMeasurable, auxMeasure_map_edge,
    integral_const_mul, integral_eval_stdBrownianBridgeMeasure, mul_zero]

/-- Explicit covariance kernel of the rescaled Brownian bridge `auxEdge L e`. -/
def edgeBridgeCov (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) : ℝ :=
  edgeBridgeScale L e s * edgeBridgeScale L e t *
    (min (L.segParam e s) (L.segParam e t) - L.segParam e s * L.segParam e t)

/-- Definitional expansion of `edgeBridgeCov`. -/
theorem edgeBridgeCov_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) :
    edgeBridgeCov L e s t = edgeBridgeScale L e s * edgeBridgeScale L e t *
      (min (L.segParam e s) (L.segParam e t) - L.segParam e s * L.segParam e t) := rfl

/-- `edgeBridgeCov` vanishes whenever either argument is a vertex `L.vertex u`. -/
@[simp, grind =]
theorem edgeBridgeCov_vertex_left (L : LinearNetwork) (e : L.graph.edgeFinset) (u : L.vertices)
    (t : L.Point) : edgeBridgeCov L e (L.vertex u) t = 0 := by
  by_cases hsrc : u = L.edgeSrc e
  · subst hsrc; simp [edgeBridgeCov_def, (L.segParam_mem_Icc e t).1]
  · by_cases htgt : u = L.edgeTgt e
    · subst htgt; simp [edgeBridgeCov_def, (L.segParam_mem_Icc e t).2]
    · rw [edgeBridgeCov_def, edgeBridgeScale_vertex_eq_zero_of_ne L e hsrc htgt,
        zero_mul, zero_mul]

/-- `edgeBridgeCov` vanishes whenever the second argument is a vertex `L.vertex u`. -/
@[simp, grind =]
theorem edgeBridgeCov_vertex_right (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point)
    (u : L.vertices) : edgeBridgeCov L e s (L.vertex u) = 0 := by
  by_cases hsrc : u = L.edgeSrc e
  · subst hsrc; simp [edgeBridgeCov_def, (L.segParam_mem_Icc e s).1]
  · by_cases htgt : u = L.edgeTgt e
    · subst htgt; simp [edgeBridgeCov_def, (L.segParam_mem_Icc e s).2]
    · rw [edgeBridgeCov_def, edgeBridgeScale_vertex_eq_zero_of_ne L e hsrc htgt,
        mul_zero, zero_mul]

/-- Covariance of `auxEdge L e` under `auxMeasure L vStar`. -/
theorem covariance_auxEdge (L : LinearNetwork) (vStar : L.vertices) (e : L.graph.edgeFinset)
    (s t : L.Point) :
    cov[auxEdge L e s, auxEdge L e t; auxMeasure L vStar] = edgeBridgeCov L e s t := by
  have hs : auxEdge L e s = (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) ∘
      (fun ω : AuxSpace L ↦ ω.2 e) := rfl
  have ht : auxEdge L e t = (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e t * γ ⟨L.segParam e t, L.segParam_mem_Icc e t⟩) ∘
      (fun ω : AuxSpace L ↦ ω.2 e) := rfl
  have hm_e : Measurable (fun ω : AuxSpace L ↦ ω.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hm_s : Measurable (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩) :=
    measurable_const.mul (ContinuousMap.measurable_eval _)
  have hm_t : Measurable (fun γ : C(unitInterval, ℝ) ↦
      edgeBridgeScale L e t * γ ⟨L.segParam e t, L.segParam_mem_Icc e t⟩) :=
    measurable_const.mul (ContinuousMap.measurable_eval _)
  rw [hs, ht, ← covariance_map hm_s.aestronglyMeasurable hm_t.aestronglyMeasurable
    hm_e.aemeasurable, auxMeasure_map_edge, covariance_const_mul_left,
    covariance_const_mul_right, covariance_eval_stdBrownianBridgeMeasure,
    edgeBridgeCov_def, mul_assoc]

/-- Sum of all independent edge Brownian bridge fields `∑ e, A_e(s)`. -/
def auxEdgeSum (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) : ℝ :=
  ∑ e : L.graph.edgeFinset, auxEdge L e s ω

/-- Definitional expansion of `auxEdgeSum`. -/
theorem auxEdgeSum_def (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) :
    auxEdgeSum L s ω = ∑ e : L.graph.edgeFinset, auxEdge L e s ω := rfl

/-- `auxEdgeSum L s` is measurable on `AuxSpace L`. -/
theorem measurable_auxEdgeSum (L : LinearNetwork) (s : L.Point) :
    Measurable (auxEdgeSum L s) := by
  have h : auxEdgeSum L s = fun ω ↦ ∑ e : L.graph.edgeFinset, auxEdge L e s ω := rfl
  rw [h]
  exact Finset.measurable_sum Finset.univ fun e _ ↦ measurable_auxEdge L e s

/-- Mutual independence of the coordinate edge Brownian bridges under `auxMeasure L vStar`. -/
theorem iIndepFun_auxEdgePaths (L : LinearNetwork) (vStar : L.vertices) :
    iIndepFun (fun e (ω : AuxSpace L) ↦ ω.2 e) (auxMeasure L vStar) := by
  have hm : ∀ e : L.graph.edgeFinset,
      AEMeasurable (fun ω : AuxSpace L ↦ ω.2 e) (auxMeasure L vStar) :=
    fun e ↦ ((measurable_pi_apply e).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hcomp : (fun (ω : AuxSpace L) (e : L.graph.edgeFinset) ↦ ω.2 e) = Prod.snd := rfl
  rw [hcomp, auxMeasure_map_snd]
  congr 1; funext e; exact (auxMeasure_map_edge L vStar e).symm

/-- Pairwise independence of `auxEdge L e₁ s₁` and `auxEdge L e₂ s₂` for distinct edges. -/
theorem indepFun_auxEdge_of_ne (L : LinearNetwork) (vStar : L.vertices)
    {e₁ e₂ : L.graph.edgeFinset} (hne : e₁ ≠ e₂) (s₁ s₂ : L.Point) :
    IndepFun (auxEdge L e₁ s₁) (auxEdge L e₂ s₂) (auxMeasure L vStar) := by
  have hind := (iIndepFun_auxEdgePaths L vStar).indepFun hne
  exact hind.comp
    (measurable_const.mul (ContinuousMap.measurable_eval _))
    (measurable_const.mul (ContinuousMap.measurable_eval _))

/-- `auxEdgeSum L` is a Gaussian process under `auxMeasure L vStar`. -/
theorem isGaussianProcess_auxEdgeSum (L : LinearNetwork) (vStar : L.vertices) :
    IsGaussianProcess (auxEdgeSum L) (auxMeasure L vStar) where
  hasGaussianLaw I := by
    have hcomp : ∀ e : L.graph.edgeFinset,
        HasGaussianLaw (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxEdge L e s ω))
          (auxMeasure L vStar) :=
      fun e ↦ (isGaussianProcess_auxEdge L vStar e).hasGaussianLaw I
    have hind : iIndepFun (fun (e : L.graph.edgeFinset) (ω : AuxSpace L) ↦
        I.restrict (fun s ↦ auxEdge L e s ω)) (auxMeasure L vStar) :=
      (iIndepFun_auxEdgePaths L vStar).comp
        (fun e γ ↦ I.restrict (fun s ↦
          edgeBridgeScale L e s * γ ⟨L.segParam e s, L.segParam_mem_Icc e s⟩))
        (fun e ↦ measurable_pi_iff.mpr fun s ↦
          measurable_const.mul (ContinuousMap.measurable_eval _))
    let sumCLM : (L.graph.edgeFinset → (I → ℝ)) →L[ℝ] (I → ℝ) :=
      ∑ e : L.graph.edgeFinset, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (I → ℝ)) e
    have hsum : (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxEdgeSum L s ω)) =
        sumCLM ∘ (fun ω (e : L.graph.edgeFinset) ↦
          I.restrict (fun s ↦ auxEdge L e s ω)) := by
      ext ω s
      simp [sumCLM, sum_apply, Finset.sum_apply, auxEdgeSum_def]
    rw [hsum]
    exact (hind.hasGaussianLaw hcomp).map sumCLM

/-- `auxEdgeSum L s` has expectation `0`. -/
theorem integral_auxEdgeSum (L : LinearNetwork) (vStar : L.vertices) (s : L.Point) :
    ∫ ω, auxEdgeSum L s ω ∂auxMeasure L vStar = 0 := by
  have h : auxEdgeSum L s = fun ω ↦ ∑ e : L.graph.edgeFinset, auxEdge L e s ω := rfl
  rw [h, integral_finsetSum Finset.univ fun e _ ↦
    ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval s).integrable]
  exact Finset.sum_eq_zero fun e _ ↦ integral_auxEdge L vStar e s

/-- Covariance of `auxEdgeSum L` under `auxMeasure L vStar`. -/
theorem covariance_auxEdgeSum (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    cov[auxEdgeSum L s, auxEdgeSum L t; auxMeasure L vStar] =
      ∑ e : L.graph.edgeFinset, edgeBridgeCov L e s t := by
  have hs : auxEdgeSum L s = fun ω ↦ ∑ e : L.graph.edgeFinset, auxEdge L e s ω := rfl
  have ht : auxEdgeSum L t = fun ω ↦ ∑ e : L.graph.edgeFinset, auxEdge L e t ω := rfl
  rw [hs, ht, covariance_fun_sum_fun_sum
    (fun e ↦ ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval s).memLp_two)
    (fun e ↦ ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval t).memLp_two)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single e (fun e' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ e) h)]
  · exact covariance_auxEdge L vStar e s t
  · exact (indepFun_auxEdge_of_ne L vStar hne.symm s t).covariance_eq_zero
      ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval s).memLp_two
      ((isGaussianProcess_auxEdge L vStar e').hasGaussianLaw_eval t).memLp_two

/-! ### 4. Auxiliary GRF `A(s) = A₀(s) + ∑ e, A_e(s)` -/

/-- Auxiliary Gaussian random field `A(s) = A₀(s) + ∑ e, A_e(s)` on `L.Point`. -/
def auxGRF (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) : ℝ :=
  auxBase L s ω + auxEdgeSum L s ω

/-- Definitional expansion of `auxGRF`. -/
theorem auxGRF_def (L : LinearNetwork) (s : L.Point) (ω : AuxSpace L) :
    auxGRF L s ω = auxBase L s ω + auxEdgeSum L s ω := rfl

/-- `auxGRF L s` is measurable on `AuxSpace L`. -/
theorem measurable_auxGRF (L : LinearNetwork) (s : L.Point) :
    Measurable (auxGRF L s) :=
  (measurable_auxBase L s).add (measurable_auxEdgeSum L s)

/-- Independence of `auxBase L` and `auxEdgeSum L` finite-dimensional projections under
`auxMeasure L vStar`. -/
theorem indepFun_auxBase_auxEdgeSum_restrict (L : LinearNetwork) (vStar : L.vertices)
    (I J : Finset L.Point) :
    IndepFun
      (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxBase L s ω))
      (fun ω : AuxSpace L ↦ J.restrict (fun s ↦ auxEdgeSum L s ω))
      (auxMeasure L vStar) := by
  have hm₁ : Measurable (fun u : EuclideanSpace ℝ L.vertices ↦
      I.restrict (fun s ↦ ∑ v : L.vertices, L.interpWeight s v * u v)) :=
    measurable_pi_iff.mpr fun s ↦ Finset.measurable_sum Finset.univ fun v _ ↦
      measurable_const.mul (Continuous.measurable (PiLp.continuous_apply 2 _ v))
  have hm₂ : Measurable (fun f : L.graph.edgeFinset → C(unitInterval, ℝ) ↦
      J.restrict (fun s ↦ ∑ e : L.graph.edgeFinset,
        edgeBridgeScale L e s * f e ⟨L.segParam e s, L.segParam_mem_Icc e s⟩)) :=
    measurable_pi_iff.mpr fun s ↦ Finset.measurable_sum Finset.univ fun e _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply e))
  exact indepFun_prod hm₁ hm₂

/-- Scalar independence of `auxBase L s` and `auxEdgeSum L t` under `auxMeasure L vStar`. -/
theorem indepFun_auxBase_auxEdgeSum (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    IndepFun (auxBase L s) (auxEdgeSum L t) (auxMeasure L vStar) := by
  have h1 : auxBase L s = (fun u : EuclideanSpace ℝ L.vertices ↦
      ∑ v : L.vertices, L.interpWeight s v * u v) ∘ Prod.fst := rfl
  have h2 : auxEdgeSum L t = (fun f : L.graph.edgeFinset → C(unitInterval, ℝ) ↦
      ∑ e : L.graph.edgeFinset,
        edgeBridgeScale L e t * f e ⟨L.segParam e t, L.segParam_mem_Icc e t⟩) ∘ Prod.snd := rfl
  have hm₁ : Measurable (fun u : EuclideanSpace ℝ L.vertices ↦
      ∑ v : L.vertices, L.interpWeight s v * u v) :=
    Finset.measurable_sum Finset.univ fun v _ ↦
      measurable_const.mul (Continuous.measurable (PiLp.continuous_apply 2 _ v))
  have hm₂ : Measurable (fun f : L.graph.edgeFinset → C(unitInterval, ℝ) ↦
      ∑ e : L.graph.edgeFinset,
        edgeBridgeScale L e t * f e ⟨L.segParam e t, L.segParam_mem_Icc e t⟩) :=
    Finset.measurable_sum Finset.univ fun e _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply e))
  rw [h1, h2]
  exact indepFun_prod hm₁ hm₂

/-- `auxGRF L` is a Gaussian process under `auxMeasure L vStar`. -/
theorem isGaussianProcess_auxGRF (L : LinearNetwork) (vStar : L.vertices) :
    IsGaussianProcess (auxGRF L) (auxMeasure L vStar) where
  hasGaussianLaw I := by
    have hpair := (indepFun_auxBase_auxEdgeSum_restrict L vStar I I).hasGaussianLaw
      ((isGaussianProcess_auxBase L vStar).hasGaussianLaw I)
      ((isGaussianProcess_auxEdgeSum L vStar).hasGaussianLaw I)
    let addCLM : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) + ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)
    have hcomp : (fun ω : AuxSpace L ↦ I.restrict (fun s ↦ auxGRF L s ω)) =
        addCLM ∘ (fun ω : AuxSpace L ↦
          (I.restrict (fun s ↦ auxBase L s ω), I.restrict (fun s ↦ auxEdgeSum L s ω))) := by
      ext ω s; simp [addCLM, auxGRF_def]
    rw [hcomp]
    exact hpair.map addCLM

/-- `auxGRF L s` has expectation `0`. -/
theorem integral_auxGRF (L : LinearNetwork) (vStar : L.vertices) (s : L.Point) :
    ∫ ω, auxGRF L s ω ∂auxMeasure L vStar = 0 := by
  simp_rw [auxGRF_def]
  rw [integral_add ((isGaussianProcess_auxBase L vStar).hasGaussianLaw_eval s).integrable
    ((isGaussianProcess_auxEdgeSum L vStar).hasGaussianLaw_eval s).integrable,
    integral_auxBase, integral_auxEdgeSum, add_zero]

/-- Covariance of `auxGRF L` under `auxMeasure L vStar`:
`cov[A(s), A(t)] = w_sᵀ Δ(v*)⁻¹ w_t + ∑ e, edgeBridgeCov L e s t`. -/
theorem covariance_auxGRF (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    cov[auxGRF L s, auxGRF L t; auxMeasure L vStar] =
      L.interpWeight s ⬝ᵥ (L.modifiedLaplacianInv vStar).mulVec (L.interpWeight t) +
        ∑ e : L.graph.edgeFinset, edgeBridgeCov L e s t := by
  have hb_s := ((isGaussianProcess_auxBase L vStar).hasGaussianLaw_eval s).memLp_two
  have hb_t := ((isGaussianProcess_auxBase L vStar).hasGaussianLaw_eval t).memLp_two
  have he_s := ((isGaussianProcess_auxEdgeSum L vStar).hasGaussianLaw_eval s).memLp_two
  have he_t := ((isGaussianProcess_auxEdgeSum L vStar).hasGaussianLaw_eval t).memLp_two
  have hc1 : cov[auxBase L s, auxEdgeSum L t; auxMeasure L vStar] = 0 :=
    (indepFun_auxBase_auxEdgeSum L vStar s t).covariance_eq_zero hb_s he_t
  have hc2 : cov[auxEdgeSum L s, auxBase L t; auxMeasure L vStar] = 0 :=
    (indepFun_auxBase_auxEdgeSum L vStar t s).symm.covariance_eq_zero he_s hb_t
  change cov[auxBase L s + auxEdgeSum L s, auxBase L t + auxEdgeSum L t; auxMeasure L vStar] = _
  rw [covariance_add_left hb_s he_s (hb_t.add he_t),
    covariance_add_right hb_s hb_t he_t, covariance_add_right he_s hb_t he_t,
    hc1, hc2, add_zero, zero_add, covariance_auxBase, covariance_auxEdgeSum]

/-! ### 5. Edge Variogram, Reference-Vertex Invariance, and Resistance Metric -/

/-- Edge Brownian bridge variogram `Var[A_e(s) - A_e(t)]`. -/
def edgeBridgeVar (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) : ℝ :=
  edgeBridgeCov L e s s + edgeBridgeCov L e t t - 2 * edgeBridgeCov L e s t

/-- Definitional expansion of `edgeBridgeVar`. -/
theorem edgeBridgeVar_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) :
    edgeBridgeVar L e s t =
      edgeBridgeCov L e s s + edgeBridgeCov L e t t - 2 * edgeBridgeCov L e s t := rfl

/-- `edgeBridgeVar L e s t` equals `Var[A_e(s) - A_e(t)]`. -/
theorem edgeBridgeVar_eq_variance (L : LinearNetwork) (vStar : L.vertices)
    (e : L.graph.edgeFinset) (s t : L.Point) :
    Var[fun ω ↦ auxEdge L e s ω - auxEdge L e t ω; auxMeasure L vStar] =
      edgeBridgeVar L e s t := by
  have hs := ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval s).memLp_two
  have ht := ((isGaussianProcess_auxEdge L vStar e).hasGaussianLaw_eval t).memLp_two
  rw [show (fun ω ↦ auxEdge L e s ω - auxEdge L e t ω) = auxEdge L e s - auxEdge L e t from rfl,
    variance_sub hs ht, ← covariance_self hs.aemeasurable, ← covariance_self ht.aemeasurable,
    covariance_auxEdge, covariance_auxEdge, covariance_auxEdge, edgeBridgeVar_def]
  ring

/-- `edgeBridgeVar L e s t` is nonnegative. -/
theorem edgeBridgeVar_nonneg (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) :
    0 ≤ edgeBridgeVar L e s t := by
  obtain ⟨vStar⟩ := L.connected.nonempty
  rw [← edgeBridgeVar_eq_variance L vStar e s t]
  exact variance_nonneg _ _

@[simp, grind =] theorem edgeBridgeVar_self (L : LinearNetwork) (e : L.graph.edgeFinset)
    (s : L.Point) : edgeBridgeVar L e s s = 0 := by
  rw [edgeBridgeVar_def]; ring

/-- Symmetry of `edgeBridgeVar`. -/
theorem edgeBridgeVar_symm (L : LinearNetwork) (e : L.graph.edgeFinset) (s t : L.Point) :
    edgeBridgeVar L e s t = edgeBridgeVar L e t s := by
  have hcov : edgeBridgeCov L e s t = edgeBridgeCov L e t s := by
    rw [edgeBridgeCov_def, edgeBridgeCov_def, mul_comm (edgeBridgeScale L e s),
      min_comm, mul_comm (L.segParam e s)]
  rw [edgeBridgeVar_def, edgeBridgeVar_def, hcov]; ring

/-- `edgeBridgeVar` vanishes on any pair of vertices. -/
@[simp, grind =] theorem edgeBridgeVar_vertex (L : LinearNetwork) (e : L.graph.edgeFinset)
    (u v : L.vertices) : edgeBridgeVar L e (L.vertex u) (L.vertex v) = 0 := by
  simp [edgeBridgeVar_def]

/-- Explicit formula for `edgeBridgeVar L e s t` when both `s` and `t` lie on closed edge `e`. -/
theorem edgeBridgeVar_same_segment (L : LinearNetwork) (e : L.graph.edgeFinset)
    {s t : L.Point} (hs : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1)
    (ht : t.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    edgeBridgeVar L e s t = L.edgeLen e *
      (|L.segParam e s - L.segParam e t| * (1 - |L.segParam e s - L.segParam e t|)) := by
  set a := L.segParam e s; set b := L.segParam e t
  have hlen : (Real.sqrt (L.edgeLen e)) ^ 2 = L.edgeLen e :=
    Real.sq_sqrt (L.edgeLen_pos e).le
  have hscale_s : edgeBridgeScale L e s = Real.sqrt (L.edgeLen e) := by
    rw [edgeBridgeScale_def]; split_ifs; rfl
  have hscale_t : edgeBridgeScale L e t = Real.sqrt (L.edgeLen e) := by
    rw [edgeBridgeScale_def]; split_ifs; rfl
  have hmin : a * (1 - a) + b * (1 - b) - 2 * (min a b - a * b) =
      |a - b| * (1 - |a - b|) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  rw [edgeBridgeVar_def, edgeBridgeCov_def, edgeBridgeCov_def, edgeBridgeCov_def,
    hscale_s, hscale_t]
  simp only [min_self]
  calc Real.sqrt (L.edgeLen e) * Real.sqrt (L.edgeLen e) * (a - a * a) +
        Real.sqrt (L.edgeLen e) * Real.sqrt (L.edgeLen e) * (b - b * b) -
        2 * (Real.sqrt (L.edgeLen e) * Real.sqrt (L.edgeLen e) * (min a b - a * b))
      = L.edgeLen e * (a * (1 - a) + b * (1 - b) - 2 * (min a b - a * b)) := by
        rw [← sq, hlen]; ring
    _ = L.edgeLen e * (|a - b| * (1 - |a - b|)) := by rw [hmin]

/-- Explicit formula for `edgeBridgeVar L e s t` when `s` lies on edge `e` and `t` does not. -/
theorem edgeBridgeVar_of_mem_not_mem (L : LinearNetwork) (e : L.graph.edgeFinset)
    {s t : L.Point} (hs : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1)
    (ht : t.1 ∉ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    edgeBridgeVar L e s t = L.edgeLen e * (L.segParam e s * (1 - L.segParam e s)) := by
  have hscale_s : edgeBridgeScale L e s = Real.sqrt (L.edgeLen e) := by
    rw [edgeBridgeScale_def]; split_ifs; rfl
  have hscale_t : edgeBridgeScale L e t = 0 := by
    rw [edgeBridgeScale_def]; split_ifs; rfl
  rw [edgeBridgeVar_def, edgeBridgeCov_def, edgeBridgeCov_def, edgeBridgeCov_def,
    hscale_s, hscale_t]
  simp only [min_self, mul_zero, zero_mul, sub_zero, ← sq, Real.sq_sqrt (L.edgeLen_pos e).le]
  ring

/-- Reference-vertex-dependent variogram `Var[A(s) - A(t)]` under `auxMeasure L vStar`. -/
def resistanceMetricFor (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) : ℝ :=
  Var[fun ω ↦ auxGRF L s ω - auxGRF L t ω; auxMeasure L vStar]

/-- Definitional expansion of `resistanceMetricFor`. -/
theorem resistanceMetricFor_def (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    resistanceMetricFor L vStar s t =
      Var[fun ω ↦ auxGRF L s ω - auxGRF L t ω; auxMeasure L vStar] := rfl

/-- Explicit `vStar`-independent algebraic formula for `resistanceMetricFor L vStar s t`:
`(w_s - w_t)ᵀ L_N⁺ (w_s - w_t) + ∑ e, edgeBridgeVar L e s t`. -/
theorem resistanceMetricFor_eq (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    resistanceMetricFor L vStar s t =
      (L.interpWeight s - L.interpWeight t) ⬝ᵥ
        L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
          (L.interpWeight s - L.interpWeight t) +
      ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t := by
  have hs := ((isGaussianProcess_auxGRF L vStar).hasGaussianLaw_eval s).memLp_two
  have ht := ((isGaussianProcess_auxGRF L vStar).hasGaussianLaw_eval t).memLp_two
  rw [resistanceMetricFor_def,
    show (fun ω ↦ auxGRF L s ω - auxGRF L t ω) = auxGRF L s - auxGRF L t from rfl,
    variance_sub hs ht, ← covariance_self hs.aemeasurable, ← covariance_self ht.aemeasurable,
    covariance_auxGRF, covariance_auxGRF, covariance_auxGRF]
  set M := L.modifiedLaplacianInv vStar
  have hM_symm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (L.isHermitian_modifiedLaplacianInv vStar).eq
  have hbase : L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight s) +
      L.interpWeight t ⬝ᵥ M.mulVec (L.interpWeight t) -
      2 * (L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight t)) =
      (L.interpWeight s - L.interpWeight t) ⬝ᵥ M.mulVec (L.interpWeight s - L.interpWeight t) := by
    have hcomm : L.interpWeight t ⬝ᵥ M.mulVec (L.interpWeight s) =
        L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, dotProduct_comm]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm]; ring
  have hedge : (∑ e : L.graph.edgeFinset, edgeBridgeCov L e s s) +
      (∑ e : L.graph.edgeFinset, edgeBridgeCov L e t t) -
      2 * (∑ e : L.graph.edgeFinset, edgeBridgeCov L e s t) =
      ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t := by
    simp_rw [edgeBridgeVar_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_d : ∑ v : L.vertices, (L.interpWeight s - L.interpWeight t) v = 0 := by
    simp_rw [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, L.sum_interpWeight, L.sum_interpWeight, sub_self]
  calc L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight s) + ∑ e, edgeBridgeCov L e s s -
        2 * (L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight t) + ∑ e, edgeBridgeCov L e s t) +
        (L.interpWeight t ⬝ᵥ M.mulVec (L.interpWeight t) + ∑ e, edgeBridgeCov L e t t)
      = (L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight s) +
          L.interpWeight t ⬝ᵥ M.mulVec (L.interpWeight t) -
          2 * (L.interpWeight s ⬝ᵥ M.mulVec (L.interpWeight t))) +
        ((∑ e, edgeBridgeCov L e s s) + (∑ e, edgeBridgeCov L e t t) -
          2 * (∑ e, edgeBridgeCov L e s t)) := by ring
    _ = (L.interpWeight s - L.interpWeight t) ⬝ᵥ M.mulVec (L.interpWeight s - L.interpWeight t) +
        ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t := by rw [hbase, hedge]
    _ = (L.interpWeight s - L.interpWeight t) ⬝ᵥ
          L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
            (L.interpWeight s - L.interpWeight t) +
        ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t := by
      rw [L.dotProduct_modifiedLaplacianInv_mulVec_of_sum_eq_zero vStar hsum_d]

/-- **`v*`-invariance of the resistance variogram.** -/
theorem resistanceMetricFor_eq_of_vertices (L : LinearNetwork) (v₁ v₂ : L.vertices)
    (s t : L.Point) :
    resistanceMetricFor L v₁ s t = resistanceMetricFor L v₂ s t := by
  rw [resistanceMetricFor_eq, resistanceMetricFor_eq]

namespace LinearNetwork

/-- Resistance distance `d_R(s, t) = Var[A(s) - A(t)]` on `L.Point` (`\eqref{metric}`). -/
def resistanceMetric (L : LinearNetwork) (s t : L.Point) : ℝ :=
  resistanceMetricFor L L.connected.nonempty.some s t

/-- Explicit `vStar`-independent formula for `L.resistanceMetric s t`. -/
theorem resistanceMetric_eq (L : LinearNetwork) (s t : L.Point) :
    L.resistanceMetric s t =
      (L.interpWeight s - L.interpWeight t) ⬝ᵥ
        L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
          (L.interpWeight s - L.interpWeight t) +
      ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t :=
  resistanceMetricFor_eq L L.connected.nonempty.some s t

/-- Nonnegativity of `resistanceMetric`. -/
theorem resistanceMetric_nonneg (L : LinearNetwork) (s t : L.Point) :
    0 ≤ L.resistanceMetric s t := by
  rw [resistanceMetric]
  exact variance_nonneg _ _

@[simp, grind =] theorem resistanceMetric_self (L : LinearNetwork) (s : L.Point) :
    L.resistanceMetric s s = 0 := by
  simp [resistanceMetric_eq]

/-- Symmetry of `resistanceMetric`. -/
theorem resistanceMetric_symm (L : LinearNetwork) (s t : L.Point) :
    L.resistanceMetric s t = L.resistanceMetric t s := by
  have h1 : (L.interpWeight s - L.interpWeight t) ⬝ᵥ
      L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
        (L.interpWeight s - L.interpWeight t) =
      (L.interpWeight t - L.interpWeight s) ⬝ᵥ
      L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
        (L.interpWeight t - L.interpWeight s) := by
    rw [← neg_sub (L.interpWeight t) (L.interpWeight s), Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg]
  have h2 : ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t =
      ∑ e : L.graph.edgeFinset, edgeBridgeVar L e t s :=
    Finset.sum_congr rfl fun e _ ↦ edgeBridgeVar_symm L e s t
  rw [resistanceMetric_eq, resistanceMetric_eq, h1, h2]

/-- On any pair of vertices `u, v`, `L.resistanceMetric (L.vertex u) (L.vertex v)` agrees
identically with the discrete electrical effective resistance. -/
theorem resistanceMetric_vertex (L : LinearNetwork) (u v : L.vertices) :
    L.resistanceMetric (L.vertex u) (L.vertex v) =
      L.resistorNetwork.effectiveResistance u v := by
  rw [resistanceMetric_eq, L.interpWeight_vertex u, L.interpWeight_vertex v,
    ← ElectricalNetwork.unitDemand_eq_single_sub_single u v]
  simp only [edgeBridgeVar_vertex, Finset.sum_const_zero, add_zero]
  rw [← ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_def]
  exact L.resistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    L.resistorNetwork_connected u v

end LinearNetwork

/-- For **every** reference vertex `vStar : L.vertices`, `Var[A(s) - A(t); auxMeasure L vStar]`
equals `L.resistanceMetric s t`. -/
theorem variance_sub_auxGRF_eq_resistanceMetric (L : LinearNetwork) (vStar : L.vertices)
    (s t : L.Point) :
    Var[fun ω ↦ auxGRF L s ω - auxGRF L t ω; auxMeasure L vStar] =
      L.resistanceMetric s t := by
  rw [← resistanceMetricFor_def, LinearNetwork.resistanceMetric,
    resistanceMetricFor_eq_of_vertices]

/-- **`A(s) - A(t) ~ N(0, d_R(s, t))`** under `auxMeasure L vStar` for every `vStar` and
`s, t : L.Point`. -/
theorem hasLaw_sub_auxGRF (L : LinearNetwork) (vStar : L.vertices) (s t : L.Point) :
    HasLaw (fun ω ↦ auxGRF L s ω - auxGRF L t ω)
      (gaussianReal 0 ⟨L.resistanceMetric s t, L.resistanceMetric_nonneg s t⟩)
      (auxMeasure L vStar) := by
  have hgp := isGaussianProcess_auxGRF L vStar
  have hgl := hgp.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hint : ∫ ω, (auxGRF L s ω - auxGRF L t ω) ∂auxMeasure L vStar = 0 := by
    rw [integral_sub ((hgp.hasGaussianLaw_eval s).integrable)
        ((hgp.hasGaussianLaw_eval t).integrable),
      integral_auxGRF, integral_auxGRF, sub_zero]
  refine ⟨hgl.aemeasurable, ?_⟩
  rw [hgl.map_eq_gaussianReal, hint]
  congr 2
  apply NNReal.coe_injective
  simp [variance_sub_auxGRF_eq_resistanceMetric L vStar s t, L.resistanceMetric_nonneg s t]
  rfl

end Papers.arxiv_2602_15328

end
