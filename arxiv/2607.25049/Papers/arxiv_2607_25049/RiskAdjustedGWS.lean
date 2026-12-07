module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, John S. Baras, Calin
   Belta, "FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis",
   arXiv:2607.25049 (v2), https://arxiv.org/abs/2607.25049. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25049.WrenchSpace
public import PaperLib.Probability.Decision.LowerCvar

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Risk-Adjusted Grasp Wrench Space and Probabilistic Force Closure

This module formalizes Section 4 of Enwerem–Baras–Belta (`arXiv:2607.25049v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): Minkowski-expectation scaling,
integrable wrench selection, repaired diameter bounds for the Grasp Wrench Space (GWS) under
friction uncertainty, risk-adjusted friction `riskAdjustedFriction` and wrench body
`riskAdjustedGwsBody`, risk-sensitive directional support `riskDirectionalSupport` and its
supporting-halfspace body `riskAdjustedSupportBody`, probabilistic force closure
`IsProbabilisticallyClosed`, the lower-CVaR closure certificate, and the necessity of
distribution-dependent grasp quality metrics.

Note on `riskAdjustedSupportBody`: upstream
`PaperLib.Geometry.Convex.MixedVolume.SupportCalculus` (`ofInnerSupportFun`) and
`PaperLib.Geometry.Convex.SteinerPoint` (`inscribedRadiusAt`) both declare
`ConvexBody.innerSupportFun_add_le`, preventing simultaneous import; accordingly,
`riskAdjustedSupportBody` builds its halfspace `ConvexBody` directly in this module without
exporting a duplicate carrier in `PaperLib`.

## Main declarations

* `gwsBody_sum_le_minkowski_expectation`, `gwsBody_sum_mem_minkowski_expectation`,
  `exists_integrable_selection_gwsBody_integral_eq`, `diam_smul_tangentialWrenchBody`,
  `diam_gwsBody_le`: GWS linear scaling, measurable selection, and diameter bounds.
* `riskAdjustedFriction`, `riskAdjustedGwsBody`, `riskAdjustedFriction_le_integral`,
  `antitoneOn_riskAdjustedFriction`, `riskAdjustedFriction_nonneg_of_ae`,
  `riskAdjustedGwsBody_antitone`, `riskAdjustedGwsBody_le_gwsBody_integral`: risk-adjusted
  friction and nested risk-adjusted GWS bodies.
* `riskDirectionalSupport`, `riskDirectionalSupport_smul_of_nonneg`,
  `riskDirectionalSupport_add_le`, `riskDirectionalSupport_eq_integral_quantile_abs`,
  `riskDirectionalSupport_eq_integral_quantile`, `riskAdjustedSupportBody`,
  `mem_riskAdjustedSupportBody_iff_sphere`, `innerSupportFun_riskAdjustedSupportBody`,
  `convexOn_riskDirectionalSupport`, `riskAdjustedGwsBody_le_riskAdjustedSupportBody`,
  `innerSupportFun_riskAdjustedGwsBody_eq_of_constant_maximizer`: risk-sensitive support
  functions, convexity, halfspace reconstruction, and constant-maximizer equality.
* `qBeta`, `IsProbabilisticallyClosed`, `prob_gt_zero_of_isProbabilisticallyClosed`,
  `prob_isForceClosed_ge_of_isProbabilisticallyClosed`,
  `necessity_of_distribution_dependent_quality`: probabilistic closure certificates and
  impossibility of distribution-free closure certification.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2607.25049v2`), Section 4
(`\label{sec:radjgws}`, `preprint.tex:331-455`):

* `\label{lem:linearscaling}` (`preprint.tex:338-353`):
  `gwsBody_sum_le_minkowski_expectation`, `gwsBody_sum_mem_minkowski_expectation`,
  `exists_integrable_selection_gwsBody_integral_eq`, `diam_smul_tangentialWrenchBody`,
  `diam_gwsBody_le`.
* `\label{def:radjfriction}` and `\label{eq:radjbody}` (`preprint.tex:365-376`):
  `riskAdjustedFriction`, `riskAdjustedGwsBody`, `riskAdjustedFriction_le_integral`,
  `antitoneOn_riskAdjustedFriction`, `riskAdjustedFriction_nonneg_of_ae`,
  `riskAdjustedGwsBody_antitone`, `riskAdjustedGwsBody_le_gwsBody_integral`.
* `\label{def:riskgraspmets}`, and `\label{prop:radjbody}`
  (`preprint.tex:378-413`): `riskDirectionalSupport`, `riskDirectionalSupport_smul_of_nonneg`,
  `riskDirectionalSupport_add_le`, `riskDirectionalSupport_eq_integral_quantile_abs`,
  `riskDirectionalSupport_eq_integral_quantile`, `riskAdjustedSupportBody`,
  `mem_riskAdjustedSupportBody_iff_sphere`, `innerSupportFun_riskAdjustedSupportBody`,
  `convexOn_riskDirectionalSupport`, `riskAdjustedGwsBody_le_riskAdjustedSupportBody`,
  `innerSupportFun_riskAdjustedGwsBody_eq_of_constant_maximizer`.
* `\label{def:probclosure}` (`preprint.tex:417-423`), Remark 1 (`preprint.tex:424-439`), and
  `\label{thm:certificate}` (`preprint.tex:442-455`): `qBeta`, `IsProbabilisticallyClosed`,
  `prob_gt_zero_of_isProbabilisticallyClosed`,
  `prob_isForceClosed_ge_of_isProbabilisticallyClosed`,
  `necessity_of_distribution_dependent_quality`.

## Formalization Notes

In `lem:linearscaling` (`preprint.tex:338-353`), the equality
$\mathrm{diam}(\mathcal{W}(\mu)) = 2\mu \max_{ij} \|w_{t,ij}\|$ fails at $\mu = 0$ and for
general grasps because $\mathcal{W}_n$ need not be a singleton and $\mathcal{W}(\mu)$ need not
equal $\mathcal{W}_n + \mu \mathcal{W}_t$; this module establishes the exact scaling
`diam_smul_tangentialWrenchBody` and upper bound `diam_gwsBody_le`.
-/

public section

namespace Papers.arxiv_2607_25049

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Private measurability, quantile, and convex-sum helpers -/

private lemma map_isProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    IsProbabilityMeasure (P.map Z) :=
  (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›

private lemma map_integrable_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : Integrable Z P) : Integrable id (P.map Z) :=
  (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ

private lemma integrable_comp_of_lipschitz {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {X : α → ℝ}
    (hX : Integrable X P) : Integrable (fun ω ↦ f (X ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    (hf.continuous.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (L : ℝ) * ‖X ω‖ + |f 0|) P :=
    (hX.norm.const_mul (L : ℝ)).add (integrable_const |f 0|)
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  calc ‖f (X ω)‖ = |(f (X ω) - f 0) + f 0| := by rw [Real.norm_eq_abs]; ring_nf
    _ ≤ |f (X ω) - f 0| + |f 0| := abs_add_le _ _
    _ ≤ (L : ℝ) * |X ω - 0| + |f 0| := by
        gcongr
        simpa only [Real.dist_eq] using hf.dist_le_mul (X ω) 0
    _ = (L : ℝ) * ‖X ω‖ + |f 0| := by rw [sub_zero, ← Real.norm_eq_abs]

private lemma sum_mem_sum_convexBody {κ V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousAdd V] (s : Finset κ) (K : κ → ConvexBody V) (y : κ → V)
    (hy : ∀ k ∈ s, y k ∈ K k) :
    ∑ k ∈ s, y k ∈ (∑ k ∈ s, K k : ConvexBody V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← SetLike.mem_coe, ConvexBody.coe_zero]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← SetLike.mem_coe, ConvexBody.coe_add]
    exact Set.add_mem_add (hy a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hy k (Finset.mem_insert_of_mem hk))

private lemma primitiveWrench_sum {nh : ℕ} {κ : Type*} [Fintype κ]
    (g : HardFingerGrasp nh) {w : κ → ℝ} (hw_sum : ∑ k, w k = 1) (μ : κ → ℝ)
    (p : Fin g.nc × Fin g.ns) :
    primitiveWrench g (∑ k, w k * μ k) p = ∑ k, w k • primitiveWrench g (μ k) p := by
  calc primitiveWrench g (∑ k, w k * μ k) p
      = normalWrench g p + (∑ k, w k * μ k) • tangentialWrench g p :=
        primitiveWrench_eq_add_smul g _ p
    _ = (∑ k, w k) • normalWrench g p + ∑ k, (w k * μ k) • tangentialWrench g p := by
        rw [hw_sum, one_smul, Finset.sum_smul]
    _ = ∑ k, (w k • normalWrench g p + w k • (μ k • tangentialWrench g p)) := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul]
    _ = ∑ k, w k • primitiveWrench g (μ k) p := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add, primitiveWrench_eq_add_smul]

/-! ### Linear scaling, Minkowski expectation, measurable selection, and diameter bounds -/

section LinearScaling

variable {nh : ℕ}

/-- Finite affine-combination Minkowski-expectation inclusion for the GWS:
`gwsBody g (∑ k, w k * μ k) ≤ ∑ k, w k • gwsBody g (μ k)`. -/
theorem gwsBody_sum_le_minkowski_expectation {κ : Type*} [Fintype κ]
    (g : HardFingerGrasp nh) {w : κ → ℝ}
    (hw_sum : ∑ k, w k = 1) (μ : κ → ℝ) :
    gwsBody g (∑ k, w k * μ k) ≤ ∑ k, w k • gwsBody g (μ k) := by
  rw [gwsBody_def, ConvexBody.finRangeHullBody_le_iff]
  intro p
  rw [primitiveWrench_sum g hw_sum μ p]
  refine sum_mem_sum_convexBody Finset.univ (fun k ↦ w k • gwsBody g (μ k))
    (fun k ↦ w k • primitiveWrench g (μ k) p) fun k _ ↦ ?_
  rw [← SetLike.mem_coe, ConvexBody.coe_smul]
  refine Set.smul_mem_smul_set ?_
  rw [SetLike.mem_coe, gwsBody_def]
  exact ConvexBody.apply_mem_finRangeHullBody (primitiveWrench g (μ k)) p

/-- Explicit Minkowski-expectation decomposition for every wrench in `gwsBody g (∑ k, w k * μ k)`:
there exists `y : κ → EuclideanSpace ℝ (Fin 6)` with `y k ∈ gwsBody g (μ k)` and
`z = ∑ k, w k • y k`. -/
theorem gwsBody_sum_mem_minkowski_expectation {κ : Type*} [Fintype κ]
    (g : HardFingerGrasp nh) {w : κ → ℝ}
    (hw_sum : ∑ k, w k = 1) (μ : κ → ℝ) {z : EuclideanSpace ℝ (Fin 6)}
    (hz : z ∈ gwsBody g (∑ k, w k * μ k)) :
    ∃ y : κ → EuclideanSpace ℝ (Fin 6),
      (∀ k, y k ∈ gwsBody g (μ k)) ∧ z = ∑ k, w k • y k := by
  rw [gwsBody_def, ConvexBody.mem_finRangeHullBody,
    convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, α, hα_nn, hα_sum, rfl⟩ := hz
  rw [Finset.affineCombination_eq_linear_combination s (primitiveWrench g (∑ k, w k * μ k)) α
    hα_sum]
  refine ⟨fun k ↦ ∑ p ∈ s, α p • primitiveWrench g (μ k) p, fun k ↦ ?_, ?_⟩
  · rw [gwsBody_def, ConvexBody.mem_finRangeHullBody,
      convexHull_range_eq_exists_affineCombination]
    refine ⟨s, α, hα_nn, hα_sum, ?_⟩
    exact Finset.affineCombination_eq_linear_combination s (primitiveWrench g (μ k)) α hα_sum
  · calc ∑ p ∈ s, α p • primitiveWrench g (∑ k, w k * μ k) p
        = ∑ p ∈ s, α p • ∑ k, w k • primitiveWrench g (μ k) p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [primitiveWrench_sum g hw_sum μ p]
      _ = ∑ p ∈ s, ∑ k, w k • (α p • primitiveWrench g (μ k) p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_comm]
      _ = ∑ k, w k • ∑ p ∈ s, α p • primitiveWrench g (μ k) p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]

/-- Measurable integrable selection for the general Minkowski-expectation inclusion: every wrench
`w ∈ gwsBody g (∫ ω, μ ω ∂P)` is the Bochner expectation `∫ ω, X ω ∂P` of a measurable integrable
selector `X ω ∈ gwsBody g (μ ω)`. -/
theorem exists_integrable_selection_gwsBody_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ_meas : Measurable μ)
    (hμ_int : Integrable μ P) (g : HardFingerGrasp nh) {w : EuclideanSpace ℝ (Fin 6)}
    (hw : w ∈ gwsBody g (∫ ω, μ ω ∂P)) :
    ∃ X : Ω → EuclideanSpace ℝ (Fin 6),
      Measurable X ∧ Integrable X P ∧ (∀ ω, X ω ∈ gwsBody g (μ ω)) ∧ ∫ ω, X ω ∂P = w := by
  rw [gwsBody_def, ConvexBody.mem_finRangeHullBody,
    convexHull_range_eq_exists_affineCombination] at hw
  obtain ⟨s, α, hα_nn, hα_sum, hw_eq⟩ := hw
  rw [Finset.affineCombination_eq_linear_combination s (primitiveWrench g (∫ ω, μ ω ∂P)) α
    hα_sum] at hw_eq
  let cₙ : EuclideanSpace ℝ (Fin 6) := ∑ p ∈ s, α p • normalWrench g p
  let cₜ : EuclideanSpace ℝ (Fin 6) := ∑ p ∈ s, α p • tangentialWrench g p
  let X : Ω → EuclideanSpace ℝ (Fin 6) := fun ω ↦ ∑ p ∈ s, α p • primitiveWrench g (μ ω) p
  have hX_eq : X = fun ω ↦ cₙ + μ ω • cₜ := by
    ext1 ω
    simp only [X, cₙ, cₜ, primitiveWrench_eq_add_smul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_comm]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · rw [hX_eq]
    exact measurable_const.add (hμ_meas.smul_const cₜ)
  · rw [hX_eq]
    exact (integrable_const cₙ).add (hμ_int.smul_const cₜ)
  · intro ω
    rw [gwsBody_def, ConvexBody.mem_finRangeHullBody,
      convexHull_range_eq_exists_affineCombination]
    refine ⟨s, α, hα_nn, hα_sum, ?_⟩
    exact Finset.affineCombination_eq_linear_combination s (primitiveWrench g (μ ω)) α hα_sum
  · rw [hX_eq, integral_add (integrable_const cₙ) (hμ_int.smul_const cₜ), integral_const,
      probReal_univ, one_smul, integral_smul_const, ← hw_eq]
    simp only [cₙ, cₜ, primitiveWrench_eq_add_smul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_comm]

/-- Exact diameter scaling of the scaled tangential wrench body `μ • tangentialWrenchBody g`. -/
theorem diam_smul_tangentialWrenchBody (g : HardFingerGrasp nh) (μ : ℝ) :
    Metric.diam ((μ • tangentialWrenchBody g : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 6))) =
      |μ| * Metric.diam (tangentialWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) := by
  rw [ConvexBody.coe_smul, diam_smul₀, Real.norm_eq_abs]

/-- Diameter upper bound for `gwsBody g μ` in terms of `normalWrenchBody g` and
`tangentialWrenchBody g`. -/
theorem diam_gwsBody_le (g : HardFingerGrasp nh) (μ : ℝ) :
    Metric.diam (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) ≤
      Metric.diam (normalWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) +
        |μ| * Metric.diam (tangentialWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  obtain ⟨xn, hxn, xt, hxt, rfl⟩ := Set.mem_add.mp (gwsBody_le_normal_add_smul_tangential g μ hx)
  obtain ⟨yn, hyn, yt, hyt, rfl⟩ := Set.mem_add.mp (gwsBody_le_normal_add_smul_tangential g μ hy)
  calc dist (xn + xt) (yn + yt) = ‖(xn - yn) + (xt - yt)‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
    _ ≤ ‖xn - yn‖ + ‖xt - yt‖ := norm_add_le _ _
    _ = dist xn yn + dist xt yt := by rw [dist_eq_norm, dist_eq_norm]
    _ ≤ Metric.diam (normalWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) +
          Metric.diam ((μ • tangentialWrenchBody g : ConvexBody _) :
            Set (EuclideanSpace ℝ (Fin 6))) :=
        add_le_add (Metric.dist_le_diam_of_mem (normalWrenchBody g).isBounded hxn hyn)
          (Metric.dist_le_diam_of_mem (μ • tangentialWrenchBody g).isBounded hxt hyt)
    _ = Metric.diam (normalWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) +
          |μ| * Metric.diam (tangentialWrenchBody g : Set (EuclideanSpace ℝ (Fin 6))) := by
        rw [diam_smul_tangentialWrenchBody]

end LinearScaling

/-! ### Risk-adjusted friction and risk-adjusted GWS body -/

section RiskAdjustedFrictionAndBody

/-- Risk-adjusted friction coefficient $v_\beta := \mathrm{CVaR}_\beta(\mu)$ defined as the
lower-tail Conditional Value-at-Risk of random friction $\mu$ under law `P`. -/
noncomputable def riskAdjustedFriction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) : ℝ :=
  rvLowerCVaR P β μ

/-- Definitional unfolding of `riskAdjustedFriction`. -/
theorem riskAdjustedFriction_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ) :
    riskAdjustedFriction P β = fun μ ↦ rvLowerCVaR P β μ := by rfl

/-- Pointwise evaluation of `riskAdjustedFriction`. -/
@[grind =]
theorem riskAdjustedFriction_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) : riskAdjustedFriction P β μ = rvLowerCVaR P β μ := by rfl

/-- Mean upper bound on risk-adjusted friction for confidence level `β ∈ Set.Ico 0 1`. -/
theorem riskAdjustedFriction_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) : riskAdjustedFriction P β μ ≤ ∫ ω, μ ω ∂P := by
  have _ := map_isProb hμ.aemeasurable
  have hint_map : ∫ x, x ∂(P.map μ) = ∫ ω, μ ω ∂P :=
    integral_map hμ.aemeasurable aestronglyMeasurable_id
  rw [riskAdjustedFriction_apply, rvLowerCVaR_apply, ← hint_map]
  exact lowerCVaR_le_integral (map_integrable_id hμ) hβ

/-- Risk-adjusted friction is antitone (nonincreasing) in confidence level `β ∈ Set.Ico 0 1`. -/
theorem antitoneOn_riskAdjustedFriction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) :
    AntitoneOn (fun β ↦ riskAdjustedFriction P β μ) (Set.Ico 0 1) := by
  have _ := map_isProb hμ.aemeasurable
  simpa only [riskAdjustedFriction_apply, rvLowerCVaR_apply] using
    antitoneOn_lowerCVaR (map_integrable_id hμ)

/-- Almost-everywhere nonnegative friction yields nonnegative `riskAdjustedFriction` for
`β ∈ Set.Ico 0 1`. -/
theorem riskAdjustedFriction_nonneg_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (hμ_nn : 0 ≤ᵐ[P] μ) : 0 ≤ riskAdjustedFriction P β μ := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · have _ := map_isProb hμ.aemeasurable
    have hint_map : ∫ x, x ∂(P.map μ) = ∫ ω, μ ω ∂P :=
      integral_map hμ.aemeasurable aestronglyMeasurable_id
    rw [riskAdjustedFriction_apply, rvLowerCVaR_apply, lowerCVaR_zero, hint_map]
    exact integral_nonneg_of_ae hμ_nn
  · rw [riskAdjustedFriction_apply, ← rvLowerCVaR_zero P ⟨hβ_pos, hβ.2⟩]
    exact rvLowerCVaR_mono_ae ⟨hβ_pos, hβ.2⟩ (integrable_zero Ω ℝ P) hμ hμ_nn

variable {nh : ℕ}

/-- Risk-adjusted GWS body $\mathcal{W}^{(\beta)} := \mathcal{W}(v_\beta)$ assembled at the
risk-adjusted friction coefficient. -/
noncomputable def riskAdjustedGwsBody {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) : ConvexBody (EuclideanSpace ℝ (Fin 6)) :=
  gwsBody g (riskAdjustedFriction P β μ)

/-- Definitional unfolding of `riskAdjustedGwsBody`. -/
theorem riskAdjustedGwsBody_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) :
    riskAdjustedGwsBody (nh := nh) P β μ =
      fun g ↦ gwsBody g (riskAdjustedFriction P β μ) := by rfl

/-- Pointwise evaluation of `riskAdjustedGwsBody`. -/
@[grind =]
theorem riskAdjustedGwsBody_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedGwsBody P β μ g = gwsBody g (riskAdjustedFriction P β μ) := by rfl

/-- Antitonicity of `riskAdjustedGwsBody` in confidence level `β`: higher confidence `β₂ ≥ β₁`
yields a smaller body `riskAdjustedGwsBody P β₂ μ g ≤ riskAdjustedGwsBody P β₁ μ g`. -/
theorem riskAdjustedGwsBody_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ)
    (g : HardFingerGrasp nh) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    riskAdjustedGwsBody P β₂ μ g ≤ riskAdjustedGwsBody P β₁ μ g := by
  have hβ₁_Ico : β₁ ∈ Set.Ico 0 1 := ⟨hβ₁, hβ.trans_lt hβ₂⟩
  have hβ₂_Ico : β₂ ∈ Set.Ico 0 1 := ⟨hβ₁.trans hβ, hβ₂⟩
  rw [riskAdjustedGwsBody_apply, riskAdjustedGwsBody_apply]
  exact gwsBody_mono_of_le g (riskAdjustedFriction_nonneg_of_ae hβ₂_Ico hμ hμ_nn)
    (antitoneOn_riskAdjustedFriction hμ hβ₁_Ico hβ₂_Ico hβ)

/-- Containment of `riskAdjustedGwsBody` inside the expected-friction GWS body
`gwsBody g (∫ ω, μ ω ∂P)`. -/
theorem riskAdjustedGwsBody_le_gwsBody_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) {β : ℝ}
    (hβ : β ∈ Set.Ico 0 1) (g : HardFingerGrasp nh) :
    riskAdjustedGwsBody P β μ g ≤ gwsBody g (∫ ω, μ ω ∂P) := by
  rw [riskAdjustedGwsBody_apply]
  exact gwsBody_mono_of_le g (riskAdjustedFriction_nonneg_of_ae hβ hμ hμ_nn)
    (riskAdjustedFriction_le_integral hβ hμ)

end RiskAdjustedFrictionAndBody

/-! ### Risk-sensitive directional support and support reconstruction -/

section RiskDirectionalSupport

variable {nh : ℕ}

/-- Risk-sensitive directional support $h_\beta(d)$ of the random GWS along wrench direction
`d : EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def riskDirectionalSupport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) (d : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  rvLowerCVaR P β (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d)

/-- Definitional unfolding of `riskDirectionalSupport`. -/
theorem riskDirectionalSupport_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskDirectionalSupport P β μ g =
      fun d ↦ rvLowerCVaR P β (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d) := by rfl

/-- Pointwise evaluation of `riskDirectionalSupport`. -/
@[grind =]
theorem riskDirectionalSupport_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) (d : EuclideanSpace ℝ (Fin 6)) :
    riskDirectionalSupport P β μ g d =
      rvLowerCVaR P β (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d) := by rfl

/-- Invariance of the GWS directional support function under absolute value of friction. -/
theorem innerSupportFun_gwsBody_abs (g : HardFingerGrasp nh) (μ : ℝ)
    (d : EuclideanSpace ℝ (Fin 6)) :
    (gwsBody g |μ|).innerSupportFun d = (gwsBody g μ).innerSupportFun d := by
  rcases abs_choice μ with h | h <;> simp [h]

/-- Monotonicity of `μ ↦ (gwsBody g μ).innerSupportFun d` for `0 ≤ μ₁ ≤ μ₂`. -/
theorem innerSupportFun_gwsBody_mono_of_le (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) :
    (gwsBody g μ₁).innerSupportFun d ≤ (gwsBody g μ₂).innerSupportFun d :=
  (gwsBody g μ₁).innerSupportFun_le_iff.mpr fun _ hx ↦
    (gwsBody g μ₂).inner_le_innerSupportFun d (gwsBody_mono_of_le g hμ₁ hμ hx)

/-- Monotonicity of `x ↦ (gwsBody g (max x 0)).innerSupportFun d` on `ℝ`. -/
theorem monotone_innerSupportFun_gwsBody_max_zero (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    Monotone (fun x : ℝ ↦ (gwsBody g (max x 0)).innerSupportFun d) := fun x _ hxy ↦
  innerSupportFun_gwsBody_mono_of_le g d (le_max_right x 0) (max_le_max_right 0 hxy)

/-- Lipschitz continuity of `μ ↦ (gwsBody g μ).innerSupportFun d` with constant
`tangentialBound g * ‖d‖₊`. -/
theorem lipschitzWith_innerSupportFun_gwsBody (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    LipschitzWith (tangentialBound g * ‖d‖₊) (fun μ : ℝ ↦ (gwsBody g μ).innerSupportFun d) :=
  LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ by
    rw [Real.dist_eq, NNReal.coe_mul, coe_nnNorm, Real.dist_eq]
    calc |(gwsBody g μ₁).innerSupportFun d - (gwsBody g μ₂).innerSupportFun d|
        ≤ dist (gwsBody g μ₁) (gwsBody g μ₂) * ‖d‖ :=
          ConvexBody.abs_innerSupportFun_sub_le_dist_mul_norm (gwsBody g μ₁) (gwsBody g μ₂) d
      _ ≤ ((tangentialBound g : ℝ) * |μ₁ - μ₂|) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (dist_gwsBody_le g μ₁ μ₂) (norm_nonneg d)
      _ = (tangentialBound g : ℝ) * ‖d‖ * |μ₁ - μ₂| := by ring

/-- Continuity of `μ ↦ (gwsBody g μ).innerSupportFun d`. -/
theorem continuous_innerSupportFun_gwsBody (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    Continuous (fun μ : ℝ ↦ (gwsBody g μ).innerSupportFun d) :=
  (lipschitzWith_innerSupportFun_gwsBody g d).continuous

/-- Continuity of `x ↦ (gwsBody g (max x 0)).innerSupportFun d`. -/
theorem continuous_innerSupportFun_gwsBody_max_zero (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    Continuous (fun x : ℝ ↦ (gwsBody g (max x 0)).innerSupportFun d) :=
  (continuous_innerSupportFun_gwsBody g d).comp (continuous_id.max continuous_const)

/-- Integrability of `ω ↦ (gwsBody g (μ ω)).innerSupportFun d` under `Integrable μ P`. -/
theorem integrable_innerSupportFun_gwsBody {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    Integrable (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d) P :=
  integrable_comp_of_lipschitz (lipschitzWith_innerSupportFun_gwsBody g d) hμ

/-- General quantile-integral representation of `riskDirectionalSupport` using the pushforward
law of `|μ ·|`. -/
theorem riskDirectionalSupport_eq_integral_quantile_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : AEMeasurable μ P) (g : HardFingerGrasp nh) (d : EuclideanSpace ℝ (Fin 6)) :
    riskDirectionalSupport P β μ g d =
      (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β),
        (gwsBody g ((P.map (fun ω ↦ |μ ω|)).quantile u)).innerSupportFun d := by
  let f : ℝ → ℝ := fun x ↦ (gwsBody g (max x 0)).innerSupportFun d
  have hμ_abs : AEMeasurable (fun ω ↦ |μ ω|) P := continuous_abs.measurable.comp_aemeasurable hμ
  have _ := map_isProb hμ_abs
  have hfn : (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d) = f ∘ (fun ω ↦ |μ ω|) := by
    ext ω
    simp [f, innerSupportFun_gwsBody_abs]
  have hae_nn : ∀ᵐ x ∂(P.map (fun ω ↦ |μ ω|)), x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]
    change (P.map (fun ω ↦ |μ ω|)) (Set.Ici (0 : ℝ))ᶜ = 0
    rw [Measure.map_apply_of_aemeasurable hμ_abs measurableSet_Ici.compl, compl_Ici]
    have hempty : (fun ω ↦ |μ ω|) ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
      ext ω
      simp [abs_nonneg]
    rw [hempty, measure_empty]
  rw [riskDirectionalSupport_apply, hfn,
    rvLowerCVaR_comp_of_monotone_continuous hβ hμ_abs
      (monotone_innerSupportFun_gwsBody_max_zero g d)
      (continuous_innerSupportFun_gwsBody_max_zero g d)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hq_nn : 0 ≤ (P.map (fun ω ↦ |μ ω|)).quantile u :=
    ordConnected_Ici.quantile_mem hae_nn hu.1 (hu.2.trans (sub_lt_self _ hβ.1))
  simp [max_eq_left hq_nn]

/-- Quantile-integral representation of `riskDirectionalSupport` under `0 ≤ᵐ[P] μ`. -/
theorem riskDirectionalSupport_eq_integral_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : AEMeasurable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    riskDirectionalSupport P β μ g d =
      (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β),
        (gwsBody g ((P.map μ).quantile u)).innerSupportFun d := by
  have hmap : P.map (fun ω ↦ |μ ω|) = P.map μ :=
    Measure.map_congr (hμ_nn.mono fun ω hω ↦ abs_of_nonneg hω)
  rw [riskDirectionalSupport_eq_integral_quantile_abs hβ hμ g d, hmap]

/-- Positive homogeneity of `d ↦ riskDirectionalSupport P β μ g d` for `0 ≤ c`. -/
theorem riskDirectionalSupport_smul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) {c : ℝ} (hc : 0 ≤ c) (d : EuclideanSpace ℝ (Fin 6)) :
    riskDirectionalSupport P β μ g (c • d) = c * riskDirectionalSupport P β μ g d := by
  rw [riskDirectionalSupport_apply, riskDirectionalSupport_apply]
  have hfun : (fun ω ↦ (gwsBody g (μ ω)).innerSupportFun (c • d)) =
      c • fun ω ↦ (gwsBody g (μ ω)).innerSupportFun d := by
    ext ω
    exact (gwsBody g (μ ω)).innerSupportFun_smul_of_nonneg d hc
  rw [hfun]
  exact rvLowerCVaR_const_smul_of_nonneg hβ (integrable_innerSupportFun_gwsBody hμ g d) hc

private lemma integrableOn_innerSupportFun_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (g : HardFingerGrasp nh) (d : EuclideanSpace ℝ (Fin 6)) :
    IntegrableOn
      (fun u ↦ (gwsBody g ((P.map (fun ω ↦ |μ ω|)).quantile u)).innerSupportFun d)
      (Set.Ioo 0 (1 - β)) := by
  have hμ_abs : Integrable (fun ω ↦ |μ ω|) P := hμ.abs
  have _ := map_isProb hμ_abs.aemeasurable
  have hint_nu : Integrable (fun x : ℝ ↦ (gwsBody g x).innerSupportFun d)
      (P.map (fun ω ↦ |μ ω|)) :=
    integrable_comp_of_lipschitz (lipschitzWith_innerSupportFun_gwsBody g d)
      (map_integrable_id hμ_abs)
  have hIoo : IntegrableOn
      (fun u ↦ (gwsBody g ((P.map (fun ω ↦ |μ ω|)).quantile u)).innerSupportFun d)
      (Set.Ioo 0 1) :=
    (Measure.measurePreserving_quantile (P.map (fun ω ↦ |μ ω|))).integrable_comp_of_integrable
      hint_nu
  exact hIoo.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le))

/-- Subadditivity of `d ↦ riskDirectionalSupport P β μ g d`. -/
theorem riskDirectionalSupport_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) (d₁ d₂ : EuclideanSpace ℝ (Fin 6)) :
    riskDirectionalSupport P β μ g (d₁ + d₂) ≤
      riskDirectionalSupport P β μ g d₁ + riskDirectionalSupport P β μ g d₂ := by
  rw [riskDirectionalSupport_eq_integral_quantile_abs hβ hμ.aemeasurable g (d₁ + d₂),
    riskDirectionalSupport_eq_integral_quantile_abs hβ hμ.aemeasurable g d₁,
    riskDirectionalSupport_eq_integral_quantile_abs hβ hμ.aemeasurable g d₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hβ.2).le)
  have h1 := integrableOn_innerSupportFun_quantile hβ hμ g d₁
  have h2 := integrableOn_innerSupportFun_quantile hβ hμ g d₂
  have h12 := integrableOn_innerSupportFun_quantile hβ hμ g (d₁ + d₂)
  rw [← integral_add h1 h2]
  exact setIntegral_mono_on h12 (h1.add h2) measurableSet_Ioo fun u _ ↦
    (gwsBody g ((P.map (fun ω ↦ |μ ω|)).quantile u)).innerSupportFun_add_le d₁ d₂

/- Private halfspace-body reconstruction helpers on `EuclideanSpace ℝ (Fin 6)`:
`PaperLib.Geometry.Convex.MixedVolume.SupportCalculus` and
`PaperLib.Geometry.Convex.SteinerPoint` both declare `ConvexBody.innerSupportFun_add_le` in
the upstream library, so `riskAdjustedSupportBody` builds its `ConvexBody` directly here. -/

private lemma subadd_finset_sum_euc {E ι : Type*} [AddCommMonoid E] {h : E → ℝ} (h0 : h 0 = 0)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) (s : Finset ι) (f : ι → E) :
    h (∑ i ∈ s, f i) ≤ ∑ i ∈ s, h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hh_sub _ _).trans (add_le_add le_rfl ih)

private lemma exists_linear_bound_of_sublinear_euc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) : ∃ M ≥ 0, ∀ x : E, h x ≤ M * ‖x‖ := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  let b := stdOrthonormalBasis ℝ E
  let C := fun i ↦ max |h (b i)| |h (-(b i))|
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ (abs_nonneg _).trans (le_max_left _ _), fun x ↦ ?_⟩
  have hstep (i : Fin (Module.finrank ℝ E)) : h (⟪b i, x⟫ • b i) ≤ C i * ‖x‖ := by
    have hinner : |⟪b i, x⟫| ≤ ‖x‖ :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, one_mul])
    have hterm (a : ℝ) (v : E) (ha : 0 ≤ a) (hle : a ≤ ‖x‖) (hb : |h v| ≤ C i) :
        h (a • v) ≤ C i * ‖x‖ := by
      rw [hh_hom v a ha, mul_comm (C i)]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
        (mul_le_mul hle hb (abs_nonneg _) (norm_nonneg x))
    by_cases hsign : 0 ≤ ⟪b i, x⟫
    · exact hterm _ _ hsign (by rwa [← abs_of_nonneg hsign]) (le_max_left _ _)
    · push Not at hsign
      rw [show ⟪b i, x⟫ • b i = (-⟪b i, x⟫) • (-(b i)) by rw [smul_neg, neg_smul, neg_neg]]
      exact hterm _ _ (by linarith) (by rwa [← abs_of_neg hsign]) (le_max_right _ _)
  calc h x = h (∑ i, ⟪b i, x⟫ • b i) := congrArg h (b.sum_repr' x).symm
    _ ≤ ∑ i, h (⟪b i, x⟫ • b i) := subadd_finset_sum_euc h0 hh_sub _ _
    _ ≤ ∑ i, C i * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (∑ i, C i) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma exists_mem_halfspace_attaining_euc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ∃ y : E, (∀ v : E, ⟪y, v⟫ ≤ h v) ∧ ⟪y, v₀⟫ = h v₀ := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  let lin : (ℝ ∙ v₀) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (⟪v₀, (x : E)⟫ / ‖v₀‖ ^ 2) * h v₀
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, inner_add_right, add_div, add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [SetLike.val_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have hv₀_sq : ‖v₀‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hv₀) 2).ne'
  have hlin_le : ∀ x : (ℝ ∙ v₀), lin x ≤ h (x : E) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (⟪v₀, c • v₀⟫ / ‖v₀‖ ^ 2) * h v₀ ≤ h (c • v₀)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hv₀_sq]
    by_cases hc : 0 ≤ c
    · rw [hh_hom v₀ c hc]
    · push Not at hc
      have hwidth : 0 ≤ h v₀ + h (-v₀) := by
        have := hh_sub v₀ (-v₀)
        rwa [add_neg_cancel, h0] at this
      rw [show c • v₀ = (-c) • (-v₀) by rw [smul_neg, neg_smul, neg_neg],
        hh_hom (-v₀) (-c) (by linarith)]
      nlinarith
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear ⟨ℝ ∙ v₀, lin⟩ h
    (fun c hc x ↦ hh_hom x c hc.le) hh_sub hlin_le
  let y : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
  have hy (v : E) : ⟪y, v⟫ = g v := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine ⟨y, fun v ↦ (hy v).trans_le (hg_le v), ?_⟩
  rw [hy v₀, hg_eq ⟨v₀, Submodule.mem_span_singleton_self v₀⟩]
  change (⟪v₀, v₀⟫ / ‖v₀‖ ^ 2) * h v₀ = h v₀
  rw [real_inner_self_eq_norm_sq, div_self hv₀_sq, one_mul]

private lemma halfspace_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) : Convex ℝ {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} :=
  fun _ hy₁ _ hy₂ a b ha hb hab v ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (hy₁ v) ha)
      (mul_le_mul_of_nonneg_left (hy₂ v) hb)
    rwa [← add_mul, hab, one_mul] at h1

private lemma halfspace_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) :
    IsCompact {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} = ⋂ v : E, {y : E | ⟪y, v⟫ ≤ h v} by ext; simp]
    exact isClosed_iInter fun _ ↦ isClosed_le (continuous_id.inner continuous_const)
      continuous_const
  · obtain ⟨M, hM0, hMb⟩ := exists_linear_bound_of_sublinear_euc hh_hom hh_sub
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun y hy ↦
      mem_closedBall_zero_iff.mpr ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simpa using hM0
    · nlinarith [norm_pos_iff.mpr hy0, show ‖y‖ ^ 2 ≤ M * ‖y‖ from
        (real_inner_self_eq_norm_sq y).symm.trans_le ((hy y).trans (hMb y))]

private lemma halfspace_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) :
    {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v}.Nonempty := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  obtain ⟨f, _, hf_le⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : E →ₗ.[ℝ] ℝ) h
    (fun c hc x ↦ hh_hom x c hc.le) hh_sub fun ⟨x, hx⟩ ↦ by
      change x ∈ (⊥ : Submodule ℝ E) at hx
      rw [Submodule.mem_bot] at hx
      simp [hx, h0]
  exact ⟨(InnerProductSpace.toDual ℝ E).symm f.toContinuousLinearMap, fun v ↦
    (by rw [← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]; rfl : _ = f v).trans_le (hf_le v)⟩

/-- Supporting-halfspace body $\bar{\mathcal{W}}^{(\beta)}$ reconstructed from the risk-sensitive
directional support function `riskDirectionalSupport P β μ g`. -/
noncomputable def riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) : ConvexBody (EuclideanSpace ℝ (Fin 6)) where
  carrier := {w | ∀ d, inner ℝ w d ≤ riskDirectionalSupport P β μ g d}
  convex' := halfspace_convex (riskDirectionalSupport P β μ g)
  isCompact' := halfspace_isCompact
    (fun d _ hc ↦ riskDirectionalSupport_smul_of_nonneg hβ hμ g hc d)
    (fun d₁ d₂ ↦ riskDirectionalSupport_add_le hβ hμ g d₁ d₂)
  nonempty' := halfspace_nonempty
    (fun d _ hc ↦ riskDirectionalSupport_smul_of_nonneg hβ hμ g hc d)
    (fun d₁ d₂ ↦ riskDirectionalSupport_add_le hβ hμ g d₁ d₂)

/-- Definitional carrier unfolding of `riskAdjustedSupportBody`. -/
theorem riskAdjustedSupportBody_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) :
    (riskAdjustedSupportBody P hβ hμ g).carrier =
      {w | ∀ d, inner ℝ w d ≤ riskDirectionalSupport P β μ g d} := by rfl

/-- Underlying carrier set of `riskAdjustedSupportBody P hβ hμ g`. -/
@[simp, grind =]
theorem coe_riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) :
    (riskAdjustedSupportBody P hβ hμ g : Set (EuclideanSpace ℝ (Fin 6))) =
      {w | ∀ d, inner ℝ w d ≤ riskDirectionalSupport P β μ g d} := by rfl

/-- Membership characterization for `riskAdjustedSupportBody`. -/
@[simp, grind =]
theorem mem_riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) {w : EuclideanSpace ℝ (Fin 6)} :
    w ∈ riskAdjustedSupportBody P hβ hμ g ↔
      ∀ d, inner ℝ w d ≤ riskDirectionalSupport P β μ g d := by rfl

/-- Unit-sphere membership characterization for `riskAdjustedSupportBody`. -/
theorem mem_riskAdjustedSupportBody_iff_sphere {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) {w : EuclideanSpace ℝ (Fin 6)} :
    w ∈ riskAdjustedSupportBody P hβ hμ g ↔
      ∀ d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
        inner ℝ w d ≤ riskDirectionalSupport P β μ g d := by
  rw [mem_riskAdjustedSupportBody]
  constructor
  · exact fun hw d _ ↦ hw d
  · intro hw d
    by_cases hd : d = 0
    · subst hd
      have h0 : riskDirectionalSupport P β μ g 0 = 0 := by
        simpa using
          riskDirectionalSupport_smul_of_nonneg hβ hμ g le_rfl (0 : EuclideanSpace ℝ (Fin 6))
      simp [h0]
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hs : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdn.le),
          inv_mul_cancel₀ hdn.ne']
      have h1 := hw (‖d‖⁻¹ • d) hs
      rw [real_inner_smul_right,
        riskDirectionalSupport_smul_of_nonneg hβ hμ g (inv_nonneg.mpr hdn.le) d] at h1
      calc inner ℝ w d = ‖d‖ * (‖d‖⁻¹ * inner ℝ w d) := by field_simp [hdn.ne']
        _ ≤ ‖d‖ * (‖d‖⁻¹ * riskDirectionalSupport P β μ g d) :=
            mul_le_mul_of_nonneg_left h1 hdn.le
        _ = riskDirectionalSupport P β μ g d := by field_simp [hdn.ne']

/-- Exact inner support function of `riskAdjustedSupportBody`: it equals `riskDirectionalSupport`
in every wrench direction. -/
@[simp, grind =]
theorem innerSupportFun_riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) (d : EuclideanSpace ℝ (Fin 6)) :
    (riskAdjustedSupportBody P hβ hμ g).innerSupportFun d =
      riskDirectionalSupport P β μ g d := by
  by_cases hd : d = 0
  · subst hd
    have h0 : riskDirectionalSupport P β μ g 0 = 0 := by
      simpa using
        riskDirectionalSupport_smul_of_nonneg hβ hμ g le_rfl (0 : EuclideanSpace ℝ (Fin 6))
    simp [h0]
  · refine le_antisymm
      ((riskAdjustedSupportBody P hβ hμ g).innerSupportFun_le_iff.mpr fun w hw ↦
        (mem_riskAdjustedSupportBody P hβ hμ g).mp hw d) ?_
    obtain ⟨w, hw, hatt⟩ := exists_mem_halfspace_attaining_euc
      (fun d' _ hc ↦ riskDirectionalSupport_smul_of_nonneg hβ hμ g hc d')
      (fun d₁ d₂ ↦ riskDirectionalSupport_add_le hβ hμ g d₁ d₂) hd
    rw [← hatt]
    exact (riskAdjustedSupportBody P hβ hμ g).inner_le_innerSupportFun d
      ((mem_riskAdjustedSupportBody P hβ hμ g).mpr hw)

/-- Convexity of `d ↦ riskDirectionalSupport P β μ g d` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem convexOn_riskDirectionalSupport {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) :
    ConvexOn ℝ Set.univ (riskDirectionalSupport P β μ g) := by
  refine (ConvexBody.convexOn_innerSupportFun (riskAdjustedSupportBody P hβ hμ g)).congr ?_
  intro d _
  exact innerSupportFun_riskAdjustedSupportBody P hβ hμ g d

private lemma integrableOn_inner_primitiveWrench_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns)
    (d : EuclideanSpace ℝ (Fin 6)) :
    IntegrableOn (fun u ↦ inner ℝ (primitiveWrench g ((P.map μ).quantile u) p) d)
      (Set.Ioo 0 (1 - β)) := by
  have _ := map_isProb hμ.aemeasurable
  have hq_int : IntegrableOn (P.map μ).quantile (Set.Ioo 0 (1 - β)) :=
    ((Measure.integrableOn_quantile_iff (P.map μ)).mpr (map_integrable_id hμ)).mono_set
      (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le))
  have hrew : (fun u ↦ inner ℝ (primitiveWrench g ((P.map μ).quantile u) p) d) =
      fun u ↦ inner ℝ (normalWrench g p) d +
        (P.map μ).quantile u * inner ℝ (tangentialWrench g p) d := by
    ext u
    rw [primitiveWrench_eq_add_smul, inner_add_left, real_inner_smul_left]
  rw [hrew]
  exact (integrableOn_const (by simp)).add (hq_int.mul_const _)

private lemma avg_quantile_inner_primitiveWrench {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns) (d : EuclideanSpace ℝ (Fin 6)) :
    (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β),
        inner ℝ (primitiveWrench g ((P.map μ).quantile u) p) d =
      inner ℝ (primitiveWrench g (riskAdjustedFriction P β μ) p) d := by
  have _ := map_isProb hμ.aemeasurable
  have hq_int : IntegrableOn (P.map μ).quantile (Set.Ioo 0 (1 - β)) :=
    ((Measure.integrableOn_quantile_iff (P.map μ)).mpr (map_integrable_id hμ)).mono_set
      (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le))
  have hrew : (fun u ↦ inner ℝ (primitiveWrench g ((P.map μ).quantile u) p) d) =
      fun u ↦ inner ℝ (normalWrench g p) d +
        (P.map μ).quantile u * inner ℝ (tangentialWrench g p) d := by
    ext u
    rw [primitiveWrench_eq_add_smul, inner_add_left, real_inner_smul_left]
  rw [hrew, integral_add (integrableOn_const (by simp)) (hq_int.mul_const _), setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (sub_pos.mpr hβ.2).le,
    smul_eq_mul, integral_mul_const, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (sub_pos.mpr hβ.2).ne', one_mul, ← mul_assoc ((1 - β)⁻¹)]
  rw [← lowerCVaR_apply, ← rvLowerCVaR_apply, ← riskAdjustedFriction_apply,
    primitiveWrench_eq_add_smul, inner_add_left, real_inner_smul_left]

/-- Containment of `riskAdjustedGwsBody P β μ g` inside `riskAdjustedSupportBody P hβ hμ g` when
`0 ≤ᵐ[P] μ`. -/
theorem riskAdjustedGwsBody_le_riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) (g : HardFingerGrasp nh) :
    riskAdjustedGwsBody P β μ g ≤ riskAdjustedSupportBody P hβ hμ g := by
  intro w hw
  rw [mem_riskAdjustedSupportBody]
  intro d
  refine le_trans ((riskAdjustedGwsBody P β μ g).inner_le_innerSupportFun d hw) ?_
  rw [riskAdjustedGwsBody_apply, gwsBody_def, ConvexBody.innerSupportFun_finRangeHullBody]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [← avg_quantile_inner_primitiveWrench hβ hμ g p d]
  have hmap : P.map (fun ω ↦ |μ ω|) = P.map μ :=
    Measure.map_congr (hμ_nn.mono fun ω hω ↦ abs_of_nonneg hω)
  have hsupp_int : IntegrableOn (fun u ↦ (gwsBody g ((P.map μ).quantile u)).innerSupportFun d)
      (Set.Ioo 0 (1 - β)) := by
    simpa only [hmap] using integrableOn_innerSupportFun_quantile hβ hμ g d
  rw [riskDirectionalSupport_eq_integral_quantile hβ hμ.aemeasurable hμ_nn g d]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hβ.2).le)
  refine setIntegral_mono_on (integrableOn_inner_primitiveWrench_quantile hβ hμ g p d)
    hsupp_int measurableSet_Ioo fun u _ ↦ ?_
  refine (gwsBody g ((P.map μ).quantile u)).inner_le_innerSupportFun d ?_
  rw [gwsBody_def]
  exact ConvexBody.apply_mem_finRangeHullBody (primitiveWrench g ((P.map μ).quantile u)) p

/-- Interior quantiles of any probability measure on `ℝ` belong to its topological support. -/
theorem quantile_mem_support (ν : Measure ℝ) [IsProbabilityMeasure ν] {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) : ν.quantile u ∈ ν.support := by
  by_contra hnot
  obtain ⟨U, hU_nhds, hU_null⟩ := Measure.notMem_support_iff_exists.mp hnot
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hball_null : ν (Metric.ball (ν.quantile u) δ) = 0 := measure_mono_null hball hU_null
  have hIoc_sub :
      Set.Ioc (ν.quantile u - δ / 2) (ν.quantile u) ⊆ Metric.ball (ν.quantile u) δ := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIoc_null : ν.real (Set.Ioc (ν.quantile u - δ / 2) (ν.quantile u)) = 0 := by
    rw [measureReal_def, measure_mono_null hIoc_sub hball_null, ENNReal.toReal_zero]
  rw [Measure.measureReal_Ioc_eq_cdf_sub ν (by linarith : ν.quantile u - δ / 2 ≤ ν.quantile u),
    sub_eq_zero] at hIoc_null
  have hle : u ≤ cdf ν (ν.quantile u - δ / 2) :=
    (Measure.le_cdf_quantile ν hu.2).trans hIoc_null.le
  have hq_le : ν.quantile u ≤ ν.quantile u - δ / 2 :=
    (Measure.quantile_le_iff ν hu.1 hu.2).mpr hle
  linarith

/-- Constant-maximizer equality between the support function of `riskAdjustedGwsBody` and
`riskDirectionalSupport`: if a single primitive wrench `p₀` maximizes `inner ℝ (·) d` across the
lower friction tail `(P.map μ).support ∩ Set.Iic (rvLowerVaR P β μ)`, equality holds in direction
`d`. -/
theorem innerSupportFun_riskAdjustedGwsBody_eq_of_constant_maximizer {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6))
    (hmax : ∃ p₀ : Fin g.nc × Fin g.ns,
      ∀ x ∈ (P.map μ).support ∩ Set.Iic (rvLowerVaR P β μ),
        (gwsBody g x).innerSupportFun d = inner ℝ (primitiveWrench g x p₀) d) :
    (riskAdjustedGwsBody P β μ g).innerSupportFun d = riskDirectionalSupport P β μ g d := by
  have _ := map_isProb hμ.aemeasurable
  refine le_antisymm ?_ ?_
  · calc (riskAdjustedGwsBody P β μ g).innerSupportFun d
        ≤ (riskAdjustedSupportBody P hβ hμ g).innerSupportFun d :=
          (riskAdjustedGwsBody P β μ g).innerSupportFun_le_iff.mpr fun _ hx ↦
            (riskAdjustedSupportBody P hβ hμ g).inner_le_innerSupportFun d
              (riskAdjustedGwsBody_le_riskAdjustedSupportBody hβ hμ hμ_nn g hx)
      _ = riskDirectionalSupport P β μ g d :=
          innerSupportFun_riskAdjustedSupportBody P hβ hμ g d
  · obtain ⟨p₀, hp₀⟩ := hmax
    have hcongr : ∫ u in Set.Ioo 0 (1 - β),
        (gwsBody g ((P.map μ).quantile u)).innerSupportFun d =
        ∫ u in Set.Ioo 0 (1 - β),
          inner ℝ (primitiveWrench g ((P.map μ).quantile u) p₀) d := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (sub_lt_self _ hβ.1)⟩
      have h1β01 : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self _ hβ.1⟩
      have hmem : (P.map μ).quantile u ∈
          (P.map μ).support ∩ Set.Iic (rvLowerVaR P β μ) := by
        refine ⟨quantile_mem_support (P.map μ) hu01, ?_⟩
        rw [rvLowerVaR_apply, lowerVaR_apply]
        exact Measure.monotoneOn_quantile (P.map μ) hu01 h1β01 hu.2.le
      exact hp₀ _ hmem
    rw [riskDirectionalSupport_eq_integral_quantile hβ hμ.aemeasurable hμ_nn g d, hcongr,
      avg_quantile_inner_primitiveWrench hβ hμ g p₀ d, riskAdjustedGwsBody_apply]
    refine (gwsBody g (riskAdjustedFriction P β μ)).inner_le_innerSupportFun d ?_
    rw [gwsBody_def]
    exact ConvexBody.apply_mem_finRangeHullBody _ p₀

end RiskDirectionalSupport

/-! ### Probabilistic force closure, certificate, and distribution-dependence -/

section ProbabilisticClosure

variable {nh : ℕ}

/-- Risk-sensitive Ferrari–Canny grasp quality
$Q_\beta(g) := \mathrm{CVaR}_\beta(\varepsilon(g, \mu))$ under friction distribution `P`. -/
noncomputable def qBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ)
    (g : HardFingerGrasp nh) : ℝ :=
  rvLowerCVaR P β (fun ω ↦ ferrariCannyMargin g (μ ω))

/-- Definitional unfolding of `qBeta`. -/
theorem qBeta_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) :
    qBeta (nh := nh) P β μ =
      fun g ↦ rvLowerCVaR P β (fun ω ↦ ferrariCannyMargin g (μ ω)) := by rfl

/-- Pointwise evaluation of `qBeta`. -/
@[grind =]
theorem qBeta_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ)
    (g : HardFingerGrasp nh) :
    qBeta P β μ g = rvLowerCVaR P β (fun ω ↦ ferrariCannyMargin g (μ ω)) := by rfl

/-- Probabilistic force closure at confidence level `β`: $Q_\beta(g) > 0$. -/
def IsProbabilisticallyClosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) : Prop :=
  0 < qBeta P β μ g

/-- Definitional unfolding of `IsProbabilisticallyClosed`. -/
theorem isProbabilisticallyClosed_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    IsProbabilisticallyClosed P β μ g = (0 < qBeta P β μ g) := by rfl

/-- Characterization of `IsProbabilisticallyClosed`. -/
@[simp, grind =]
theorem isProbabilisticallyClosed_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    IsProbabilisticallyClosed P β μ g ↔ 0 < qBeta P β μ g := Iff.rfl

/-- Integrability of `ω ↦ ferrariCannyMargin g (μ ω)` under `Integrable μ P`. -/
theorem integrable_ferrariCannyMargin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh) :
    Integrable (fun ω ↦ ferrariCannyMargin g (μ ω)) P :=
  integrable_comp_of_lipschitz (ferrariCannyMargin_lipschitzWith g) hμ

/-- Strict probabilistic force-closure certificate: `IsProbabilisticallyClosed P β μ g` implies
strictly more than `β` probability of force closure. -/
theorem prob_gt_zero_of_isProbabilisticallyClosed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    {g : HardFingerGrasp nh} (hclosed : IsProbabilisticallyClosed P β μ g) :
    β < P.real {ω | IsForceClosed g (μ ω)} := by
  rw [isProbabilisticallyClosed_iff, qBeta_apply] at hclosed
  have hprob := prob_gt_zero_of_pos_rvLowerCVaR hβ (integrable_ferrariCannyMargin hμ g) hclosed
  simpa only [ferrariCannyMargin_pos_iff_isForceClosed] using hprob

/-- Probabilistic force-closure certificate: `IsProbabilisticallyClosed P β μ g` guarantees
force closure with probability at least `β`. -/
theorem prob_isForceClosed_ge_of_isProbabilisticallyClosed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) {g : HardFingerGrasp nh}
    (hclosed : IsProbabilisticallyClosed P β μ g) :
    β ≤ P.real {ω | IsForceClosed g (μ ω)} :=
  (prob_gt_zero_of_isProbabilisticallyClosed hβ hμ hclosed).le

/-- Necessity of distribution-dependent quality metrics: for any grasp `g` that is force-closed
at `μNom` yet loses closure for nonnegative friction below a threshold `μStar`, the two-point law
`pδ` placing mass `δ + η` at `μLow ∈ [0, μStar)` and `1 - δ - η` at `μNom` violates probabilistic
closure for all `β ≥ 1 - δ` while `Measure.dirac μNom` satisfies probabilistic closure for all
`β ∈ [1 - δ, 1)`. Consequently, no grasp-only quality `Q : HardFingerGrasp nh → ℝ` can both
positively score `g` (`0 < Q g`) and universally certify force-closure probability `≥ 1 - δ`. -/
theorem necessity_of_distribution_dependent_quality (g : HardFingerGrasp nh)
    {μNom μStar μLow : ℝ} (hNom : 0 < ferrariCannyMargin g μNom)
    (hLow_crit : ∀ μ, 0 ≤ μ → μ < μStar → ferrariCannyMargin g μ ≤ 0)
    (hμLow_nn : 0 ≤ μLow) (hμLow : μLow < μStar)
    {δ η : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 (1 - δ)) :
    let pδ : Measure ℝ :=
      (ENNReal.ofReal (δ + η)) • Measure.dirac μLow +
        (ENNReal.ofReal (1 - δ - η)) • Measure.dirac μNom
    IsProbabilityMeasure pδ ∧
      pδ.real {μ | ¬ IsForceClosed g μ} = δ + η ∧
      δ < pδ.real {μ | ¬ IsForceClosed g μ} ∧
      pδ.real {μ | IsForceClosed g μ} < 1 - δ ∧
      (Measure.dirac μNom).real {μ | IsForceClosed g μ} = 1 ∧
      (∀ β, 1 - δ ≤ β → ¬ IsProbabilisticallyClosed pδ β id g) ∧
      (∀ β ∈ Set.Ico (1 - δ) 1, IsProbabilisticallyClosed (Measure.dirac μNom) β id g) ∧
      (∀ Q : HardFingerGrasp nh → ℝ,
        (∀ P : Measure ℝ, IsProbabilityMeasure P → 0 < Q g →
          1 - δ ≤ P.real {μ | IsForceClosed g μ}) → Q g ≤ 0) := by
  intro pδ
  have hw₁_pos : 0 < δ + η := add_pos hδ.1 hη.1
  have hw₂_pos : 0 < 1 - δ - η := sub_pos.mpr hη.2
  have hpδ_prob : IsProbabilityMeasure pδ := by
    refine ⟨?_⟩
    simp only [pδ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw₁_pos.le hw₂_pos.le, show δ + η + (1 - δ - η) = 1 by ring,
      ENNReal.ofReal_one]
  have hfc_nom : IsForceClosed g μNom :=
    (ferrariCannyMargin_pos_iff_isForceClosed g μNom).mp hNom
  have hnfc_low : ¬ IsForceClosed g μLow :=
    (ferrariCannyMargin_nonpos_iff_not_isForceClosed g μLow).mp (hLow_crit μLow hμLow_nn hμLow)
  have hloss : pδ.real {μ | ¬ IsForceClosed g μ} = δ + η := by
    rw [measureReal_def]
    simp only [pδ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply _ {μ | ¬ IsForceClosed g μ}]
    rw [Set.indicator_of_mem hnfc_low, Set.indicator_of_notMem (not_not.mpr hfc_nom)]
    simp [ENNReal.toReal_ofReal hw₁_pos.le]
  have hwin : pδ.real {μ | IsForceClosed g μ} = 1 - δ - η := by
    rw [measureReal_def]
    simp only [pδ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply _ {μ | IsForceClosed g μ}]
    rw [Set.indicator_of_notMem hnfc_low, Set.indicator_of_mem hfc_nom]
    simp [ENNReal.toReal_ofReal hw₂_pos.le]
  have hwin_lt : pδ.real {μ | IsForceClosed g μ} < 1 - δ := by
    rw [hwin]
    linarith [hη.1]
  have hdirac_win : (Measure.dirac μNom).real {μ | IsForceClosed g μ} = 1 := by
    rw [measureReal_def, Measure.dirac_apply_of_mem hfc_nom, ENNReal.toReal_one]
  have hid_pδ : Integrable id pδ := by
    have h1 : Integrable id ((ENNReal.ofReal (δ + η)) • Measure.dirac μLow) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable id ((ENNReal.ofReal (1 - δ - η)) • Measure.dirac μNom) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact h1.add_measure h2
  have hnot_pδ : ∀ β, 1 - δ ≤ β → ¬ IsProbabilisticallyClosed pδ β id g := by
    intro β hβ_ge hclosed
    rcases lt_or_ge β 1 with hβ_lt | hβ_ge1
    · have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (sub_pos.mpr hδ.2) hβ_ge, hβ_lt⟩
      have hprob := prob_gt_zero_of_isProbabilisticallyClosed hβ_Ioo hid_pδ hclosed
      dsimp only [id_eq] at hprob
      linarith [hwin_lt]
    · rw [isProbabilisticallyClosed_iff, qBeta_apply, rvLowerCVaR_apply,
        lowerCVaR_apply] at hclosed
      have h1β : 1 - β ≤ 0 := sub_nonpos.mpr hβ_ge1
      have hIoo : Set.Ioo (0 : ℝ) (1 - β) = ∅ :=
        Set.eq_empty_of_forall_notMem fun u hu ↦ (hu.2.trans_le h1β).not_gt hu.1
      rw [hIoo, setIntegral_empty, mul_zero] at hclosed
      exact lt_irrefl 0 hclosed
  have hdirac_closed :
      ∀ β ∈ Set.Ico (1 - δ) 1, IsProbabilisticallyClosed (Measure.dirac μNom) β id g := by
    intro β hβ
    have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (sub_pos.mpr hδ.2) hβ.1, hβ.2⟩
    rw [isProbabilisticallyClosed_iff, qBeta_apply, rvLowerCVaR_apply,
      show (fun ω ↦ ferrariCannyMargin g (id ω)) = ferrariCannyMargin g from rfl,
      Measure.map_dirac μNom, lowerCVaR_dirac (ferrariCannyMargin g μNom) hβ_Ioo]
    exact hNom
  refine ⟨hpδ_prob, hloss, by linarith [hη.1], hwin_lt, hdirac_win, hnot_pδ, hdirac_closed, ?_⟩
  intro Q hQ
  by_contra hQ_pos
  push Not at hQ_pos
  exact hwin_lt.not_ge (hQ pδ hpδ_prob hQ_pos)

end ProbabilisticClosure

end Papers.arxiv_2607_25049

end
