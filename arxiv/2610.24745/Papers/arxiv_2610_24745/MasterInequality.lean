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

public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.DistanceCutoff
public import Papers.arxiv_2610_24745.StructuralCalculus
public import Papers.arxiv_2610_24745.WeightedBochner

import PaperLib.Geometry.Riemannian.CutDomain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Maximum-Principle Localization and Master Inequality

Connected nonvanishing-gradient localization, Bernstein-type auxiliary test functions, smooth-locus
and cut-locus maximum-principle optimality conditions, profile coefficients `P_F, Q_F`, and the
ten-term master differential inequality for `arXiv:2610.24745v2` (*Interior gradient estimates for
mean curvature equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu), formalized under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian carriers.

## Main declarations and source correspondence (`arXiv:2610.24745v2`)

All declarations live in `Papers.«arxiv-2610.24745»`:
- Section 3.1 (`\eqref{eq-test}`, L1937–1960): `activeGradComponent`, `bernsteinTest`,
  `mem_activeGradComponent_self`, `activeGradComponent_subset_nonvanishingGradSet`,
  `activeGradComponent_subset_ball`, `gradNormSq_pos_of_mem_activeGradComponent`,
  `isConnected_activeGradComponent`, `isOpen_activeGradComponent`,
  `isCompact_closure_activeGradComponent`.
- Lemma 3.1 (`\label{lem:maximum-localization}`, L1961–2007): `exists_max_activeGradComponent`,
  `mgradient_and_principalOp_log_bernsteinTest_of_notMem_cutLocus`,
  `exists_supportedDistanceCutoff_optimality_of_mem_cutLocus`,
  `exists_smoothCutoff_at_maximizer`.
- `\eqref{eq-PQ}`, `\eqref{eq-I}`, `\eqref{eq-a-PQz}`, `\eqref{eq-b-PQlog}` (L2032–2075,
  L2306–2310, L2423–2434): `masterCoeffP`, `masterCoeffQ`, `masterCoeffP_id`, `masterCoeffQ_id`,
  `deriv_log_one_add_div_self`, `deriv_deriv_log_one_add_div_self`, `masterCoeffP_log_one_add`,
  `masterCoeffQ_log_one_add`, `masterTerm1`..`masterTerm10`.
- Lemma 3.2 (`\label{lem:master}`, `\eqref{eq-gradz-general}`, `\eqref{eq:master}`, L2077–2257):
  `mgradient_gradNormSq_at_maximizer`, `master_inequality`,
  `exists_maximizer_satisfying_master_inequality`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Connected component `Ω₀(p)` and Bernstein test function `Ψ` (`\eqref{eq-test}`) -/

section ActiveGradComponentAndTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Connected component `Ω₀(p)` of `B_{R₀}(p) ∩ {x | 0 < ‖∇u(x)‖²}` containing `p`. -/
def activeGradComponent (u : M → ℝ) (p : M) (R₀ : ℝ) : Set M :=
  connectedComponentIn (nonvanishingGradSet I u (Metric.ball p R₀)) p
theorem activeGradComponent_def (u : M → ℝ) (p : M) (R₀ : ℝ) :
    activeGradComponent I u p R₀ =
      connectedComponentIn (nonvanishingGradSet I u (Metric.ball p R₀)) p := by rfl

/-- Auxiliary Bernstein-type test function `Ψ(x) = 𝒯(u(x)) F(‖∇u(x)‖²) φ(x)`. -/
def bernsteinTest (u : M → ℝ) (p : M) (R₀ α : ℝ) (T F : ℝ → ℝ) (x : M) : ℝ :=
  T (u x) * F (gradNormSq I u x) * distanceCutoff p R₀ α x
theorem bernsteinTest_def (u : M → ℝ) (p : M) (R₀ α : ℝ) (T F : ℝ → ℝ) :
    bernsteinTest I u p R₀ α T F =
      fun x ↦ T (u x) * F (gradNormSq I u x) * distanceCutoff p R₀ α x := by rfl
@[simp, grind =] theorem bernsteinTest_apply (u : M → ℝ) (p : M) (R₀ α : ℝ) (T F : ℝ → ℝ)
    (x : M) : bernsteinTest I u p R₀ α T F x =
      T (u x) * F (gradNormSq I u x) * distanceCutoff p R₀ α x := by rfl

variable {I}

/-- Inclusion `Ω₀(p) ⊆ nonvanishingGradSet I u (B_{R₀}(p))`. -/
theorem activeGradComponent_subset_nonvanishingGradSet (u : M → ℝ) (p : M) (R₀ : ℝ) :
    activeGradComponent I u p R₀ ⊆ nonvanishingGradSet I u (Metric.ball p R₀) :=
  connectedComponentIn_subset _ _

/-- Inclusion `Ω₀(p) ⊆ B_{R₀}(p)`. -/
theorem activeGradComponent_subset_ball (u : M → ℝ) (p : M) (R₀ : ℝ) :
    activeGradComponent I u p R₀ ⊆ Metric.ball p R₀ :=
  (activeGradComponent_subset_nonvanishingGradSet u p R₀).trans (nonvanishingGradSet_subset u _)

/-- Points in `Ω₀(p)` have strictly positive squared gradient norm. -/
theorem gradNormSq_pos_of_mem_activeGradComponent {u : M → ℝ} {p x : M} {R₀ : ℝ}
    (hx : x ∈ activeGradComponent I u p R₀) : 0 < gradNormSq I u x :=
  (mem_nonvanishingGradSet_iff.mp (activeGradComponent_subset_nonvanishingGradSet u p R₀ hx)).2

/-- Closure inclusion `closure (Ω₀(p)) ⊆ closedBall p R₀`. -/
theorem closure_activeGradComponent_subset_closedBall (u : M → ℝ) (p : M) (R₀ : ℝ) :
    closure (activeGradComponent I u p R₀) ⊆ Metric.closedBall p R₀ :=
  (closure_mono (activeGradComponent_subset_ball u p R₀)).trans
    Metric.closure_ball_subset_closedBall

/-- The center `p` belongs to `Ω₀(p)` whenever `0 < R₀` and `0 < ‖∇u(p)‖²`. -/
@[simp] theorem mem_activeGradComponent_self {u : M → ℝ} {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hzp : 0 < gradNormSq I u p) : p ∈ activeGradComponent I u p R₀ :=
  mem_connectedComponentIn (mem_nonvanishingGradSet_iff.mpr ⟨Metric.mem_ball_self hR₀, hzp⟩)

/-- Preconnectedness of `Ω₀(p)`. -/
theorem isPreconnected_activeGradComponent (u : M → ℝ) (p : M) (R₀ : ℝ) :
    IsPreconnected (activeGradComponent I u p R₀) := isPreconnected_connectedComponentIn

/-- Connectedness of `Ω₀(p)` when `0 < R₀` and `0 < ‖∇u(p)‖²`. -/
theorem isConnected_activeGradComponent {u : M → ℝ} {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hzp : 0 < gradNormSq I u p) : IsConnected (activeGradComponent I u p R₀) :=
  ⟨⟨p, mem_activeGradComponent_self hR₀ hzp⟩, isPreconnected_activeGradComponent u p R₀⟩

/-- Relative closedness of `Ω₀(p)` inside `nonvanishingGradSet I u (B_{R₀}(p))`. -/
theorem closure_activeGradComponent_inter_subset {u : M → ℝ} {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hzp : 0 < gradNormSq I u p) :
    closure (activeGradComponent I u p R₀) ∩
      nonvanishingGradSet I u (Metric.ball p R₀) ⊆ activeGradComponent I u p R₀ :=
  (isPreconnected_connectedComponentIn.subset_closure
    (subset_inter subset_closure (connectedComponentIn_subset _ _))
    inter_subset_left).subset_connectedComponentIn
    ⟨subset_closure (mem_activeGradComponent_self hR₀ hzp),
      mem_nonvanishingGradSet_iff.mpr ⟨Metric.mem_ball_self hR₀, hzp⟩⟩
    inter_subset_right

/-- Openness of `Ω₀(p)` on a boundaryless manifold when `u ∈ C¹(B_{R₀}(p))`. -/
theorem isOpen_activeGradComponent [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {p : M} {R₀ : ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R₀)) :
    IsOpen (activeGradComponent I u p R₀) := by
  have _ : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact (isOpen_nonvanishingGradSet Metric.isOpen_ball hu1).connectedComponentIn

end ActiveGradComponentAndTest

/-! ### 2. Maximum-principle localization (Lemma 3.1, `\label{lem:maximum-localization}`) -/

section MaximumLocalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma localSmoothCutoff_optimality_at_max {u : M → ℝ} {p q : M} {R₀ R α : ℝ}
    (hR : R₀ ≤ R) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball p R)))
    {T F : ℝ → ℝ} (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hT_c2 : ∀ y ∈ activeGradComponent I u p R₀, ContDiffAt ℝ 2 T (u y))
    (hF_pos : ∀ s > 0, 0 < F s) (hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 F s)
    (hq : q ∈ activeGradComponent I u p R₀)
    (hmax : IsMaxOn (bernsteinTest I u p R₀ α T F) (closure (activeGradComponent I u p R₀)) q)
    {V : Set M} {φLoc : M → ℝ} (hV_open : IsOpen V) (hqV : q ∈ V) (hV_sub : V ⊆ Metric.ball p R₀)
    (hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 φLoc q)
    (hφ_bounds : ∀ x ∈ V, 0 < φLoc x ∧ φLoc x ≤ distanceCutoff p R₀ α x)
    (hφ_eq : φLoc q = distanceCutoff p R₀ α q) :
    mgradient I (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q = 0 ∧
      principalOp I u (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q ≤ 0 := by
  let Ω₀ := activeGradComponent I u p R₀
  let Ψ := bernsteinTest I u p R₀ α T F
  let ΨLoc : M → ℝ := fun x ↦ T (u x) * F (gradNormSq I u x) * φLoc x
  have hΩ₀_open : IsOpen Ω₀ := isOpen_activeGradComponent (hu1.mono (Metric.ball_subset_ball hR))
  have hcl_nhds : closure Ω₀ ∈ 𝓝 q :=
    Filter.mem_of_superset (hΩ₀_open.mem_nhds hq) subset_closure
  have hW_mem : V ∩ Ω₀ ∈ 𝓝 q := (hV_open.inter hΩ₀_open).mem_nhds ⟨hqV, hq⟩
  have hΨLoc_pos_le : ∀ x ∈ V ∩ Ω₀, 0 < ΨLoc x ∧ ΨLoc x ≤ Ψ x := fun x hx ↦ by
    have hTF : 0 < T (u x) * F (gradNormSq I u x) := mul_pos
      (hT_pos x (Metric.ball_subset_closedBall (hV_sub hx.1)))
      (hF_pos _ (gradNormSq_pos_of_mem_activeGradComponent hx.2))
    exact ⟨mul_pos hTF (hφ_bounds x hx.1).1,
      mul_le_mul_of_nonneg_left (hφ_bounds x hx.1).2 hTF.le⟩
  have hlocMax_ΨLoc : IsLocalMax ΨLoc q :=
    Filter.EventuallyLE.isLocalMax
      (Filter.eventually_of_mem hW_mem fun x hx ↦ (hΨLoc_pos_le x hx).2)
      (by simp [Ψ, ΨLoc, hφ_eq]) (hmax.isLocalMax hcl_nhds)
  have hlocMax_log : IsLocalMax (fun x ↦ Real.log (ΨLoc x)) q := by
    filter_upwards [hlocMax_ΨLoc, hW_mem] with x hx_le hxW
      using Real.log_le_log (hΨLoc_pos_le x hxW).1 hx_le
  have hq_pos : 0 < gradNormSq I u q := gradNormSq_pos_of_mem_activeGradComponent hq
  have hq_nvR : q ∈ nonvanishingGradSet I u (Metric.ball p R) :=
    mem_nonvanishingGradSet_iff.mpr
      ⟨Metric.ball_subset_ball hR (activeGradComponent_subset_ball u p R₀ hq), hq_pos⟩
  have hu_c3 : ContMDiffAt I 𝓘(ℝ) 3 u q :=
    (hu3 q hq_nvR).contMDiffAt ((isOpen_nonvanishingGradSet Metric.isOpen_ball hu1).mem_nhds hq_nvR)
  have hu_c2 : ContMDiffAt I 𝓘(ℝ) 2 u q := hu_c3.of_le (by norm_num)
  have hz_c2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) q :=
    contMDiffAt_gradNormSq (k := 2) (by
      have h3 : (((2 : ℕ∞) : ℕ∞ω) + 1) = 3 := by norm_num
      rwa [h3])
  have hΨLoc_c2 : ContMDiffAt I 𝓘(ℝ) 2 ΨLoc q :=
    (((hT_c2 q hq).comp_contMDiffAt hu_c2).mul ((hF_c2 _ hq_pos).comp_contMDiffAt hz_c2)).mul hφ_c2
  have hlog_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ Real.log (ΨLoc x)) q :=
    (Real.contDiffAt_log.mpr (hΨLoc_pos_le q ⟨hqV, hq⟩).1.ne').comp_contMDiffAt hΨLoc_c2
  have hq_nb : q ∉ I.boundary M := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := M)]; exact Set.notMem_empty q
  exact ⟨mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary hq_nb (hlog_c2.of_le one_le_two)
    hlocMax_log, principalOp_nonpos_of_isLocalMax u hlog_c2 hlocMax_log⟩

variable [IsRiemannianManifold I M]

/-- Cut-locus optimality (Lemma 3.1 when `q ∈ Cut(p)`): for all sufficiently small `ε > 0`, the
Calabi-supported cutoff `supportedDistanceCutoff R₀ α rSupp` satisfies first- and second-order
logarithmic optimality at `q` together with the Lemma 2.4(iii) cutoff bounds. -/
theorem exists_supportedDistanceCutoff_optimality_of_mem_cutLocus {u : M → ℝ} {p q : M}
    {R₀ R α μ : ℝ} (hR : R₀ ≤ R) (hα : 0 < α) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball p R)))
    {T F : ℝ → ℝ} (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hT_c2 : ∀ y ∈ activeGradComponent I u p R₀, ContDiffAt ℝ 2 T (u y))
    (hF_pos : ∀ s > 0, 0 < F s) (hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 F s)
    (hq : q ∈ activeGradComponent I u p R₀) (hq_cut : q ∈ cutLocus I M p)
    (hmax : IsMaxOn (bernsteinTest I u p R₀ α T F) (closure (activeGradComponent I u p R₀)) q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (V : Set M) (rSupp : M → ℝ),
      IsOpen V ∧ q ∈ V ∧ V ⊆ Metric.ball p R₀ ∧
      ContMDiffOn I 𝓘(ℝ) ∞ (supportedDistanceCutoff R₀ α rSupp) V ∧
      supportedDistanceCutoff R₀ α rSupp q = distanceCutoff p R₀ α q ∧
      mgradient I (fun x ↦ Real.log
        (T (u x) * F (gradNormSq I u x) * supportedDistanceCutoff R₀ α rSupp x)) q = 0 ∧
      principalOp I u (fun x ↦ Real.log
        (T (u x) * F (gradNormSq I u x) * supportedDistanceCutoff R₀ α rSupp x)) q ≤ 0 ∧
      -cutoffOpConst (Module.finrank ℝ E) α * (cutoffScale R₀ μ + ε * (1 + R₀) / R₀ ^ 2) *
          distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
        principalOp I u (fun x ↦ Real.log (supportedDistanceCutoff R₀ α rSupp x)) q ∧
      ‖mgradient I (supportedDistanceCutoff R₀ α rSupp) q‖ ^ 2 /
          supportedDistanceCutoff R₀ α rSupp q ^ 2 ≤
        cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by
  have hq_ball : q ∈ Metric.ball p R₀ := activeGradComponent_subset_ball u p R₀ hq
  filter_upwards [exists_supportedDistanceCutoff_of_mem_cutLocus u hR hα hμ hcomp ⟨hq_ball, hq_cut⟩]
    with ε ⟨V, rSupp, hV_open, hqV, hV_sub, hφ_smooth, hφ_bounds, hφ_eq, hL_est, hgrad_est, _⟩
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (supportedDistanceCutoff R₀ α rSupp) q :=
    ((hφ_smooth q hqV).contMDiffAt (hV_open.mem_nhds hqV)).of_le (by simp)
  obtain ⟨hgrad0, hop0⟩ := localSmoothCutoff_optimality_at_max hR hu1 hu3 hT_pos hT_c2 hF_pos
    hF_c2 hq hmax hV_open hqV hV_sub hφ_c2 hφ_bounds hφ_eq
  refine ⟨V, rSupp, hV_open, hqV, hV_sub, hφ_smooth, hφ_eq, hgrad0, hop0, ?_, hgrad_est⟩
  rwa [principalOp_log u hφ_c2 (hφ_bounds q hqV).1]

section CompleteLocalization

variable [CompleteSpace M]

/-- By Hopf–Rinow properness, `closure (activeGradComponent I u p R₀)` is compact. -/
theorem isCompact_closure_activeGradComponent (u : M → ℝ) (p : M) (R₀ : ℝ) :
    IsCompact (closure (activeGradComponent I u p R₀)) := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  exact (isCompact_closedBall p R₀).of_isClosed_subset isClosed_closure
    (closure_activeGradComponent_subset_closedBall u p R₀)

/-- Existence and interior localization of a global maximizer of `bernsteinTest` on
`closure (activeGradComponent I u p R₀)` (Lemma 3.1, first part). -/
theorem exists_max_activeGradComponent {u : M → ℝ} {p : M} {R₀ R α : ℝ}
    (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (hα : 0 < α)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hzp : 0 < gradNormSq I u p) {T F : ℝ → ℝ}
    (hT_cont : ContinuousOn T (u '' Metric.closedBall p R₀))
    (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hF_cont : ContinuousOn F (Ici 0)) (hF0 : F 0 = 0) (hF_pos : ∀ s > 0, 0 < F s) :
    ∃ q ∈ activeGradComponent I u p R₀,
      IsMaxOn (bernsteinTest I u p R₀ α T F) (closure (activeGradComponent I u p R₀)) q ∧
      0 < bernsteinTest I u p R₀ α T F p ∧
      bernsteinTest I u p R₀ α T F p ≤ bernsteinTest I u p R₀ α T F q := by
  let Ω₀ := activeGradComponent I u p R₀
  let Ψ := bernsteinTest I u p R₀ α T F
  have hsub_cb : closure Ω₀ ⊆ Metric.closedBall p R₀ :=
    closure_activeGradComponent_subset_closedBall u p R₀
  have hsub_R : closure Ω₀ ⊆ Metric.ball p R := hsub_cb.trans (Metric.closedBall_subset_ball hR₀R)
  have hTu_cont : ContinuousOn (fun x ↦ T (u x)) (closure Ω₀) :=
    hT_cont.comp (hu1.continuousOn.mono hsub_R)
      ((mapsTo_image u (Metric.closedBall p R₀)).mono_left hsub_cb)
  have hFz_cont : ContinuousOn (fun x ↦ F (gradNormSq I u x)) (closure Ω₀) :=
    hF_cont.comp ((continuousOn_gradNormSq Metric.isOpen_ball hu1).mono hsub_R)
      fun x _ ↦ gradNormSq_nonneg u x
  have hΨ_cont : ContinuousOn Ψ (closure Ω₀) :=
    (hTu_cont.mul hFz_cont).mul (continuous_distanceCutoff p R₀ hα.le).continuousOn
  have hp_cl : p ∈ closure Ω₀ := subset_closure (mem_activeGradComponent_self hR₀ hzp)
  have hΨp_pos : 0 < Ψ p := by
    dsimp only [Ψ]; rw [bernsteinTest_apply, distanceCutoff_self, mul_one]
    exact mul_pos (hT_pos p (Metric.mem_closedBall_self hR₀.le)) (hF_pos _ hzp)
  have hΨ_bdry : ∀ x ∈ closure Ω₀ \ Ω₀, Ψ x < Ψ p := fun x ⟨hx_cl, hx_not⟩ ↦ by
    suffices h0 : Ψ x = 0 by rw [h0]; exact hΨp_pos
    dsimp only [Ψ]; rw [bernsteinTest_apply]
    by_cases hx_ball : x ∈ Metric.ball p R₀
    · have hx_not_nv : x ∉ nonvanishingGradSet I u (Metric.ball p R₀) := fun hnv ↦
        hx_not (closure_activeGradComponent_inter_subset hR₀ hzp ⟨hx_cl, hnv⟩)
      have hzx0 : gradNormSq I u x = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ hx_not_nv (mem_nonvanishingGradSet_iff.mpr ⟨hx_ball, hpos⟩))
        (gradNormSq_nonneg u x)
      rw [hzx0, hF0, mul_zero, zero_mul]
    · rw [distanceCutoff_eq_zero_of_le_dist hR₀ hα
        (by rw [dist_comm]; exact not_lt.mp (hx_ball ∘ Metric.mem_ball.mpr)), mul_zero]
  obtain ⟨q, hq, hmax⟩ := (isCompact_closure_activeGradComponent u p R₀).exists_isMaxOn_mem_subset
    hΨ_cont hp_cl hΨ_bdry
  exact ⟨q, hq, hmax, hΨp_pos, hmax hp_cl⟩

/-- Smooth-locus optimality (Lemma 3.1 when `q ∉ Cut(p)`): at any maximizer `q ∈ Ω₀(p) \ Cut(p)`,
`∇(log Ψ)(q) = 0` and `ℒ(log Ψ)(q) ≤ 0`. -/
theorem mgradient_and_principalOp_log_bernsteinTest_of_notMem_cutLocus {u : M → ℝ} {p q : M}
    {R₀ R α : ℝ} (hR : R₀ ≤ R) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball p R)))
    {T F : ℝ → ℝ} (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hT_c2 : ∀ y ∈ activeGradComponent I u p R₀, ContDiffAt ℝ 2 T (u y))
    (hF_pos : ∀ s > 0, 0 < F s) (hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 F s)
    (hq : q ∈ activeGradComponent I u p R₀) (hq_cut : q ∉ cutLocus I M p)
    (hmax : IsMaxOn (bernsteinTest I u p R₀ α T F) (closure (activeGradComponent I u p R₀)) q) :
    mgradient I (fun x ↦ Real.log (bernsteinTest I u p R₀ α T F x)) q = 0 ∧
      principalOp I u (fun x ↦ Real.log (bernsteinTest I u p R₀ α T F x)) q ≤ 0 := by
  let V : Set M := Metric.ball p R₀ \ cutLocus I M p
  have hV_open : IsOpen V := Metric.isOpen_ball.sdiff (Manifold.isClosed_cutLocus (I := I) p)
  have hqV : q ∈ V := ⟨activeGradComponent_subset_ball u p R₀ hq, hq_cut⟩
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (distanceCutoff p R₀ α) q :=
    ((contMDiffOn_distanceCutoff_ball_sdiff_cutLocus (I := I) p R₀ α q hqV).contMDiffAt
      (hV_open.mem_nhds hqV)).of_le (by simp)
  exact localSmoothCutoff_optimality_at_max hR hu1 hu3 hT_pos hT_c2 hF_pos hF_c2 hq hmax hV_open
    hqV sdiff_subset hφ_c2 (fun _ hx ↦ ⟨distanceCutoff_pos_of_mem_ball α hx.1, le_rfl⟩) rfl

/-- Unified smooth local cutoff optimality at any maximizer `q ∈ activeGradComponent I u p R₀`
(whether `q = p`, `q ∈ B_{R₀}(p) \ ({p} ∪ Cut(p))`, or `q ∈ Cut(p)`). -/
theorem exists_smoothCutoff_at_maximizer {u : M → ℝ} {p q : M} {R₀ R α μ : ℝ}
    (hR : R₀ ≤ R) (hα : 0 < α) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball p R)))
    {T F : ℝ → ℝ} (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hT_c2 : ∀ y ∈ activeGradComponent I u p R₀, ContDiffAt ℝ 2 T (u y))
    (hF_pos : ∀ s > 0, 0 < F s) (hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 F s)
    (hq : q ∈ activeGradComponent I u p R₀)
    (hmax : IsMaxOn (bernsteinTest I u p R₀ α T F) (closure (activeGradComponent I u p R₀)) q) :
    ∃ (V : Set M) (φLoc : M → ℝ),
      IsOpen V ∧ q ∈ V ∧ V ⊆ Metric.ball p R₀ ∧ ContMDiffOn I 𝓘(ℝ) ∞ φLoc V ∧
      0 < φLoc q ∧ φLoc q = distanceCutoff p R₀ α q ∧
      mgradient I (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q = 0 ∧
      principalOp I u (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q ≤ 0 ∧
      -(2 * cutoffOpConst (Module.finrank ℝ E) α) * cutoffScale R₀ μ *
          distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
        principalOp I u (fun x ↦ Real.log (φLoc x)) q ∧
      ‖mgradient I φLoc q‖ ^ 2 / φLoc q ^ 2 ≤
        cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by
  obtain ⟨V, φLoc, hV_open, hqV, hV_sub, hφ_smooth, hφ_bounds, hφ_eq, hL_est, hgrad_est⟩ :=
    exists_localSmoothCutoff_of_mem_ball u hR hα hμ hcomp
      (activeGradComponent_subset_ball u p R₀ hq)
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 φLoc q :=
    ((hφ_smooth q hqV).contMDiffAt (hV_open.mem_nhds hqV)).of_le (by simp)
  obtain ⟨hgrad0, hop0⟩ := localSmoothCutoff_optimality_at_max hR hu1 hu3 hT_pos hT_c2 hF_pos
    hF_c2 hq hmax hV_open hqV hV_sub hφ_c2 hφ_bounds hφ_eq
  exact ⟨V, φLoc, hV_open, hqV, hV_sub, hφ_smooth, (hφ_bounds q hqV).1, hφ_eq, hgrad0, hop0,
    hL_est, hgrad_est⟩

end CompleteLocalization

end MaximumLocalization

/-! ### 3. Coefficients `P_F, Q_F` (`\eqref{eq-PQ}`) and master terms (`\eqref{eq-I}`) -/

section MasterCoefficientsAndTerms

/-- Auxiliary coefficient `P_F(z) = F''/F - (F'/F)² + ((3 + 2 z) / (2 (1 + z)²)) (F'/F)`
(`\eqref{eq-PQ}`, first equation, written with `W² = 1 + z`). -/
def masterCoeffP (F : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv F) z / F z - (deriv F z / F z) ^ 2 +
    (3 + 2 * z) / (2 * (1 + z) ^ 2) * (deriv F z / F z)
theorem masterCoeffP_def (F : ℝ → ℝ) :
    masterCoeffP F = fun z ↦
      deriv (deriv F) z / F z - (deriv F z / F z) ^ 2 +
        (3 + 2 * z) / (2 * (1 + z) ^ 2) * (deriv F z / F z) := by rfl
@[simp, grind =] theorem masterCoeffP_apply (F : ℝ → ℝ) (z : ℝ) :
    masterCoeffP F z =
      deriv (deriv F) z / F z - (deriv F z / F z) ^ 2 +
        (3 + 2 * z) / (2 * (1 + z) ^ 2) * (deriv F z / F z) := by rfl

/-- Auxiliary coefficient `Q_F(z) = -(F''/F) + (F'/F)² - (1 / (1 + z)) (F'/F)` (`\eqref{eq-PQ}`,
second equation, written with `W² = 1 + z`). -/
def masterCoeffQ (F : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(deriv (deriv F) z / F z) + (deriv F z / F z) ^ 2 - 1 / (1 + z) * (deriv F z / F z)
theorem masterCoeffQ_def (F : ℝ → ℝ) :
    masterCoeffQ F = fun z ↦
      -(deriv (deriv F) z / F z) + (deriv F z / F z) ^ 2 - 1 / (1 + z) * (deriv F z / F z) := by rfl
@[simp, grind =] theorem masterCoeffQ_apply (F : ℝ → ℝ) (z : ℝ) :
    masterCoeffQ F z =
      -(deriv (deriv F) z / F z) + (deriv F z / F z) ^ 2 - 1 / (1 + z) * (deriv F z / F z) := by rfl

/-- Evaluation `P_id(z) = -(2 + z) / (2 z² (1 + z)²)` for `F = id` (`\eqref{eq-a-PQz}`). -/
theorem masterCoeffP_id {z : ℝ} (hz : z ≠ 0) (h1z : 1 + z ≠ 0) :
    masterCoeffP id z = -(2 + z) / (2 * z ^ 2 * (1 + z) ^ 2) := by
  have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id x).deriv
  rw [masterCoeffP_apply, hd, deriv_const, id_eq, zero_div]; field_simp [hz, h1z]; ring

/-- Evaluation `Q_id(z) = 1 / (z² (1 + z))` for `F = id` (`\eqref{eq-a-PQz}`). -/
theorem masterCoeffQ_id {z : ℝ} (hz : z ≠ 0) (h1z : 1 + z ≠ 0) :
    masterCoeffQ id z = 1 / (z ^ 2 * (1 + z)) := by
  have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id x).deriv
  rw [masterCoeffQ_apply, hd, deriv_const, id_eq, zero_div]; field_simp [hz, h1z]; ring

private lemma deriv_log_one_add {z : ℝ} (h1z : 1 + z ≠ 0) :
    deriv (fun s : ℝ ↦ Real.log (1 + s)) z = (1 + z)⁻¹ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  simpa only [one_div] using (h1.log h1z).deriv

private lemma deriv_deriv_log_one_add {z : ℝ} (h1z : 0 < 1 + z) :
    deriv (deriv (fun s : ℝ ↦ Real.log (1 + s))) z = -((1 + z) ^ 2)⁻¹ := by
  have hopen : IsOpen {w : ℝ | 0 < 1 + w} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hev : deriv (fun s : ℝ ↦ Real.log (1 + s)) =ᶠ[𝓝 z] fun w : ℝ ↦ (1 + w)⁻¹ := by
    filter_upwards [hopen.mem_nhds h1z] with w hw using deriv_log_one_add hw.ne'
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  rw [hev.deriv_eq]; exact ((h1.inv h1z.ne').congr_deriv (by ring)).deriv

/-- Logarithmic derivative `(F'/F)(z) = 1 / ((1 + z) log(1 + z))` for `F(s) = log(1 + s)` and
`0 < z` (`\eqref{eq-b-PQlog}`). -/
theorem deriv_log_one_add_div_self {z : ℝ} (hz : 0 < z) :
    deriv (fun s : ℝ ↦ Real.log (1 + s)) z / Real.log (1 + z) =
      1 / ((1 + z) * Real.log (1 + z)) := by
  rw [deriv_log_one_add (by linarith : 1 + z ≠ 0), inv_eq_one_div, div_div]

/-- Normalized second derivative `(F''/F)(z) = -1 / ((1 + z)² log(1 + z))` for
`F(s) = log(1 + s)` and `0 < z` (`\eqref{eq-b-PQlog}`). -/
theorem deriv_deriv_log_one_add_div_self {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun s : ℝ ↦ Real.log (1 + s))) z / Real.log (1 + z) =
      -(1 / ((1 + z) ^ 2 * Real.log (1 + z))) := by
  rw [deriv_deriv_log_one_add (by linarith : 0 < 1 + z), neg_div, inv_eq_one_div, div_div]

/-- Evaluation `P_F(z) = (log(1 + z) - 2(1 + z)) / (2 (1 + z)³ log(1 + z)²)` for
`F(s) = log(1 + s)` and `0 < z` (`\eqref{eq-b-PQlog}`). -/
theorem masterCoeffP_log_one_add {z : ℝ} (hz : 0 < z) :
    masterCoeffP (fun s : ℝ ↦ Real.log (1 + s)) z =
      (Real.log (1 + z) - 2 * (1 + z)) / (2 * (1 + z) ^ 3 * Real.log (1 + z) ^ 2) := by
  have h1z : 0 < 1 + z := by linarith
  have hlog : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  rw [masterCoeffP_apply, deriv_deriv_log_one_add_div_self hz, deriv_log_one_add_div_self hz]
  field_simp [h1z.ne', hlog.ne']; ring

/-- Evaluation `Q_F(z) = 1 / ((1 + z)² log(1 + z)²)` for `F(s) = log(1 + s)` and `0 < z`
(`\eqref{eq-b-PQlog}`). -/
theorem masterCoeffQ_log_one_add {z : ℝ} (hz : 0 < z) :
    masterCoeffQ (fun s : ℝ ↦ Real.log (1 + s)) z =
      1 / ((1 + z) ^ 2 * Real.log (1 + z) ^ 2) := by
  have h1z : 0 < 1 + z := by linarith
  have hlog : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  rw [masterCoeffQ_apply, deriv_deriv_log_one_add_div_self hz, deriv_log_one_add_div_self hz]
  field_simp [h1z.ne', hlog.ne']; ring

section MasterTerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Term1
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Master term `I_1 = 2 (F'(z)/F(z)) W ⟪∇^h f(q, ∇u(q)), ∇u(q)⟫` (`\eqref{eq-I}`). -/
def masterTerm1 (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) (q : M) : ℝ :=
  2 * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
    inner ℝ (horizontalGradient I f q (mgradient I u q)) (mgradient I u q)
theorem masterTerm1_def (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) :
    masterTerm1 I u f F = fun q ↦
      2 * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
        inner ℝ (horizontalGradient I f q (mgradient I u q)) (mgradient I u q) := by rfl
@[simp, grind =] theorem masterTerm1_apply (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ)
    (q : M) : masterTerm1 I u f F q =
      2 * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
        inner ℝ (horizontalGradient I f q (mgradient I u q)) (mgradient I u q) := by rfl

end Term1

/-- Master term `I_2 = (F'(z)/F(z)) W ⟪∇^v f(q, ∇u(q)), ∇z(q)⟫` (`\eqref{eq-I}`). -/
def masterTerm2 (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) (q : M) : ℝ :=
  (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
    inner ℝ (verticalGradient I f q (mgradient I u q)) (mgradient I (gradNormSq I u) q)
theorem masterTerm2_def (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) :
    masterTerm2 I u f F = fun q ↦
      (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
        inner ℝ (verticalGradient I f q (mgradient I u q)) (mgradient I (gradNormSq I u) q) := by
  rfl
@[simp, grind =] theorem masterTerm2_apply (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ)
    (q : M) : masterTerm2 I u f F q =
      (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * areaFactor I u q *
        inner ℝ (verticalGradient I f q (mgradient I u q)) (mgradient I (gradNormSq I u) q) := by
  rfl

/-- Master term `I_3 = (2 / n) (F'(z)/F(z)) W² f(q, ∇u(q))²` (`\eqref{eq-I}`). -/
def masterTerm3 (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) (q : M) : ℝ :=
  (2 / (Module.finrank ℝ E : ℝ)) * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) *
    areaFactor I u q ^ 2 * f (TotalSpace.mk' E q (mgradient I u q)) ^ 2
theorem masterTerm3_def (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ) :
    masterTerm3 I u f F = fun q ↦
      (2 / (Module.finrank ℝ E : ℝ)) * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) *
        areaFactor I u q ^ 2 * f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 := by rfl
@[simp, grind =] theorem masterTerm3_apply (u : M → ℝ) (f : TangentBundle I M → ℝ) (F : ℝ → ℝ)
    (q : M) : masterTerm3 I u f F q =
      (2 / (Module.finrank ℝ E : ℝ)) * (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) *
        areaFactor I u q ^ 2 * f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 := by rfl

/-- Master term `I_4 = (𝒯'(u(q))/𝒯(u(q))) (f(q, ∇u(q)) / W)` (`\eqref{eq-I}`). -/
def masterTerm4 (u : M → ℝ) (f : TangentBundle I M → ℝ) (T : ℝ → ℝ) (q : M) : ℝ :=
  (deriv T (u q) / T (u q)) * (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q)
theorem masterTerm4_def (u : M → ℝ) (f : TangentBundle I M → ℝ) (T : ℝ → ℝ) :
    masterTerm4 I u f T = fun q ↦
      (deriv T (u q) / T (u q)) *
        (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q) := by rfl
@[simp, grind =] theorem masterTerm4_apply (u : M → ℝ) (f : TangentBundle I M → ℝ) (T : ℝ → ℝ)
    (q : M) : masterTerm4 I u f T q =
      (deriv T (u q) / T (u q)) *
        (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q) := by rfl

/-- Master term `I_5 = (𝒯''(u(q))/𝒯(u(q)) - (𝒯'(u(q))/𝒯(u(q)))²) (z / W²)` (`\eqref{eq-I}`). -/
def masterTerm5 (u : M → ℝ) (T : ℝ → ℝ) (q : M) : ℝ :=
  (deriv (deriv T) (u q) / T (u q) - (deriv T (u q) / T (u q)) ^ 2) *
    (gradNormSq I u q / areaFactor I u q ^ 2)
theorem masterTerm5_def (u : M → ℝ) (T : ℝ → ℝ) :
    masterTerm5 I u T = fun q ↦
      (deriv (deriv T) (u q) / T (u q) - (deriv T (u q) / T (u q)) ^ 2) *
        (gradNormSq I u q / areaFactor I u q ^ 2) := by rfl
@[simp, grind =] theorem masterTerm5_apply (u : M → ℝ) (T : ℝ → ℝ) (q : M) : masterTerm5 I u T q =
    (deriv (deriv T) (u q) / T (u q) - (deriv T (u q) / T (u q)) ^ 2) *
      (gradNormSq I u q / areaFactor I u q ^ 2) := by rfl

/-- Master term `I_6 = P_F(z) ‖∇z(q)‖²` (`\eqref{eq-I}`). -/
def masterTerm6 (u : M → ℝ) (F : ℝ → ℝ) (q : M) : ℝ :=
  masterCoeffP F (gradNormSq I u q) * ‖mgradient I (gradNormSq I u) q‖ ^ 2
theorem masterTerm6_def (u : M → ℝ) (F : ℝ → ℝ) :
    masterTerm6 I u F =
      fun q ↦ masterCoeffP F (gradNormSq I u q) * ‖mgradient I (gradNormSq I u) q‖ ^ 2 := by rfl
@[simp, grind =] theorem masterTerm6_apply (u : M → ℝ) (F : ℝ → ℝ) (q : M) :
    masterTerm6 I u F q =
      masterCoeffP F (gradNormSq I u q) * ‖mgradient I (gradNormSq I u) q‖ ^ 2 := by rfl

/-- Master term `I_7 = Q_F(z) (⟪∇z(q), ∇u(q)⟫² / W²)` (`\eqref{eq-I}`). -/
def masterTerm7 (u : M → ℝ) (F : ℝ → ℝ) (q : M) : ℝ :=
  masterCoeffQ F (gradNormSq I u q) *
    (inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 / areaFactor I u q ^ 2)
theorem masterTerm7_def (u : M → ℝ) (F : ℝ → ℝ) :
    masterTerm7 I u F = fun q ↦ masterCoeffQ F (gradNormSq I u q) *
      (inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 /
        areaFactor I u q ^ 2) := by rfl
@[simp, grind =] theorem masterTerm7_apply (u : M → ℝ) (F : ℝ → ℝ) (q : M) :
    masterTerm7 I u F q = masterCoeffQ F (gradNormSq I u q) *
      (inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 /
        areaFactor I u q ^ 2) := by rfl

/-- Master term `I_8 = (f(q, ∇u(q)) / W) ⟪∇u(q), φLoc(q)⁻¹ • ∇φLoc(q)⟫` (`\eqref{eq-I}`). -/
def masterTerm8 (u : M → ℝ) (f : TangentBundle I M → ℝ) (φLoc : M → ℝ) (q : M) : ℝ :=
  (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q) *
    inner ℝ (mgradient I u q) ((φLoc q)⁻¹ • mgradient I φLoc q)
theorem masterTerm8_def (u : M → ℝ) (f : TangentBundle I M → ℝ) (φLoc : M → ℝ) :
    masterTerm8 I u f φLoc = fun q ↦
      (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q) *
        inner ℝ (mgradient I u q) ((φLoc q)⁻¹ • mgradient I φLoc q) := by rfl
@[simp, grind =] theorem masterTerm8_apply (u : M → ℝ) (f : TangentBundle I M → ℝ)
    (φLoc : M → ℝ) (q : M) : masterTerm8 I u f φLoc q =
      (f (TotalSpace.mk' E q (mgradient I u q)) / areaFactor I u q) *
        inner ℝ (mgradient I u q) ((φLoc q)⁻¹ • mgradient I φLoc q) := by rfl

/-- Master term `I_9 = 2 (n - 1) κ² z (F'(z)/F(z))` (`\eqref{eq-I}`). -/
def masterTerm9 (u : M → ℝ) (F : ℝ → ℝ) (κ : ℝ) (q : M) : ℝ :=
  2 * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u q *
    (deriv F (gradNormSq I u q) / F (gradNormSq I u q))
theorem masterTerm9_def (u : M → ℝ) (F : ℝ → ℝ) (κ : ℝ) :
    masterTerm9 I u F κ = fun q ↦
      2 * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u q *
        (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) := by rfl
@[simp, grind =] theorem masterTerm9_apply (u : M → ℝ) (F : ℝ → ℝ) (κ : ℝ) (q : M) :
    masterTerm9 I u F κ q =
      2 * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u q *
        (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) := by rfl

end MasterTerms

/-- Master term `I_{10} = (2 C_{n,α}) K(R₀, μ) φ(q)^{-2/α}` (`\eqref{eq-I}`). -/
def masterTerm10 {M : Type*} [PseudoMetricSpace M] (n : ℕ) (p : M) (R₀ α μ : ℝ) (q : M) : ℝ :=
  2 * cutoffOpConst n α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α))
theorem masterTerm10_def {M : Type*} [PseudoMetricSpace M] (n : ℕ) (p : M) (R₀ α μ : ℝ) :
    masterTerm10 n p R₀ α μ = fun q ↦
      2 * cutoffOpConst n α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by rfl
@[simp, grind =] theorem masterTerm10_apply {M : Type*} [PseudoMetricSpace M] (n : ℕ) (p : M)
    (R₀ α μ : ℝ) (q : M) : masterTerm10 n p R₀ α μ q =
      2 * cutoffOpConst n α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by rfl

end MasterCoefficientsAndTerms

/-! ### 4. Master differential inequality (Lemma 3.2, `\label{lem:master}`) -/

section MasterInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_congr_nhds' {f₁ f₂ : M → ℝ} {q : M} (heq : f₁ =ᶠ[𝓝 q] f₂) :
    mgradient I f₁ q = mgradient I f₂ q :=
  ext_inner_right ℝ fun X ↦ by rw [inner_mgradient, inner_mgradient, heq.mvfderiv_eq]

private lemma mgradient_add_at' {f₁ f₂ : M → ℝ} {q : M}
    (hf₁ : MDifferentiableAt I 𝓘(ℝ) f₁ q) (hf₂ : MDifferentiableAt I 𝓘(ℝ) f₂ q) :
    mgradient I (f₁ + f₂) q = mgradient I f₁ q + mgradient I f₂ q := by
  symm; rw [eq_mgradient_iff]; intro X
  rw [inner_add_left, inner_mgradient, inner_mgradient, mvfderiv_add hf₁ hf₂, add_apply]

/-- First-order optimality identity `\eqref{eq-gradz-general}` (Lemma 3.2, part 1). -/
theorem mgradient_gradNormSq_at_maximizer {u : M → ℝ} {q : M} (hu2 : ContMDiffAt I 𝓘(ℝ) 2 u q)
    (hz1 : MDifferentiableAt I 𝓘(ℝ) (gradNormSq I u) q)
    {T F : ℝ → ℝ} (hT_pos : 0 < T (u q)) (hT_diff : DifferentiableAt ℝ T (u q))
    (hF_pos : 0 < F (gradNormSq I u q)) (hF'_pos : 0 < deriv F (gradNormSq I u q))
    (hF_diff : DifferentiableAt ℝ F (gradNormSq I u q))
    {φLoc : M → ℝ} (hφ_pos : 0 < φLoc q) (hφ_md : MDifferentiableAt I 𝓘(ℝ) φLoc q)
    (hgrad_log : mgradient I (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q = 0) :
    mgradient I (gradNormSq I u) q =
      -(F (gradNormSq I u q) / deriv F (gradNormSq I u q)) •
        ((deriv T (u q) / T (u q)) • mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hu_md : MDifferentiableAt I 𝓘(ℝ) u q := hu2.mdifferentiableAt (by norm_num)
  have hTu_md : MDifferentiableAt I 𝓘(ℝ) (T ∘ u) q := hT_diff.mdifferentiableAt.comp q hu_md
  have hFz_md : MDifferentiableAt I 𝓘(ℝ) (F ∘ gradNormSq I u) q :=
    hF_diff.mdifferentiableAt.comp q hz1
  let g₁ : M → ℝ := fun x ↦ Real.log ((T ∘ u) x)
  let g₂ : M → ℝ := fun x ↦ Real.log ((F ∘ gradNormSq I u) x)
  let g₃ : M → ℝ := fun x ↦ Real.log (φLoc x)
  have hg₁_md : MDifferentiableAt I 𝓘(ℝ) g₁ q :=
    ((Real.contDiffAt_log.mpr hT_pos.ne').differentiableAt one_ne_zero).mdifferentiableAt.comp q
      hTu_md
  have hg₂_md : MDifferentiableAt I 𝓘(ℝ) g₂ q :=
    ((Real.contDiffAt_log.mpr hF_pos.ne').differentiableAt one_ne_zero).mdifferentiableAt.comp q
      hFz_md
  have hg₃_md : MDifferentiableAt I 𝓘(ℝ) g₃ q :=
    ((Real.contDiffAt_log.mpr hφ_pos.ne').differentiableAt one_ne_zero).mdifferentiableAt.comp q
      hφ_md
  have hlog_ev : (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) =ᶠ[𝓝 q]
      g₁ + g₂ + g₃ := by
    filter_upwards [hTu_md.continuousAt.eventually (Ioi_mem_nhds hT_pos),
      hFz_md.continuousAt.eventually (Ioi_mem_nhds hF_pos),
      hφ_md.continuousAt.eventually (Ioi_mem_nhds hφ_pos)] with x hTx hFx hφx
    dsimp only [Function.comp_apply] at hTx hFx
    simp only [Pi.add_apply, g₁, g₂, g₃, Function.comp_apply]
    rw [Real.log_mul (mul_pos hTx hFx).ne' hφx.ne', Real.log_mul hTx.ne' hFx.ne']
  have hsum0 : mgradient I g₁ q + mgradient I g₂ q + mgradient I g₃ q = 0 := by
    rw [← mgradient_add_at' hg₁_md hg₂_md, ← mgradient_add_at' (hg₁_md.add hg₂_md) hg₃_md,
      ← mgradient_congr_nhds' hlog_ev, hgrad_log]
  have hg₁_eq : mgradient I g₁ q = (deriv T (u q) / T (u q)) • mgradient I u q := by
    rw [show g₁ = fun x ↦ Real.log ((T ∘ u) x) from rfl, mgradient_log hTu_md,
      mgradient_comp_hasDerivAt hT_diff.hasDerivAt hu_md, smul_smul, inv_mul_eq_div,
      Function.comp_apply]
  have hg₂_eq : mgradient I g₂ q =
      (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) • mgradient I (gradNormSq I u) q := by
    rw [show g₂ = fun x ↦ Real.log ((F ∘ gradNormSq I u) x) from rfl, mgradient_log hFz_md,
      mgradient_comp_hasDerivAt hF_diff.hasDerivAt hz1, smul_smul, inv_mul_eq_div,
      Function.comp_apply]
  rw [hg₁_eq, hg₂_eq, mgradient_log hφ_md, add_right_comm] at hsum0
  have heq_neg := eq_neg_of_add_eq_zero_right hsum0
  calc
    mgradient I (gradNormSq I u) q = (F (gradNormSq I u q) / deriv F (gradNormSq I u q)) •
        ((deriv F (gradNormSq I u q) / F (gradNormSq I u q)) • mgradient I (gradNormSq I u) q) := by
      rw [smul_smul, ← mul_div_mul_comm, mul_comm (F _), div_self (mul_ne_zero hF'_pos.ne'
        hF_pos.ne'), one_smul]
    _ = -(F (gradNormSq I u q) / deriv F (gradNormSq I u q)) •
          ((deriv T (u q) / T (u q)) • mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q) := by
      rw [heq_neg, smul_neg, neg_smul]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma contMDiffAt_gradNormSq_two {u : M → ℝ} {q : M} (hu3 : ContMDiffAt I 𝓘(ℝ) 3 u q) :
    ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) q :=
  contMDiffAt_gradNormSq (k := 2) (by
    have h3 : (((2 : ℕ∞) : ℕ∞ω) + 1) = 3 := by norm_num
    rwa [h3])

private lemma principalOp_log_comp_eq (u : M → ℝ) {ψ : ℝ → ℝ} {v : M → ℝ} {q : M}
    (hψ_pos : 0 < ψ (v q)) (hψ_c2 : ContDiffAt ℝ 2 ψ (v q)) (hv_c2 : ContMDiffAt I 𝓘(ℝ) 2 v q) :
    principalOp I u (fun x ↦ Real.log (ψ (v x))) q =
      (deriv ψ (v q) / ψ (v q)) * principalOp I u v q +
        (deriv (deriv ψ) (v q) / ψ (v q) - (deriv ψ (v q) / ψ (v q)) ^ 2) *
          principalForm I u q (mgradient I v q) (mgradient I v q) := by
  have hψv_c2 : ContMDiffAt I 𝓘(ℝ) 2 (ψ ∘ v) q := hψ_c2.comp_contMDiffAt hv_c2
  have hgrad_ψv : mgradient I (ψ ∘ v) q = deriv ψ (v q) • mgradient I v q :=
    mgradient_comp_hasDerivAt (hψ_c2.differentiableAt (by norm_num)).hasDerivAt
      (hv_c2.mdifferentiableAt (by norm_num))
  have hpform_smul : principalForm I u q (mgradient I (ψ ∘ v) q) (mgradient I (ψ ∘ v) q) =
      deriv ψ (v q) ^ 2 * principalForm I u q (mgradient I v q) (mgradient I v q) := by
    rw [hgrad_ψv, principalForm_def, principalForm_def, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]; ring
  change principalOp I u (fun x ↦ Real.log ((ψ ∘ v) x)) q = _
  rw [principalOp_log u hψv_c2 hψ_pos, principalOp_comp u hψ_c2 hv_c2, hpform_smul]
  dsimp only [Function.comp_apply]; field_simp [hψ_pos.ne']; ring

variable [I.Boundaryless]

/-- Master differential inequality `\eqref{eq:master}` (Lemma 3.2, part 2). -/
theorem master_inequality (hn : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsOpen Ω)
    {u : M → ℝ} {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M)) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    (hsol : ∀ y ∈ nonvanishingGradSet I u Ω,
      principalOp I u u y = areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y)))
    {p q : M} {R₀ α μ κ : ℝ} (hq : q ∈ nonvanishingGradSet I u Ω)
    (hric : -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u q) ≤
      (leviCivitaConnection I M).ricciTensor q (mgradient I u q) (mgradient I u q))
    {T F : ℝ → ℝ} (hT_pos : 0 < T (u q)) (hT_c2 : ContDiffAt ℝ 2 T (u q))
    (hF_pos : 0 < F (gradNormSq I u q)) (hF'_pos : 0 < deriv F (gradNormSq I u q))
    (hF_c2 : ContDiffAt ℝ 2 F (gradNormSq I u q))
    {φLoc : M → ℝ} (hφ_pos : 0 < φLoc q) (hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 φLoc q)
    (hgrad_log : mgradient I (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q = 0)
    (hop_log : principalOp I u (fun x ↦ Real.log (T (u x) * F (gradNormSq I u x) * φLoc x)) q ≤ 0)
    (hφ_op : -masterTerm10 (Module.finrank ℝ E) p R₀ α μ q ≤
      principalOp I u (fun x ↦ Real.log (φLoc x)) q) :
    masterTerm1 I u f F q + masterTerm2 I u f F q + masterTerm3 I u f F q +
      masterTerm4 I u f T q + masterTerm5 I u T q + masterTerm6 I u F q + masterTerm7 I u F q ≤
      masterTerm8 I u f φLoc q + masterTerm9 I u F κ q +
        masterTerm10 (Module.finrank ℝ E) p R₀ α μ q := by
  have hu_c3 : ContMDiffAt I 𝓘(ℝ) 3 u q :=
    (hu3 q hq).contMDiffAt ((isOpen_nonvanishingGradSet hΩ hu1).mem_nhds hq)
  have hu_c2 : ContMDiffAt I 𝓘(ℝ) 2 u q := hu_c3.of_le (by norm_num)
  have hz_c2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) q := contMDiffAt_gradNormSq_two hu_c3
  have hgrad_z := mgradient_gradNormSq_at_maximizer hu_c2 (hz_c2.mdifferentiableAt (by norm_num))
    hT_pos (hT_c2.differentiableAt (by norm_num)) hF_pos hF'_pos
    (hF_c2.differentiableAt (by norm_num)) hφ_pos (hφ_c2.mdifferentiableAt (by norm_num)) hgrad_log
  let Tu : M → ℝ := fun x ↦ T (u x)
  let Fz : M → ℝ := fun x ↦ F (gradNormSq I u x)
  let ΨLoc : M → ℝ := fun x ↦ Tu x * Fz x * φLoc x
  let g₁ : M → ℝ := fun x ↦ Real.log (Tu x)
  let g₂ : M → ℝ := fun x ↦ Real.log (Fz x)
  let g₃ : M → ℝ := fun x ↦ Real.log (φLoc x)
  have hTu_c2 : ContMDiffAt I 𝓘(ℝ) 2 Tu q := hT_c2.comp_contMDiffAt hu_c2
  have hFz_c2 : ContMDiffAt I 𝓘(ℝ) 2 Fz q := hF_c2.comp_contMDiffAt hz_c2
  have hg₁_c2 : ContMDiffAt I 𝓘(ℝ) 2 g₁ q :=
    (Real.contDiffAt_log.mpr hT_pos.ne').comp_contMDiffAt (f := Tu) hTu_c2
  have hg₂_c2 : ContMDiffAt I 𝓘(ℝ) 2 g₂ q :=
    (Real.contDiffAt_log.mpr hF_pos.ne').comp_contMDiffAt (f := Fz) hFz_c2
  have hg₃_c2 : ContMDiffAt I 𝓘(ℝ) 2 g₃ q :=
    (Real.contDiffAt_log.mpr hφ_pos.ne').comp_contMDiffAt (f := φLoc) hφ_c2
  have hlog_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ Real.log (ΨLoc x)) q :=
    (Real.contDiffAt_log.mpr (mul_pos (mul_pos hT_pos hF_pos) hφ_pos).ne').comp_contMDiffAt
      (f := ΨLoc) ((hTu_c2.mul hFz_c2).mul hφ_c2)
  have hlog_ev : (fun x ↦ Real.log (ΨLoc x)) =ᶠ[𝓝 q] g₁ + g₂ + g₃ := by
    filter_upwards [hTu_c2.continuousAt.eventually (Ioi_mem_nhds hT_pos),
      hFz_c2.continuousAt.eventually (Ioi_mem_nhds hF_pos),
      hφ_c2.continuousAt.eventually (Ioi_mem_nhds hφ_pos)] with x hTx hFx hφx
    simp only [Pi.add_apply, ΨLoc, g₁, g₂, g₃]
    rw [Real.log_mul (mul_pos hTx hFx).ne' hφx.ne', Real.log_mul hTx.ne' hFx.ne']
  have hop_sum : principalOp I u g₁ q + principalOp I u g₂ q + principalOp I u g₃ q ≤ 0 := by
    rwa [principalOp_congr_nhds u hlog_c2 hlog_ev, principalOp_add u (hg₁_c2.add hg₂_c2) hg₃_c2,
      principalOp_add u hg₁_c2 hg₂_c2] at hop_log
  let zq := gradNormSq I u q
  let Wq := areaFactor I u q
  let fq := f (TotalSpace.mk' E q (mgradient I u q))
  have hg₁_op : principalOp I u g₁ q =
      (deriv T (u q) / T (u q)) * (Wq * fq) + masterTerm5 I u T q := by
    rw [principalOp_log_comp_eq u hT_pos hT_c2 hu_c2, hsol q hq, principalForm_mgradient_self,
      masterTerm5_apply]
  have hg₂_op : principalOp I u g₂ q =
      (deriv F zq / F zq) * principalOp I u (gradNormSq I u) q +
        (deriv (deriv F) zq / F zq - (deriv F zq / F zq) ^ 2) *
          (‖mgradient I (gradNormSq I u) q‖ ^ 2 -
            inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 / Wq ^ 2) := by
    rw [principalOp_log_comp_eq u hF_pos hF_c2 hz_c2, principalForm_def,
      real_inner_self_eq_norm_sq, real_inner_comm (mgradient I u q), ← sq]
  have hmul_boch := mul_le_mul_of_nonneg_left
    (principalOp_gradNormSq_ge_of_meanCurvature hn hf hΩ hu1 hu3 hsol hq hric)
    (div_pos hF'_pos hF_pos).le
  have hinner_uz : (deriv F zq / F zq) * inner ℝ (mgradient I u q) (mgradient I (gradNormSq I u) q)
      = -(deriv T (u q) / T (u q)) * zq -
        inner ℝ (mgradient I u q) ((φLoc q)⁻¹ • mgradient I φLoc q) := by
    rw [hgrad_z, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← gradNormSq_def]
    dsimp only [zq]; field_simp [hF_pos.ne', hF'_pos.ne']; ring
  have hW_ne : Wq ≠ 0 := areaFactor_ne_zero u q
  have hW2_eq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hW4_eq : Wq ^ 4 = (1 + zq) ^ 2 := by rw [show Wq ^ 4 = (Wq ^ 2) ^ 2 by ring, hW2_eq]
  have hW4_split : Wq ^ 4 = (1 + zq) * Wq ^ 2 := by
    rw [show Wq ^ 4 = Wq ^ 2 * Wq ^ 2 by ring, ← hW2_eq, mul_comm]
  have hf_undiff : (deriv T (u q) / T (u q)) * (Wq * fq) +
      (deriv F zq / F zq) * ((fq / Wq) * inner ℝ (mgradient I u q) (mgradient I (gradNormSq I u) q))
      = masterTerm4 I u f T q - masterTerm8 I u f φLoc q := by
    rw [show (deriv F zq / F zq) *
          ((fq / Wq) * inner ℝ (mgradient I u q) (mgradient I (gradNormSq I u) q)) =
        (fq / Wq) * ((deriv F zq / F zq) *
          inner ℝ (mgradient I u q) (mgradient I (gradNormSq I u) q)) by ring,
      hinner_uz, masterTerm4_apply, masterTerm8_apply]
    have hW_sub : Wq - zq / Wq = 1 / Wq := by
      rw [eq_div_iff hW_ne, sub_mul, div_mul_cancel₀ _ hW_ne, ← sq, hW2_eq]; ring
    linear_combination (deriv T (u q) / T (u q)) * fq * hW_sub
  have h1z_ne : 1 + zq ≠ 0 := by linarith [gradNormSq_nonneg (I := I) u q]
  have hW2_ne : Wq ^ 2 ≠ 0 := pow_ne_zero 2 hW_ne
  have hP_id : (deriv (deriv F) zq / F zq - (deriv F zq / F zq) ^ 2) *
        ‖mgradient I (gradNormSq I u) q‖ ^ 2 +
      (deriv F zq / F zq) * ((3 + 2 * zq) / (2 * Wq ^ 4) * ‖mgradient I (gradNormSq I u) q‖ ^ 2) =
      masterTerm6 I u F q := by
    rw [hW4_eq, masterTerm6_apply, masterCoeffP_apply]; ring
  have hQ_id : -((deriv (deriv F) zq / F zq - (deriv F zq / F zq) ^ 2) *
          (inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 / Wq ^ 2)) -
        (deriv F zq / F zq) *
          (inner ℝ (mgradient I (gradNormSq I u) q) (mgradient I u q) ^ 2 / Wq ^ 4) =
      masterTerm7 I u F q := by
    rw [hW4_split, masterTerm7_apply, masterCoeffQ_apply]
    dsimp only [zq, Wq] at h1z_ne hW2_ne ⊢; field_simp [h1z_ne, hW2_ne]; ring
  have halg : masterTerm1 I u f F q + masterTerm2 I u f F q + masterTerm3 I u f F q +
      masterTerm4 I u f T q + masterTerm5 I u T q + masterTerm6 I u F q +
      masterTerm7 I u F q - masterTerm8 I u f φLoc q - masterTerm9 I u F κ q ≤
      principalOp I u g₁ q + principalOp I u g₂ q := by
    rw [hg₁_op, hg₂_op, ← hP_id, ← hQ_id, masterTerm1_apply, masterTerm2_apply, masterTerm3_apply,
      masterTerm9_apply]
    dsimp only [zq, Wq, fq] at hf_undiff ⊢; linarith [hmul_boch, hf_undiff]
  linarith [hop_sum, hφ_op, halg]

section CompleteMasterPackaging

variable [IsRiemannianManifold I M] [CompleteSpace M]

/-- Combined maximum-localization and master-inequality theorem (Lemmas 3.1 + 3.2): produces an
interior maximizer `q ∈ activeGradComponent I u p R₀` and smooth local cutoff `φLoc` satisfying
`Ψ(p) ≤ Ψ(q)`, `φLoc(q) = φ(q) ∈ (0, 1]`, the uniform cutoff gradient bound, the first-order
relation `\eqref{eq-gradz-general}`, and the ten-term master inequality `\eqref{eq:master}`. -/
theorem exists_maximizer_satisfying_master_inequality (hn : 1 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R₀ R α μ κ : ℝ}
    (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (hα : 0 < α) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ Metric.ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball p R)))
    (hsol : ∀ y ∈ nonvanishingGradSet I u (Metric.ball p R),
      principalOp I u u y = areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y)))
    (hzp : 0 < gradNormSq I u p) {T F : ℝ → ℝ}
    (hT_cont : ContinuousOn T (u '' Metric.closedBall p R₀))
    (hT_pos : ∀ x ∈ Metric.closedBall p R₀, 0 < T (u x))
    (hT_c2 : ∀ y ∈ activeGradComponent I u p R₀, ContDiffAt ℝ 2 T (u y))
    (hF_cont : ContinuousOn F (Ici 0)) (hF0 : F 0 = 0)
    (hF_pos : ∀ s > 0, 0 < F s) (hF'_pos : ∀ s > 0, 0 < deriv F s)
    (hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 F s) :
    ∃ (q : M) (φLoc : M → ℝ),
      q ∈ activeGradComponent I u p R₀ ∧
      bernsteinTest I u p R₀ α T F p ≤ bernsteinTest I u p R₀ α T F q ∧
      φLoc q = distanceCutoff p R₀ α q ∧ (0 < φLoc q ∧ φLoc q ≤ 1) ∧
      ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 ≤
        cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) ∧
      mgradient I (gradNormSq I u) q =
        -(F (gradNormSq I u q) / deriv F (gradNormSq I u q)) •
          ((deriv T (u q) / T (u q)) • mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q) ∧
      masterTerm1 I u f F q + masterTerm2 I u f F q + masterTerm3 I u f F q +
        masterTerm4 I u f T q + masterTerm5 I u T q + masterTerm6 I u F q + masterTerm7 I u F q ≤
        masterTerm8 I u f φLoc q + masterTerm9 I u F κ q +
          masterTerm10 (Module.finrank ℝ E) p R₀ α μ q := by
  obtain ⟨q, hq, hmax, -, hΨ_le⟩ := exists_max_activeGradComponent hR₀ hR₀R hα hu1 hzp hT_cont
    hT_pos hF_cont hF0 hF_pos
  obtain ⟨V, φLoc, hV_open, hqV, -, hφ_smooth, hφ_pos, hφ_eq, hgrad_log, hop_log, hL_est,
      hgrad_est⟩ :=
    exists_smoothCutoff_at_maximizer hR₀R.le hα hμ hcomp hu1 hu3 hT_pos hT_c2 hF_pos hF_c2 hq hmax
  have hq_ball0 : q ∈ Metric.ball p R₀ := activeGradComponent_subset_ball u p R₀ hq
  have hq_ballR : q ∈ Metric.ball p R := Metric.ball_subset_ball hR₀R.le hq_ball0
  have hq_pos : 0 < gradNormSq I u q := gradNormSq_pos_of_mem_activeGradComponent hq
  have hq_nvR : q ∈ nonvanishingGradSet I u (Metric.ball p R) :=
    mem_nonvanishingGradSet_iff.mpr ⟨hq_ballR, hq_pos⟩
  have hu_c3 : ContMDiffAt I 𝓘(ℝ) 3 u q :=
    (hu3 q hq_nvR).contMDiffAt ((isOpen_nonvanishingGradSet Metric.isOpen_ball hu1).mem_nhds hq_nvR)
  have hu_c2 : ContMDiffAt I 𝓘(ℝ) 2 u q := hu_c3.of_le (by norm_num)
  have hz_c2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) q := contMDiffAt_gradNormSq_two hu_c3
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 φLoc q :=
    ((hφ_smooth q hqV).contMDiffAt (hV_open.mem_nhds hqV)).of_le (by simp)
  have hq_cb : q ∈ Metric.closedBall p R₀ := Metric.ball_subset_closedBall hq_ball0
  have hnorm_smul : ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 =
      ‖mgradient I φLoc q‖ ^ 2 / φLoc q ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hφ_pos, inv_pow, inv_mul_eq_div]
  have hric_q : -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u q) ≤
      (leviCivitaConnection I M).ricciTensor q (mgradient I u q) (mgradient I u q) := by
    rw [gradNormSq_def]; exact hric q hq_ballR (mgradient I u q)
  have hL_term10 : -masterTerm10 (Module.finrank ℝ E) p R₀ α μ q ≤
      principalOp I u (fun x ↦ Real.log (φLoc x)) q := by
    simpa only [masterTerm10_apply, neg_mul] using hL_est
  exact ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφ_pos, hφ_eq ▸ distanceCutoff_le_one p R₀ hα.le q⟩,
    hnorm_smul.trans_le hgrad_est,
    mgradient_gradNormSq_at_maximizer hu_c2 (hz_c2.mdifferentiableAt (by norm_num))
      (hT_pos q hq_cb) ((hT_c2 q hq).differentiableAt (by norm_num)) (hF_pos _ hq_pos)
      (hF'_pos _ hq_pos) ((hF_c2 _ hq_pos).differentiableAt (by norm_num)) hφ_pos
      (hφ_c2.mdifferentiableAt (by norm_num)) hgrad_log,
    master_inequality hn Metric.isOpen_ball hf hu1 hu3 hsol hq_nvR hric_q (hT_pos q hq_cb)
      (hT_c2 q hq) (hF_pos _ hq_pos) (hF'_pos _ hq_pos) (hF_c2 _ hq_pos) hφ_pos hφ_c2
      hgrad_log hop_log hL_term10⟩

end CompleteMasterPackaging

end MasterInequality

end Papers.arxiv_2610_24745
