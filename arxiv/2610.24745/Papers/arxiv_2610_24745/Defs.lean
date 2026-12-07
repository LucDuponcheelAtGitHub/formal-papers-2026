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

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import PaperLib.Geometry.Riemannian.TangentConnection
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import PaperLib.Geometry.Riemannian.PLaplaceBochner
import PaperLib.Geometry.Riemannian.SplitComparison
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Prescribed Mean Curvature Equations, Distance Comparison, and Principal Operator

Foundational definitions, geometric comparison predicates, Sasaki chain-rule specializations, and
second-order operator calculus for `arXiv:2610.24745v2` (*Interior gradient estimates for mean
curvature equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu), formalized under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian carriers.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- `comparisonCot`, `comparisonCot_zero_left`, `comparisonCot_of_pos`, `comparisonCot_pos`,
  `continuousOn_comparisonCot`, `comparisonCot_le_of_le`, `mul_comparisonCot_le`:
  hyperbolic comparison cotangent `c_μ(s)` and its linear upper bound `s c_μ(s) ≤ 1 + μ s`.
- `DistanceHessianComparison`, `DistanceHessianComparison.mono_radius`:
  distance Hessian comparison on `B_R(p)` with Calabi smooth upper supports at `Cut(p)`.
- `inner_horizontalGradient_parallelCurve`, `inner_verticalGradient_fiberLine`,
  `contMDiffOn_comp_vectorField_slit`, `mvfderiv_comp_vectorField_eq`,
  `contMDiffOn_comp_mgradient_slit`, `mvfderiv_comp_mgradient_eq`:
  horizontal and vertical tangent-bundle gradients and the Sasaki chain rule along vector fields
  and Riemannian gradients.
- `gradNormSq`, `nonvanishingGradSet`, `areaFactor`, `meanCurvatureFlux`, `principalForm`,
  `principalOp`, `IsWeakMeanCurvatureSol`, `divergence_meanCurvatureFlux`,
  `divergence_meanCurvatureFlux_eq_iff`, `isWeakMeanCurvatureSol_of_classical`:
  squared gradient norm `z = ‖∇u‖²`, graph area factor `W = √(1 + z)`, mean curvature flux
  `∇u / W`, principal form `ℒ^{ij}`, principal operator `ℒ`, divergence-to-nondivergence identity,
  and classical-to-weak solution implication.
- `principalForm_self_ge`, `principalForm_self_le`, `sum_principalForm_orthonormalBasis`,
  `sum_principalForm_orthonormalBasis_le`, `principalOp_nonpos_of_isLocalMax`, `principalOp_mul`,
  `principalOp_comp`, `principalOp_log`:
  ellipticity bounds, trace formula, pointwise maximum principle test, and Leibniz/chain rules for
  `principalOp`.
- `oscillationOn`, `eoscillationOn`, `cutoffScale`, `geomAnalyticScale`:
  real and extended-nonnegative oscillation on balls and geometric-analytic scale parameters
  `K(R, μ)` and `Λ(R, μ, κ, σ_h)`.

## Source correspondence

- `mean_curvature_equation.tex` (`arXiv:2610.24745v2`):
  - `\eqref{eq-comp1}`: `comparisonCot`, `comparisonCot_zero_left`, `comparisonCot_of_pos`,
    `mul_comparisonCot_le`.
  - Definition 1.1 (`\label{def-compare}`, `\eqref{eq-comp2}`, `\eqref{eq-supp}`,
    `\eqref{eq-comp3}`): `DistanceHessianComparison`, `DistanceHessianComparison.mono_radius`.
  - Definition 1.3 (`\label{def-f-deriv}`) and Lemma 2.1 (`\label{lem:chain}`):
    `inner_horizontalGradient_parallelCurve`, `inner_verticalGradient_fiberLine`,
    `contMDiffOn_comp_vectorField_slit`, `mvfderiv_comp_vectorField_eq`,
    `contMDiffOn_comp_mgradient_slit`, `mvfderiv_comp_mgradient_eq`.
  - `\eqref{p1}`, `\eqref{def-W}`, `\eqref{graph-H}`, `\eqref{p1-nondiv}`, `\eqref{def-L}`:
    `gradNormSq`, `nonvanishingGradSet`, `areaFactor`, `meanCurvatureFlux`, `principalForm`,
    `principalOp`, `principalOp_eq_sum_orthonormalBasis`, `divergence_meanCurvatureFlux`,
    `divergence_meanCurvatureFlux_eq_iff`, `IsWeakMeanCurvatureSol`,
    `isWeakMeanCurvatureSol_of_classical`.
  - Lemma 2.2 (`\label{lem:ellipticity}`) and `\eqref{eq-L}`: `principalForm_self_ge`,
    `principalForm_self_le`, `sum_principalForm_orthonormalBasis`,
    `sum_principalForm_orthonormalBasis_le`, `principalOp_nonpos_of_isLocalMax`,
    `principalOp_mul`, `principalOp_comp`, `principalOp_log`.
  - `\eqref{eq-scales}`: `oscillationOn`, `eoscillationOn`, `cutoffScale`, `geomAnalyticScale`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Hyperbolic comparison cotangent `c_μ(s)` (`\eqref{eq-comp1}`) -/

section ComparisonCotangent

/-- Comparison cotangent function `c_μ(s)` associated with sectional curvature lower bound `-μ²`,
equal to `μ coth(μ s)` for `μ > 0` and `s⁻¹` for `μ = 0`. -/
def comparisonCot (μ s : ℝ) : ℝ :=
  TauCeti.curvatureCotangent (-(μ ^ 2)) s

theorem comparisonCot_def (μ s : ℝ) :
    comparisonCot μ s = TauCeti.curvatureCotangent (-(μ ^ 2)) s := by
  rfl

@[simp, grind =]
theorem comparisonCot_zero_left (s : ℝ) : comparisonCot 0 s = s⁻¹ := by
  rw [comparisonCot_def]
  simp [TauCeti.curvatureCotangent_zero_left]

theorem comparisonCot_zero_left_eq_one_div (s : ℝ) : comparisonCot 0 s = 1 / s := by
  rw [comparisonCot_zero_left, one_div]

@[simp, grind =]
theorem comparisonCot_zero_right (μ : ℝ) : comparisonCot μ 0 = 0 := by
  rw [comparisonCot_def, TauCeti.curvatureCotangent_zero_right]

/-- Explicit hyperbolic cotangent expression `c_μ(s) = μ (cosh(μ s) / sinh(μ s))` for `0 < μ`. -/
theorem comparisonCot_of_pos {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    comparisonCot μ s = μ * (Real.cosh (μ * s) / Real.sinh (μ * s)) := by
  have hneg : -(μ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hμ)
  rw [comparisonCot_def, TauCeti.curvatureCotangent_of_neg hneg s, neg_neg, Real.sqrt_sq hμ.le]

/-- Strict positivity `0 < c_μ(s)` for every `μ : ℝ` and positive radius `0 < s`. -/
theorem comparisonCot_pos {μ s : ℝ} (hs : 0 < s) : 0 < comparisonCot μ s := by
  rw [comparisonCot_def]
  exact TauCeti.curvatureCotangent_pos hs fun hpos ↦
    absurd hpos (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg μ)))

/-- Differentiability and derivative ODE `c_μ'(s) = -c_μ(s)² + μ²` on `(0, ∞)`. -/
theorem hasDerivAt_comparisonCot {μ s : ℝ} (hs : 0 < s) :
    HasDerivAt (comparisonCot μ) (-(comparisonCot μ s ^ 2) + μ ^ 2) s := by
  have hd := TauCeti.hasDerivAt_curvatureCotangent_of_pos (κ := -(μ ^ 2)) hs fun hpos ↦
    absurd hpos (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg μ)))
  refine hd.congr_deriv ?_
  rw [comparisonCot_def]; ring

/-- Pointwise continuity of `s ↦ c_μ(s)` at every `s > 0`. -/
theorem continuousAt_comparisonCot {μ s : ℝ} (hs : 0 < s) : ContinuousAt (comparisonCot μ) s :=
  (hasDerivAt_comparisonCot hs).continuousAt

/-- Continuity of `s ↦ c_μ(s)` on `(0, ∞)`. -/
theorem continuousOn_comparisonCot (μ : ℝ) : ContinuousOn (comparisonCot μ) (Ioi 0) :=
  fun _ hs ↦ (continuousAt_comparisonCot hs).continuousWithinAt

/-- Antitonicity `c_μ(s₂) ≤ c_μ(s₁)` for `0 < s₁ ≤ s₂`. -/
theorem comparisonCot_le_of_le {μ s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    comparisonCot μ s₂ ≤ comparisonCot μ s₁ := by
  rw [comparisonCot_def, comparisonCot_def]
  exact TauCeti.curvatureCotangent_le_of_le hs₁ hle
    (TauCeti.InRadialComparisonDomain.of_nonpos (neg_nonpos.mpr (sq_nonneg μ))
      (hs₁.trans_le hle))

/-- Lower bound `μ ≤ c_μ(s)` for `0 ≤ μ` and `0 < s`. -/
theorem le_comparisonCot {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) : μ ≤ comparisonCot μ s := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [inv_nonneg.mpr hs.le]
  · have hneg : -(μ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hμ_pos)
    have hlt := TauCeti.sqrt_abs_lt_curvatureCotangent hneg hs
    rw [abs_neg, abs_of_nonneg (sq_nonneg μ), Real.sqrt_sq hμ, ← comparisonCot_def] at hlt
    exact hlt.le

/-- Linear comparison bound `s c_μ(s) ≤ 1 + μ s` for `0 ≤ μ` and `0 < s`. -/
theorem mul_comparisonCot_le {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) :
    s * comparisonCot μ s ≤ 1 + μ * s := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [mul_inv_cancel₀ hs.ne']
  · have hneg : -(μ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hμ_pos)
    have hle := TauCeti.curvatureCotangent_le_inv_add_sqrt_abs hneg hs
    rw [abs_neg, abs_of_nonneg (sq_nonneg μ), Real.sqrt_sq hμ, ← comparisonCot_def] at hle
    calc
      s * comparisonCot μ s ≤ s * (1 / s + μ) := mul_le_mul_of_nonneg_left hle hs.le
      _ = 1 + μ * s := by rw [mul_add, mul_one_div_cancel hs.ne', mul_comm s μ]

end ComparisonCotangent

/-! ### 2. Distance Hessian comparison with smooth upper supports (`\label{def-compare}`) -/

section DistanceHessianComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Distance Hessian comparison on the geodesic ball `B_R(p)` with parameter `μ`:
(i) outside `{p} ∪ Cut(p)` in `B_R(p)`, `Hess r ≤ c_μ(r) (g - dr ⊗ dr)` as quadratic forms; and
(ii) at every cut point `q ∈ B_R(p) ∩ Cut(p)` and for all sufficiently small `ε > 0`, there exists
a smooth upper support function `rSupp` on an open neighborhood `U ⊆ B_R(p)` of `q` touching
`dist p` from above at `q` and satisfying
`Hess rSupp(q) ≤ (c_μ(r(q)) + ε) (g - drSupp ⊗ drSupp) + ε g`. -/
def DistanceHessianComparison (p : M) (R μ : ℝ) : Prop :=
  (∀ x ∈ Metric.ball p R \ ({p} ∪ cutLocus I M p), ∀ X : TangentSpace I x,
    hessian I (dist p) x X X ≤
      comparisonCot μ (dist p x) * (‖X‖ ^ 2 - inner ℝ (mgradient I (dist p) x) X ^ 2)) ∧
  (∀ q ∈ Metric.ball p R ∩ cutLocus I M p, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ (U : Set M) (rSupp : M → ℝ),
      IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball p R ∧ ContMDiffOn I 𝓘(ℝ) ∞ rSupp U ∧
      (∀ x ∈ U, dist p x ≤ rSupp x) ∧ rSupp q = dist p q ∧
      ∀ X : TangentSpace I q,
        hessian I rSupp q X X ≤
          (comparisonCot μ (dist p q) + ε) *
            (‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2) +
            ε * ‖X‖ ^ 2)

theorem distanceHessianComparison_def (p : M) (R μ : ℝ) :
    DistanceHessianComparison I p R μ =
      ((∀ x ∈ Metric.ball p R \ ({p} ∪ cutLocus I M p), ∀ X : TangentSpace I x,
        hessian I (dist p) x X X ≤
          comparisonCot μ (dist p x) * (‖X‖ ^ 2 - inner ℝ (mgradient I (dist p) x) X ^ 2)) ∧
      (∀ q ∈ Metric.ball p R ∩ cutLocus I M p, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∃ (U : Set M) (rSupp : M → ℝ),
          IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball p R ∧ ContMDiffOn I 𝓘(ℝ) ∞ rSupp U ∧
          (∀ x ∈ U, dist p x ≤ rSupp x) ∧ rSupp q = dist p q ∧
          ∀ X : TangentSpace I q,
            hessian I rSupp q X X ≤
              (comparisonCot μ (dist p q) + ε) *
                (‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2) + ε * ‖X‖ ^ 2)) := by
  rfl

variable {I}

@[simp, grind =]
theorem distanceHessianComparison_iff {p : M} {R μ : ℝ} :
    DistanceHessianComparison I p R μ ↔
      (∀ x ∈ Metric.ball p R \ ({p} ∪ cutLocus I M p), ∀ X : TangentSpace I x,
        hessian I (dist p) x X X ≤
          comparisonCot μ (dist p x) * (‖X‖ ^ 2 - inner ℝ (mgradient I (dist p) x) X ^ 2)) ∧
      (∀ q ∈ Metric.ball p R ∩ cutLocus I M p, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∃ (U : Set M) (rSupp : M → ℝ),
          IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball p R ∧ ContMDiffOn I 𝓘(ℝ) ∞ rSupp U ∧
          (∀ x ∈ U, dist p x ≤ rSupp x) ∧ rSupp q = dist p q ∧
          ∀ X : TangentSpace I q,
            hessian I rSupp q X X ≤
              (comparisonCot μ (dist p q) + ε) *
                (‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2) + ε * ‖X‖ ^ 2) := by
  rfl

/-- Smooth-locus projection of `DistanceHessianComparison`. -/
theorem DistanceHessianComparison.hessian_dist_le {p : M} {R μ : ℝ}
    (h : DistanceHessianComparison I p R μ) {x : M}
    (hx : x ∈ Metric.ball p R \ ({p} ∪ cutLocus I M p)) (X : TangentSpace I x) :
    hessian I (dist p) x X X ≤
      comparisonCot μ (dist p x) * (‖X‖ ^ 2 - inner ℝ (mgradient I (dist p) x) X ^ 2) :=
  (distanceHessianComparison_iff.mp h).1 x hx X

/-- Cut-locus smooth upper-support projection of `DistanceHessianComparison`. -/
theorem DistanceHessianComparison.exists_upperSupport {p : M} {R μ : ℝ}
    (h : DistanceHessianComparison I p R μ) {q : M}
    (hq : q ∈ Metric.ball p R ∩ cutLocus I M p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (U : Set M) (rSupp : M → ℝ),
      IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball p R ∧ ContMDiffOn I 𝓘(ℝ) ∞ rSupp U ∧
      (∀ x ∈ U, dist p x ≤ rSupp x) ∧ rSupp q = dist p q ∧
      ∀ X : TangentSpace I q,
        hessian I rSupp q X X ≤
          (comparisonCot μ (dist p q) + ε) *
            (‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2) + ε * ‖X‖ ^ 2 :=
  (distanceHessianComparison_iff.mp h).2 q hq

/-- Downward radius monotonicity: if `dist p` satisfies the distance Hessian comparison on
`B_R(p)` and `R₀ ≤ R`, then it satisfies the same comparison on `B_{R₀}(p)`. -/
theorem DistanceHessianComparison.mono_radius {p : M} {R₀ R μ : ℝ} (hR : R₀ ≤ R)
    (h : DistanceHessianComparison I p R μ) :
    DistanceHessianComparison I p R₀ μ := by
  rw [distanceHessianComparison_iff] at h ⊢
  refine ⟨fun x hx X ↦ h.1 x ⟨Metric.ball_subset_ball hR hx.1, hx.2⟩ X, fun q hq ↦ ?_⟩
  filter_upwards [h.2 q ⟨Metric.ball_subset_ball hR hq.1, hq.2⟩] with ε hε
  rcases hε with ⟨U, rSupp, hU_open, hqU, _, hr_smooth, hr_ge, hr_eq, hr_hess⟩
  exact ⟨U ∩ Metric.ball p R₀, rSupp, hU_open.inter Metric.isOpen_ball, ⟨hqU, hq.1⟩,
    inter_subset_right, hr_smooth.mono inter_subset_left, fun x hx ↦ hr_ge x hx.1, hr_eq,
    hr_hess⟩

/-- For nonpositive radius `R ≤ 0`, `DistanceHessianComparison` holds vacuously because
`Metric.ball p R = ∅`. -/
theorem DistanceHessianComparison.of_nonpos_radius (p : M) {R : ℝ} (hR : R ≤ 0) (μ : ℝ) :
    DistanceHessianComparison I p R μ := by
  rw [distanceHessianComparison_iff, Metric.ball_eq_empty.mpr hR]
  simp

end DistanceHessianComparison

/-! ### 3. Horizontal/vertical gradients and Sasaki chain rule (`\label{def-f-deriv}`,
`\label{lem:chain}`) -/

section SasakiDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Regularity of composition with a `C¹` vector field on the slit tangent bundle: if
`f ∈ C¹(TM \ 0_M)` and `Y ∈ C¹(U)`, then `y ↦ f(y, Y(y))` is `C¹` on `{y ∈ U | Y y ≠ 0}`. -/
theorem contMDiffOn_comp_vectorField_slit {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (Y y))) {y ∈ U | Y y ≠ 0} :=
  Manifold.contMDiffOn_comp_section_slitTangent hf hY

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fibre-line directional-derivative characterization of `verticalGradient` for
`f ∈ C¹(TM \ 0_M)` at `(x, ξ) ∈ TM \ 0_M`:
`⟪∇^v f(x, ξ), Y⟫ = (d/dt)|_{t=0} f(x, ξ + t • Y)`. -/
theorem inner_verticalGradient_fiberLine {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {x : M} {ξ : TangentSpace I x} (hξ : ξ ≠ 0) (Y : TangentSpace I x) :
    inner ℝ (verticalGradient I f x ξ) Y =
      deriv (fun t : ℝ ↦ f (TotalSpace.mk' E x (ξ + t • Y))) 0 :=
  Manifold.inner_verticalGradient
    (Manifold.mdifferentiableAt_of_contMDiffOn_slitTangentBundle hf hξ) Y

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Regularity of `y ↦ f(y, ∇u(y))` on `{y ∈ U | ∇u(y) ≠ 0}` when `f ∈ C¹(TM \ 0_M)` and
`u ∈ C²(U)` on an open subset `U ⊆ M`. -/
theorem contMDiffOn_comp_mgradient_slit {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y)))
      {y ∈ U | mgradient I u y ≠ 0} :=
  Manifold.contMDiffOn_comp_mgradient_slitTangent hf hU hu

/-- Parallel-curve directional-derivative characterization of `horizontalGradient` for
`f ∈ C¹(TM \ 0_M)` at `(x, ξ) ∈ TM \ 0_M`:
`⟪∇^h f(x, ξ), X⟫ = (d/dt)|_{t=0} f(γ(t), V(t))` along any differentiable curve `γ` with
`γ(0) = x`, `γ'(0) = X`, and Levi-Civita parallel vector field `V` with `V(0) = ξ`. -/
theorem inner_horizontalGradient_parallelCurve {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)} {x : M} {ξ X : TangentSpace I x}
    (hξ : ξ ≠ 0) (hγ0 : γ 0 = x) (hV0 : V 0 = ξ)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0)
    (hγ' : curveVelocity I γ 0 = X)
    (hpar : alongCurve (leviCivitaConnection I M) γ V 0 = 0) :
    inner ℝ (horizontalGradient I f x ξ) X =
      deriv (fun t : ℝ ↦ f (TotalSpace.mk' E (γ t) (V t))) 0 :=
  Manifold.inner_horizontalGradient_eq_deriv_parallelCurve
    (Manifold.mdifferentiableAt_of_contMDiffOn_slitTangentBundle hf hξ) hγ0 hV0 hV hγ' hpar

variable [I.Boundaryless]

/-- Sasaki chain rule for `y ↦ f(y, Y(y))` along a `C¹` vector field `Y` on an open set `U`:
`X[f(·, Y)] = ⟪∇^h f(x, Y(x)), X⟫ + ⟪∇^v f(x, Y(x)), ∇_X Y⟫` whenever `x ∈ U` and `Y(x) ≠ 0`. -/
theorem mvfderiv_comp_vectorField_eq {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U)
    {x : M} (hx : x ∈ U) (hYx : Y x ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (Y y))) x X =
      inner ℝ (horizontalGradient I f x (Y x)) X +
        inner ℝ (verticalGradient I f x (Y x)) (leviCivitaConnection I M Y x X) :=
  Manifold.mvfderiv_comp_section_eq_horizontalGradient_add_verticalGradient hf hU hY hx hYx X

/-- Sasaki chain rule for `y ↦ f(y, ∇u(y))`:
`X[f(·, ∇u)] = ⟪∇^h f(x, ∇u(x)), X⟫ + ⟪∇^v f(x, ∇u(x)), ∇_X ∇u⟫` for `x ∈ U` with
`∇u(x) ≠ 0`. -/
theorem mvfderiv_comp_mgradient_eq {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) (hux : mgradient I u x ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x X =
      inner ℝ (horizontalGradient I f x (mgradient I u x)) X +
        inner ℝ (verticalGradient I f x (mgradient I u x))
          (leviCivitaConnection I M (mgradient I u) x X) :=
  Manifold.mvfderiv_comp_mgradient_eq_horizontalGradient_add_verticalGradient hf hU hu hx hux X

end SasakiDerivatives

/-! ### 4. Mean curvature equation, area factor, and nondivergence form (`\eqref{p1}`,
`\eqref{def-W}`, `\eqref{graph-H}`, `\eqref{p1-nondiv}`, `\eqref{def-L}`) -/

section AlgebraicOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Squared Riemannian gradient norm `z(x) = ‖∇u(x)‖²`. -/
def gradNormSq (u : M → ℝ) (x : M) : ℝ :=
  ‖mgradient I u x‖ ^ 2

theorem gradNormSq_def (u : M → ℝ) (x : M) : gradNormSq I u x = ‖mgradient I u x‖ ^ 2 := by
  rfl

/-- Subset `Ω_* = {x ∈ Ω | 0 < ‖∇u(x)‖²}` where the Riemannian gradient of `u` is nonvanishing. -/
def nonvanishingGradSet (u : M → ℝ) (Ω : Set M) : Set M :=
  {x ∈ Ω | 0 < gradNormSq I u x}

theorem nonvanishingGradSet_def (u : M → ℝ) (Ω : Set M) :
    nonvanishingGradSet I u Ω = {x ∈ Ω | 0 < gradNormSq I u x} := by
  rfl

/-- Graph area factor `W(x) = √(1 + ‖∇u(x)‖²)`. -/
def areaFactor (u : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (1 + gradNormSq I u x)

theorem areaFactor_def (u : M → ℝ) (x : M) :
    areaFactor I u x = Real.sqrt (1 + gradNormSq I u x) := by
  rfl

/-- Upward-normal graph mean curvature flux vector field `∇u / W`. -/
def meanCurvatureFlux (u : M → ℝ) (x : M) : TangentSpace I x :=
  (areaFactor I u x)⁻¹ • mgradient I u x

theorem meanCurvatureFlux_def (u : M → ℝ) (x : M) :
    meanCurvatureFlux I u x = (areaFactor I u x)⁻¹ • mgradient I u x := by
  rfl

/-- Principal bilinear coefficient form
`ℒ^{ij} X_i Y_j = ⟪X, Y⟫ - ⟪∇u(x), X⟫ ⟪∇u(x), Y⟫ / W(x)²`. -/
def principalForm (u : M → ℝ) (x : M) (X Y : TangentSpace I x) : ℝ :=
  inner ℝ X Y - inner ℝ (mgradient I u x) X * inner ℝ (mgradient I u x) Y / areaFactor I u x ^ 2

theorem principalForm_def (u : M → ℝ) (x : M) (X Y : TangentSpace I x) :
    principalForm I u x X Y =
      inner ℝ X Y -
        inner ℝ (mgradient I u x) X * inner ℝ (mgradient I u x) Y / areaFactor I u x ^ 2 := by
  rfl

/-- Weak solution predicate for `div(∇u / √(1 + ‖∇u‖²)) = f(x, ∇u)` on `Ω`:
for every compactly supported `C¹` test function `φ` with `tsupport φ ⊆ Ω`,
`-∫ ⟪∇u / W, ∇φ⟫ dV_g = ∫ f(x, ∇u(x)) φ(x) dV_g`. -/
def IsWeakMeanCurvatureSol [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (f : TangentBundle I M → ℝ) (Ω : Set M) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    -(∫ x, inner ℝ (meanCurvatureFlux I u x) (mgradient I φ x) ∂TauCeti.riemannianVolume I M) =
      ∫ x, f (TotalSpace.mk' E x (mgradient I u x)) * φ x ∂TauCeti.riemannianVolume I M

theorem isWeakMeanCurvatureSol_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (f : TangentBundle I M → ℝ) (Ω : Set M) :
    IsWeakMeanCurvatureSol I u f Ω =
      (∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        -(∫ x, inner ℝ (meanCurvatureFlux I u x) (mgradient I φ x)
            ∂TauCeti.riemannianVolume I M) =
          ∫ x, f (TotalSpace.mk' E x (mgradient I u x)) * φ x ∂TauCeti.riemannianVolume I M) := by
  rfl

variable {I}

@[simp, grind =]
theorem isWeakMeanCurvatureSol_iff [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {Ω : Set M} :
    IsWeakMeanCurvatureSol I u f Ω ↔
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        -(∫ x, inner ℝ (meanCurvatureFlux I u x) (mgradient I φ x)
            ∂TauCeti.riemannianVolume I M) =
          ∫ x, f (TotalSpace.mk' E x (mgradient I u x)) * φ x ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Domain monotonicity of `IsWeakMeanCurvatureSol`. -/
theorem IsWeakMeanCurvatureSol.mono [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {Ω₁ Ω₂ : Set M} (hsub : Ω₁ ⊆ Ω₂)
    (hsol : IsWeakMeanCurvatureSol I u f Ω₂) :
    IsWeakMeanCurvatureSol I u f Ω₁ := by
  rw [isWeakMeanCurvatureSol_iff] at hsol ⊢
  exact fun φ hφ hφc hsupp ↦ hsol φ hφ hφc (hsupp.trans hsub)

theorem gradNormSq_nonneg (u : M → ℝ) (x : M) : 0 ≤ gradNormSq I u x := by
  rw [gradNormSq_def]
  exact sq_nonneg _

theorem gradNormSq_pos_iff {u : M → ℝ} {x : M} :
    0 < gradNormSq I u x ↔ mgradient I u x ≠ 0 := by
  rw [gradNormSq_def, sq_pos_iff, norm_ne_zero_iff]

theorem gradNormSq_eq_zero_iff {u : M → ℝ} {x : M} :
    gradNormSq I u x = 0 ↔ mgradient I u x = 0 := by
  rw [gradNormSq_def, sq_eq_zero_iff, norm_eq_zero]

@[simp]
theorem gradNormSq_const (c : ℝ) (x : M) : gradNormSq I (fun _ : M ↦ c) x = 0 := by
  simp [gradNormSq_def]

@[simp, grind =]
theorem mem_nonvanishingGradSet_iff {u : M → ℝ} {Ω : Set M} {x : M} :
    x ∈ nonvanishingGradSet I u Ω ↔ x ∈ Ω ∧ 0 < gradNormSq I u x := by
  rw [nonvanishingGradSet_def, Set.mem_ofPred_eq]

theorem mem_nonvanishingGradSet_iff_mgradient_ne_zero {u : M → ℝ} {Ω : Set M} {x : M} :
    x ∈ nonvanishingGradSet I u Ω ↔ x ∈ Ω ∧ mgradient I u x ≠ 0 := by
  rw [mem_nonvanishingGradSet_iff, gradNormSq_pos_iff]

theorem nonvanishingGradSet_subset (u : M → ℝ) (Ω : Set M) :
    nonvanishingGradSet I u Ω ⊆ Ω :=
  fun _ hx ↦ (mem_nonvanishingGradSet_iff.mp hx).1

/-- The graph area factor `W = √(1 + ‖∇u‖²)` satisfies `1 ≤ W`. -/
theorem one_le_areaFactor (u : M → ℝ) (x : M) : 1 ≤ areaFactor I u x := by
  rw [areaFactor_def]
  exact Real.one_le_sqrt.mpr (by linarith [gradNormSq_nonneg (I := I) u x])

/-- Strict positivity `0 < W(x)` of the graph area factor. -/
theorem areaFactor_pos (u : M → ℝ) (x : M) : 0 < areaFactor I u x :=
  lt_of_lt_of_le zero_lt_one (one_le_areaFactor (I := I) u x)

theorem areaFactor_ne_zero (u : M → ℝ) (x : M) : areaFactor I u x ≠ 0 :=
  (areaFactor_pos (I := I) u x).ne'

/-- Algebraic identity `W(x)² = 1 + z(x)`. -/
@[simp, grind =]
theorem areaFactor_sq (u : M → ℝ) (x : M) :
    areaFactor I u x ^ 2 = 1 + gradNormSq I u x := by
  rw [areaFactor_def, Real.sq_sqrt (by linarith [gradNormSq_nonneg (I := I) u x])]

@[simp]
theorem areaFactor_const (c : ℝ) (x : M) : areaFactor I (fun _ : M ↦ c) x = 1 := by
  simp [areaFactor_def]

@[simp]
theorem meanCurvatureFlux_const (c : ℝ) (x : M) :
    meanCurvatureFlux I (fun _ : M ↦ c) x = 0 := by
  simp [meanCurvatureFlux_def]

/-- Symmetry `ℒ^{ij} X_i Y_j = ℒ^{ij} Y_i X_j` of `principalForm`. -/
theorem principalForm_symm (u : M → ℝ) (x : M) (X Y : TangentSpace I x) :
    principalForm I u x X Y = principalForm I u x Y X := by
  rw [principalForm_def, principalForm_def, real_inner_comm X Y]; ring

@[simp]
theorem principalForm_zero_left (u : M → ℝ) (x : M) (Y : TangentSpace I x) :
    principalForm I u x 0 Y = 0 := by
  rw [principalForm_def, inner_zero_left, inner_zero_right, zero_mul, zero_div, sub_zero]

@[simp]
theorem principalForm_zero_right (u : M → ℝ) (x : M) (X : TangentSpace I x) :
    principalForm I u x X 0 = 0 := by
  rw [principalForm_def, inner_zero_right, inner_zero_right, mul_zero, zero_div, sub_zero]

/-- Evaluation of `principalForm` along `∇u(x)` collapses to `⟪∇u(x), Y⟫ / W(x)²`. -/
theorem principalForm_mgradient_left (u : M → ℝ) (x : M) (Y : TangentSpace I x) :
    principalForm I u x (mgradient I u x) Y =
      inner ℝ (mgradient I u x) Y / areaFactor I u x ^ 2 := by
  have hW2 : areaFactor I u x ^ 2 ≠ 0 := pow_ne_zero 2 (areaFactor_ne_zero (I := I) u x)
  have hsq : areaFactor I u x ^ 2 = 1 + ‖mgradient I u x‖ ^ 2 := by
    rw [areaFactor_sq (I := I), gradNormSq_def]
  rw [principalForm_def, real_inner_self_eq_norm_sq, eq_div_iff hW2, sub_mul,
    div_mul_cancel₀ _ hW2, hsq]
  ring

/-- Quadratic evaluation `ℒ^{ij} u_i u_j = z / W²`. -/
theorem principalForm_mgradient_self (u : M → ℝ) (x : M) :
    principalForm I u x (mgradient I u x) (mgradient I u x) =
      gradNormSq I u x / areaFactor I u x ^ 2 := by
  rw [principalForm_mgradient_left, real_inner_self_eq_norm_sq, ← gradNormSq_def]

/-- Lower ellipticity bound `‖X‖² / W(x)² ≤ ℒ^{ij}(x) X_i X_j`. -/
theorem principalForm_self_ge (u : M → ℝ) (x : M) (X : TangentSpace I x) :
    ‖X‖ ^ 2 / areaFactor I u x ^ 2 ≤ principalForm I u x X X := by
  have hcs : inner ℝ (mgradient I u x) X ^ 2 ≤ gradNormSq I u x * ‖X‖ ^ 2 := by
    rw [gradNormSq_def, ← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm (mgradient I u x) X)
  have hW2_pos : 0 < areaFactor I u x ^ 2 := sq_pos_of_pos (areaFactor_pos (I := I) u x)
  have hdiv : inner ℝ (mgradient I u x) X ^ 2 / areaFactor I u x ^ 2 ≤
      gradNormSq I u x * ‖X‖ ^ 2 / areaFactor I u x ^ 2 :=
    div_le_div_of_nonneg_right hcs hW2_pos.le
  have hid : ‖X‖ ^ 2 - gradNormSq I u x * ‖X‖ ^ 2 / areaFactor I u x ^ 2 =
      ‖X‖ ^ 2 / areaFactor I u x ^ 2 := by
    have hsq := areaFactor_sq (I := I) u x
    rw [eq_div_iff hW2_pos.ne', sub_mul, div_mul_cancel₀ _ hW2_pos.ne', hsq]
    ring
  rw [principalForm_def, real_inner_self_eq_norm_sq, ← sq (inner ℝ (mgradient I u x) X)]
  linarith

/-- Upper ellipticity bound `ℒ^{ij}(x) X_i X_j ≤ ‖X‖²`. -/
theorem principalForm_self_le (u : M → ℝ) (x : M) (X : TangentSpace I x) :
    principalForm I u x X X ≤ ‖X‖ ^ 2 := by
  rw [principalForm_def, real_inner_self_eq_norm_sq, ← sq (inner ℝ (mgradient I u x) X)]
  have hnonneg : 0 ≤ inner ℝ (mgradient I u x) X ^ 2 / areaFactor I u x ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

theorem principalForm_self_nonneg (u : M → ℝ) (x : M) (X : TangentSpace I x) :
    0 ≤ principalForm I u x X X :=
  le_trans (div_nonneg (sq_nonneg _) (sq_nonneg _)) (principalForm_self_ge u x X)

end AlgebraicOperators

private lemma sum_inner_sq_orthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (v : V) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

section TracePrincipalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Trace formula `∑_i ℒ^{ii}(x) = n - 1 + W(x)⁻²` in any orthonormal basis of `T_x M`. -/
theorem sum_principalForm_orthonormalBasis (u : M → ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, principalForm I u x (b i) (b i) =
      (Module.finrank ℝ E : ℝ) - 1 + (areaFactor I u x ^ 2)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans
      (TauCeti.finrank_tangentSpace (I := I) x)
  have hsum1 : ∑ i : ι, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
    simp_rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have hsum2 : ∑ i : ι, inner ℝ (mgradient I u x) (b i) ^ 2 = gradNormSq I u x := by
    rw [gradNormSq_def]
    exact sum_inner_sq_orthonormalBasis b (mgradient I u x)
  have hW2 : areaFactor I u x ^ 2 ≠ 0 := pow_ne_zero 2 (areaFactor_ne_zero (I := I) u x)
  have hsub : gradNormSq I u x = areaFactor I u x ^ 2 - 1 := by
    linarith [areaFactor_sq (I := I) u x]
  simp_rw [principalForm_def, ← sq (inner ℝ (mgradient I u x) (b _))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum1, hsum2, hsub, sub_div, div_self hW2,
    inv_eq_one_div]
  ring

/-- Upper trace bound `∑_i ℒ^{ii}(x) ≤ n` in any orthonormal basis of `T_x M`. -/
theorem sum_principalForm_orthonormalBasis_le (u : M → ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, principalForm I u x (b i) (b i) ≤ (Module.finrank ℝ E : ℝ) := by
  rw [sum_principalForm_orthonormalBasis u x b]
  have h1 : 1 ≤ areaFactor I u x ^ 2 := by
    rw [areaFactor_sq (I := I)]
    linarith [gradNormSq_nonneg (I := I) u x]
  linarith [inv_le_one_of_one_le₀ h1]

end TracePrincipalForm

/-! ### 5. Principal second-order operator, PDE equivalence, and operator calculus
(`\eqref{graph-H}`, `\eqref{p1-nondiv}`, `\label{lem:ellipticity}`, `\eqref{eq-L}`) -/

section PrincipalOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_add_at {f g : M → ℝ} {y : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (hg : MDifferentiableAt I 𝓘(ℝ) g y) :
    mgradient I (f + g) y = mgradient I f y + mgradient I g y := by
  symm
  rw [eq_mgradient_iff]
  intro X
  rw [inner_add_left, inner_mgradient, inner_mgradient, mvfderiv_add hf hg, add_apply]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Principal second-order elliptic operator
`ℒ v(x) = Δv(x) - Hess v(x)(∇u(x), ∇u(x)) / W(x)²`. -/
def principalOp (u v : M → ℝ) (x : M) : ℝ :=
  laplaceBeltrami I v x -
    hessian I v x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 2

theorem principalOp_def (u v : M → ℝ) (x : M) :
    principalOp I u v x =
      laplaceBeltrami I v x -
        hessian I v x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 2 := by
  rfl

variable {I}

/-- Pointwise `C^k` smoothness of `gradNormSq I u` when `u` is `C^{k + 1}` at `x`. -/
theorem contMDiffAt_gradNormSq {k : ℕ∞} {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u x) :
    ContMDiffAt I 𝓘(ℝ) k (gradNormSq I u) x := by
  have hk1 : (k : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by
    rw [show ((k : ℕ∞ω) + 1) = (((k + 1 : ℕ∞) : ℕ∞ω)) from rfl]
    exact WithTop.coe_le_coe.mpr le_top
  let _ : IsManifold I ((k : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) hk1
  have hgrad := contMDiffAt_mgradient (I := I) (n := k) hu
  have hsq : (fun y : M ↦ inner ℝ (mgradient I u y) (mgradient I u y)) = gradNormSq I u :=
    funext fun y ↦
      (real_inner_self_eq_norm_sq (mgradient I u y)).trans (gradNormSq_def I u y).symm
  have hinner : ContMDiffAt I 𝓘(ℝ) k
      (fun y : M ↦ inner ℝ (mgradient I u y) (mgradient I u y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hgrad hgrad
  exact hinner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hsq.symm y)

/-- Smoothness `C^k` of `gradNormSq I u` on an open subset `U` where `u` is `C^{k + 1}`. -/
theorem contMDiffOn_gradNormSq {k : ℕ∞} {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u U) :
    ContMDiffOn I 𝓘(ℝ) k (gradNormSq I u) U :=
  fun x hx ↦ (contMDiffAt_gradNormSq ((hu x hx).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- Continuity of `gradNormSq I u` on an open subset `U` where `u` is `C¹`. -/
theorem continuousOn_gradNormSq {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) :
    ContinuousOn (gradNormSq I u) U :=
  (contMDiffOn_gradNormSq (k := 0) hU (by simpa using hu)).continuousOn

/-- Openness of `nonvanishingGradSet I u Ω = {x ∈ Ω | 0 < ‖∇u(x)‖²}` when `Ω` is open and
`u ∈ C¹(Ω)`. -/
theorem isOpen_nonvanishingGradSet {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) :
    IsOpen (nonvanishingGradSet I u Ω) := by
  have heq : nonvanishingGradSet I u Ω = Ω ∩ (gradNormSq I u) ⁻¹' Ioi 0 := by ext x; simp
  rw [heq]
  exact (continuousOn_gradNormSq hΩ hu).isOpen_inter_preimage hΩ isOpen_Ioi

/-- Pointwise `C^k` smoothness of `areaFactor I u` when `u` is `C^{k + 1}` at `x`. -/
theorem contMDiffAt_areaFactor {k : ℕ∞} {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u x) :
    ContMDiffAt I 𝓘(ℝ) k (areaFactor I u) x := by
  have h1z : ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) (fun y : M ↦ 1 + gradNormSq I u y) x :=
    contMDiffAt_const.add (contMDiffAt_gradNormSq hu)
  have hpos : 1 + gradNormSq I u x ≠ 0 := by linarith [gradNormSq_nonneg (I := I) u x]
  have hsqrt : ContDiffAt ℝ (k : ℕ∞ω) Real.sqrt (1 + gradNormSq I u x) :=
    Real.contDiffAt_sqrt hpos
  exact (hsqrt.comp_contMDiffAt (f := fun y : M ↦ 1 + gradNormSq I u y) h1z).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ areaFactor_def I u y)

/-- Smoothness `C^k` of `areaFactor I u` on an open subset `U` where `u` is `C^{k + 1}`. -/
theorem contMDiffOn_areaFactor {k : ℕ∞} {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u U) :
    ContMDiffOn I 𝓘(ℝ) k (areaFactor I u) U :=
  fun x hx ↦ (contMDiffAt_areaFactor ((hu x hx).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- Continuity of `areaFactor I u` on an open subset `U` where `u` is `C¹`. -/
theorem continuousOn_areaFactor {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) :
    ContinuousOn (areaFactor I u) U :=
  (contMDiffOn_areaFactor (k := 0) hU (by simpa using hu)).continuousOn

/-- Gradient of the squared gradient norm: `∇z(x) = 2 • ∇_{∇u(x)} ∇u` for `u` that is `C²` at
`x`. -/
theorem mgradient_gradNormSq {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    mgradient I (gradNormSq I u) x =
      (2 : ℝ) • leviCivitaConnection I M (mgradient I u) x (mgradient I u x) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hu11 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu
  have hgrad_md : MDiffAt (T% (mgradient I u)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu11))
      |>.mdifferentiableAt one_ne_zero
  symm
  rw [eq_mgradient_iff]
  intro X
  rw [real_inner_smul_left, ← hessian_def,
    show gradNormSq I u = fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y) from
      funext fun y ↦ (gradNormSq_def I u y).trans (real_inner_self_eq_norm_sq _).symm]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E X) hgrad_md hgrad_md
  dsimp only at hmc
  rw [FiberBundle.extend_apply_self, ← real_inner_comm (mgradient I u x), ← hessian_def,
    hessian_symm x hu X (mgradient I u x)] at hmc
  linarith

/-- Pairing of `∇z(x)` with `X` equals `2 * Hess u(x)(∇u(x), X)`. -/
theorem inner_mgradient_gradNormSq {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (X : TangentSpace I x) :
    inner ℝ (mgradient I (gradNormSq I u) x) X = 2 * hessian I u x (mgradient I u x) X := by
  rw [mgradient_gradNormSq hu, real_inner_smul_left, hessian_def]

/-- Gradient of the area factor: `∇W(x) = (2 W(x))⁻¹ • ∇z(x)` when `u` is `C²` at `x`. -/
theorem mgradient_areaFactor {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    mgradient I (areaFactor I u) x =
      (2 * areaFactor I u x)⁻¹ • mgradient I (gradNormSq I u) x := by
  have hu11 : ContMDiffAt I 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) u x := by
    simpa only [WithTop.coe_one, one_add_one_eq_two] using hu
  have hz_md : MDifferentiableAt I 𝓘(ℝ) (gradNormSq I u) x :=
    (contMDiffAt_gradNormSq (k := 1) hu11).mdifferentiableAt one_ne_zero
  have hpos : 1 + gradNormSq I u x ≠ 0 := by linarith [gradNormSq_nonneg (I := I) u x]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (gradNormSq I u x) := by
    simpa using (hasDerivAt_id (gradNormSq I u x)).const_add (1 : ℝ)
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t))
      ((2 * areaFactor I u x)⁻¹) (gradNormSq I u x) := by
    refine (h1.sqrt hpos).congr_deriv ?_
    rw [areaFactor_def, one_div]
  change mgradient I ((fun t : ℝ ↦ Real.sqrt (1 + t)) ∘ gradNormSq I u) x = _
  exact mgradient_comp_hasDerivAt hderiv hz_md

/-- Pairing of `∇W(x)` with `X` equals `Hess u(x)(∇u(x), X) / W(x)`. -/
theorem inner_mgradient_areaFactor {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (X : TangentSpace I x) :
    inner ℝ (mgradient I (areaFactor I u) x) X =
      hessian I u x (mgradient I u x) X / areaFactor I u x := by
  have hW : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  rw [mgradient_areaFactor hu, real_inner_smul_left, inner_mgradient_gradNormSq hu]
  field_simp [hW]

/-- Pointwise `C^k` smoothness of `meanCurvatureFlux I u` as a tangent-bundle section when `u` is
`C^{k + 1}` at `x`. -/
theorem contMDiffAt_meanCurvatureFlux {k : ℕ∞} {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u x) :
    ContMDiffAt I I.tangent k (T% (meanCurvatureFlux I u)) x := by
  have hk1 : (k : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by
    rw [show ((k : ℕ∞ω) + 1) = (((k + 1 : ℕ∞) : ℕ∞ω)) from rfl]
    exact WithTop.coe_le_coe.mpr le_top
  let _ : IsManifold I ((k : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) hk1
  let _ : IsContMDiffRiemannianBundle I k E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have hgrad := contMDiffAt_mgradient (I := I) (n := k) hu
  have hinv : ContDiffAt ℝ (k : ℕ∞ω) Inv.inv (areaFactor I u x) :=
    contDiffAt_inv (𝕜 := ℝ) (areaFactor_ne_zero (I := I) u x)
  have hWinv : ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) (Inv.inv ∘ areaFactor I u) x :=
    hinv.comp_contMDiffAt (contMDiffAt_areaFactor hu)
  have hflux : (fun y : M ↦ TotalSpace.mk' E y (meanCurvatureFlux I u y)) =
      fun y : M ↦ TotalSpace.mk' E y (((Inv.inv ∘ areaFactor I u) • mgradient I u) y) := by
    ext y <;> simp [meanCurvatureFlux_def]
  rw [hflux]
  exact hWinv.smul_section hgrad

/-- Smoothness `C^k` of `meanCurvatureFlux I u` on an open subset `U` where `u` is `C^{k + 1}`. -/
theorem contMDiffOn_meanCurvatureFlux {k : ℕ∞} {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u U) :
    ContMDiffOn I I.tangent k (T% (meanCurvatureFlux I u)) U :=
  fun x hx ↦
    (contMDiffAt_meanCurvatureFlux ((hu x hx).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- Orthonormal-frame expansion of the principal second-order operator:
`ℒ v(x) = ∑ i, ∑ j, ℒ^{ij}(x) Hess v(x)(b_i, b_j)` in any orthonormal basis `b` of `T_x M`. -/
theorem principalOp_eq_sum_orthonormalBasis (u v : M → ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    principalOp I u v x =
      ∑ i, ∑ j, principalForm I u x (b i) (b j) * hessian I v x (b i) (b j) := by
  have hdiag : ∑ i, ∑ j, inner ℝ (b i) (b j) * hessian I v x (b i) (b j) =
      laplaceBeltrami I v x := by
    classical
    rw [laplaceBeltrami_eq_sum_hessian I v x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow, one_mul]
    · exact fun j _ hji ↦ by rw [b.orthonormal.2 hji.symm, zero_mul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hquad : ∑ i, ∑ j,
      (inner ℝ (mgradient I u x) (b i) * inner ℝ (mgradient I u x) (b j) /
          areaFactor I u x ^ 2) * hessian I v x (b i) (b j) =
      hessian I v x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 2 := by
    let Hlin : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦
          { toFun := fun Y ↦ hessian I v x X Y
            map_add' := fun Y₁ Y₂ ↦ hessian_add_right I v x X Y₁ Y₂
            map_smul' := fun c Y ↦ by simp [hessian_smul_right] }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ hessian_add_left I v x X₁ X₂ Y
        map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by simp [hessian_smul_left] }
    have hsum_hess : ∑ i, ∑ j,
        inner ℝ (mgradient I u x) (b i) * inner ℝ (mgradient I u x) (b j) *
          hessian I v x (b i) (b j) =
        hessian I v x (mgradient I u x) (mgradient I u x) := by
      calc
        ∑ i, ∑ j, inner ℝ (mgradient I u x) (b i) * inner ℝ (mgradient I u x) (b j) *
            hessian I v x (b i) (b j)
            = ∑ i, ∑ j, Hlin (inner ℝ (b i) (mgradient I u x) • b i)
                (inner ℝ (b j) (mgradient I u x) • b j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                simp only [Hlin, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
                  smul_eq_mul, real_inner_comm (b _)]
                ring
        _ = Hlin (∑ i, inner ℝ (b i) (mgradient I u x) • b i)
              (∑ j, inner ℝ (b j) (mgradient I u x) • b j) := by
            simp_rw [← map_sum]
            rw [← LinearMap.sum_apply, ← map_sum]
        _ = hessian I v x (mgradient I u x) (mgradient I u x) := by
            rw [b.sum_repr']; rfl
    calc
      ∑ i, ∑ j,
          (inner ℝ (mgradient I u x) (b i) * inner ℝ (mgradient I u x) (b j) /
              areaFactor I u x ^ 2) * hessian I v x (b i) (b j)
          = (∑ i, ∑ j, inner ℝ (mgradient I u x) (b i) * inner ℝ (mgradient I u x) (b j) *
              hessian I v x (b i) (b j)) / areaFactor I u x ^ 2 := by
            simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      _ = hessian I v x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 2 := by
            rw [hsum_hess]
  rw [principalOp_def, ← hdiag, ← hquad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [principalForm_def, sub_mul]

/-- Upward-normal graph mean curvature identity:
`div(∇u / W)(x) = ℒ u(x) / W(x)` whenever `u` is `C²` at `x`. -/
theorem divergence_meanCurvatureFlux {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    divergence I (meanCurvatureFlux I u) x = principalOp I u u x / areaFactor I u x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hu2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) u x := by simpa only [one_add_one_eq_two] using hu
  have hu11 : ContMDiffAt I 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) u x := by
    simpa only [WithTop.coe_one] using hu2
  have hgrad_md : MDiffAt (T% (mgradient I u)) x :=
    (contMDiffAt_mgradient (I := I) (n := 1) hu2).mdifferentiableAt one_ne_zero
  have hW_md : MDiffAt (areaFactor I u) x :=
    (contMDiffAt_areaFactor (k := 1) hu11).mdifferentiableAt one_ne_zero
  have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  have hWinv_md : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ (areaFactor I u y)⁻¹) x :=
    hW_md.inv hW_ne
  have hdiv := divergence_smul_function I (fun y : M ↦ (areaFactor I u y)⁻¹) (mgradient I u) x
    hWinv_md hgrad_md
  have hWinv_grad : mgradient I (fun y : M ↦ (areaFactor I u y)⁻¹) x =
      (-(areaFactor I u x ^ 2)⁻¹) • mgradient I (areaFactor I u) x :=
    mgradient_comp_hasDerivAt (g := Inv.inv) (hasDerivAt_inv hW_ne) hW_md
  have hmv : mvfderiv I (fun y : M ↦ (areaFactor I u y)⁻¹) x (mgradient I u x) =
      -hessian I u x (mgradient I u x) (mgradient I u x) / areaFactor I u x ^ 3 := by
    rw [← inner_mgradient, hWinv_grad, real_inner_smul_left, inner_mgradient_areaFactor hu]
    field_simp [hW_ne]
  have hflux_eq : meanCurvatureFlux I u = (fun y : M ↦ (areaFactor I u y)⁻¹) • mgradient I u :=
    funext fun y ↦ meanCurvatureFlux_def I u y
  rw [hflux_eq, hdiv, ← laplaceBeltrami_def, hmv, principalOp_def]
  field_simp [hW_ne]; ring

/-- Pointwise equivalence between the divergence form `div(∇u / W) = f(x, ∇u)` and the
nondivergence form `ℒ u = W f(x, ∇u)` at any point `x` where `u` is `C²`. -/
theorem divergence_meanCurvatureFlux_eq_iff {u : M → ℝ} {f : TangentBundle I M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)) ↔
      principalOp I u u x = areaFactor I u x * f (TotalSpace.mk' E x (mgradient I u x)) := by
  rw [divergence_meanCurvatureFlux hu, div_eq_iff (areaFactor_ne_zero (I := I) u x), mul_comm]

/-- Every classical `C²` solution of `div(∇u / W) = f(x, ∇u)` on an open subset `Ω ⊆ M` is a weak
solution in the sense of `IsWeakMeanCurvatureSol`. -/
theorem isWeakMeanCurvatureSol_of_classical [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u Ω)
    {f : TangentBundle I M → ℝ}
    (hsol : ∀ x ∈ Ω,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    IsWeakMeanCurvatureSol I u f Ω := by
  rw [isWeakMeanCurvatureSol_iff]
  intro φ hφ hφc hφΩ
  obtain ⟨σ, hσ, hσ1, -, hσΩ, -⟩ :=
    hφc.exists_contMDiff_one_nhds_tsupport_subset I hΩ hφΩ
  have hu11 : ContMDiffOn I 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) u Ω := by
    simpa only [WithTop.coe_one, one_add_one_eq_two] using hu
  have hfluxΩ : ContMDiffOn I I.tangent 1 (T% (meanCurvatureFlux I u)) Ω :=
    contMDiffOn_meanCurvatureFlux (k := 1) hΩ hu11
  set X : (x : M) → TangentSpace I x := σ • meanCurvatureFlux I u
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := Ω)).smul_section_of_tsupport hΩ hσΩ hfluxΩ
  have hφ_zero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgφ_zero : ∀ x ∉ tsupport φ, mgradient I φ x = 0 := fun x hx ↦
    mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
      mvfderiv_zero)
  have hlhs_pt : ∀ x, mvfderiv I φ x (X x) =
      inner ℝ (meanCurvatureFlux I u x) (mgradient I φ x) := fun x ↦ by
    rw [← inner_mgradient_right]
    by_cases hx : x ∈ tsupport φ
    · have hσx : σ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx)
      change inner ℝ (σ x • meanCurvatureFlux I u x) (mgradient I φ x) = _
      rw [hσx, one_smul]
    · rw [hgφ_zero x hx, inner_zero_right, inner_zero_right]
  have hrhs_pt : ∀ x, φ x * divergence I X x =
      f (TotalSpace.mk' E x (mgradient I u x)) * φ x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hxΩ : x ∈ Ω := hφΩ hx
      have hX_ev : ∀ᶠ y in 𝓝 x, X y = meanCurvatureFlux I u y := by
        filter_upwards [Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx)
          fun _ hy ↦ hy] with y hy
        change σ y • meanCurvatureFlux I u y = _
        rw [hy, one_smul]
      have hfl_md : MDiffAt (T% (meanCurvatureFlux I u)) x :=
        (hfluxΩ.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero
      have hX_md : MDiffAt (T% X) x := (hX x).mdifferentiableAt one_ne_zero
      have hdiv : divergence I X x = divergence I (meanCurvatureFlux I u) x := by
        rw [divergence_def, divergence_def,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hX_md hfl_md Filter.univ_mem hX_ev]
      rw [hdiv, hsol x hxΩ, mul_comm]
    · rw [hφ_zero x hx, zero_mul, mul_zero]
  have hibp := integral_mul_divergence hφ hφc hX
  have hlhs_int : ∫ x, inner ℝ (meanCurvatureFlux I u x) (mgradient I φ x)
      ∂TauCeti.riemannianVolume I M =
      ∫ x, mvfderiv I φ x (X x) ∂TauCeti.riemannianVolume I M :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hlhs_pt x).symm)
  have hrhs_int : ∫ x, f (TotalSpace.mk' E x (mgradient I u x)) * φ x
      ∂TauCeti.riemannianVolume I M =
      ∫ x, φ x * divergence I X x ∂TauCeti.riemannianVolume I M :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hrhs_pt x).symm)
  rw [hlhs_int, hrhs_int, hibp]

/-- Pointwise maximum principle test for `principalOp`: on a boundaryless manifold, if `v` is `C²`
at `q` and attains a local maximum at `q`, then `ℒ v(q) ≤ 0`. -/
theorem principalOp_nonpos_of_isLocalMax [I.Boundaryless] (u : M → ℝ) {v : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hmax : IsLocalMax v q) :
    principalOp I u v q ≤ 0 := by
  have hq_not_bdry : q ∉ I.boundary M := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := M)]
    exact Set.notMem_empty q
  have hhess_nonpos : ∀ X : TangentSpace I q, hessian I v q X X ≤ 0 :=
    hessian_nonpos_of_isLocalMax_of_not_mem_boundary hq_not_bdry hv hmax
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  by_cases hg : mgradient I u q = 0
  · rw [principalOp_def, hg, hessian_zero_left, zero_div, sub_zero,
      laplaceBeltrami_eq_sum_hessian I v q b]
    exact Finset.sum_nonpos fun i _ ↦ hhess_nonpos (b i)
  · have hgn_pos : 0 < ‖mgradient I u q‖ := norm_pos_iff.mpr hg
    let e : TangentSpace I q := ‖mgradient I u q‖⁻¹ • mgradient I u q
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hgn_pos, inv_mul_cancel₀ hgn_pos.ne']
    let c : Fin (Module.finrank ℝ (TangentSpace I q)) → ℝ := fun i ↦ inner ℝ e (b i)
    let w : Fin (Module.finrank ℝ (TangentSpace I q)) → TangentSpace I q :=
      fun i ↦ b i - c i • e
    have hsum_c_sq : ∑ i, c i ^ 2 = 1 := by
      dsimp only [c]
      rw [sum_inner_sq_orthonormalBasis b e, he_norm, one_pow]
    have hsum_cw : ∑ i, c i • w i = 0 := by
      have h1 : ∑ i, c i • w i = (∑ i, inner ℝ (b i) e • b i) - (∑ i, c i ^ 2) • e := by
        simp_rw [w, smul_sub, smul_smul, ← sq, Finset.sum_sub_distrib, ← Finset.sum_smul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
      rw [h1, b.sum_repr' e, hsum_c_sq, one_smul, sub_self]
    have hcross : ∑ i, hessian I v q e (c i • w i) = 0 := by
      let He : TangentSpace I q →ₗ[ℝ] ℝ :=
        { toFun := fun Y ↦ hessian I v q e Y
          map_add' := fun Y₁ Y₂ ↦ hessian_add_right I v q e Y₁ Y₂
          map_smul' := fun r Y ↦ by simp [hessian_smul_right] }
      change ∑ i, He (c i • w i) = 0
      rw [← map_sum, hsum_cw, map_zero]
    have hlap : laplaceBeltrami I v q =
        hessian I v q e e + ∑ i, hessian I v q (w i) (w i) := by
      have hexp : ∀ i, hessian I v q (b i) (b i) =
          c i ^ 2 * hessian I v q e e + 2 * hessian I v q e (c i • w i) +
            hessian I v q (w i) (w i) := fun i ↦ by
        have hbi : b i = c i • e + w i := by simp [w]
        have hsymm := hessian_symm q hv (w i) (c i • e)
        rw [hbi, hessian_add_left, hessian_add_right, hessian_add_right, hsymm,
          hessian_smul_left I v q (c i) e (c i • e), hessian_smul_right I v q (c i) e e,
          hessian_smul_left I v q (c i) e (w i), ← hessian_smul_right I v q (c i) e (w i)]
        ring
      rw [laplaceBeltrami_eq_sum_hessian I v q b]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hsum_c_sq, hcross, one_mul, mul_zero, add_zero]
    have hgrad_e : mgradient I u q = ‖mgradient I u q‖ • e := by
      simp [e, smul_smul, hgn_pos.ne']
    have hhess_g : hessian I v q (mgradient I u q) (mgradient I u q) =
        gradNormSq I u q * hessian I v q e e := by
      rw [hgrad_e, hessian_smul_left I v q ‖mgradient I u q‖ e,
        hessian_smul_right I v q ‖mgradient I u q‖ e e, gradNormSq_def]
      ring
    have hW2_pos : 0 < areaFactor I u q ^ 2 := sq_pos_of_pos (areaFactor_pos (I := I) u q)
    have hcoeff : 1 - gradNormSq I u q / areaFactor I u q ^ 2 = (areaFactor I u q ^ 2)⁻¹ := by
      have hsq := areaFactor_sq (I := I) u q
      rw [← one_div, eq_div_iff hW2_pos.ne', sub_mul, div_mul_cancel₀ _ hW2_pos.ne', one_mul, hsq]
      ring
    have hsplit : principalOp I u v q =
        (areaFactor I u q ^ 2)⁻¹ * hessian I v q e e + ∑ i, hessian I v q (w i) (w i) := by
      rw [principalOp_def, hlap, hhess_g]
      linear_combination hessian I v q e e * hcoeff
    rw [hsplit]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hW2_pos.le) (hhess_nonpos e))
      (Finset.sum_nonpos fun i _ ↦ hhess_nonpos (w i))

private lemma hessian_add_of_contMDiffAt {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (X Y : TangentSpace I q) :
    hessian I (f + g) q X Y = hessian I f q X Y + hessian I g q X Y := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) f q := by simpa only [one_add_one_eq_two] using hf
  have hg2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) g q := by simpa only [one_add_one_eq_two] using hg
  have hgf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) hf2).mdifferentiableAt one_ne_zero
  have hgg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1) hg2).mdifferentiableAt one_ne_zero
  have hgfg : MDiffAt (T% (mgradient I (f + g))) q :=
    (contMDiffAt_mgradient (n := 1) (hf2.add hg2)).mdifferentiableAt one_ne_zero
  have hsum : MDiffAt (T% (mgradient I f + mgradient I g)) q :=
    mdifferentiableAt_add_section hgf hgg
  have heq : ∀ᶠ y in 𝓝 q, mgradient I (f + g) y = (mgradient I f + mgradient I g) y := by
    filter_upwards [hf.eventually_mdifferentiableAt (by norm_num),
      hg.eventually_mdifferentiableAt (by norm_num)] with y hfy hgy
    exact mgradient_add_at I hfy hgy
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [hessian_def, hcov.congr_of_eventuallyEq hgfg hsum Filter.univ_mem heq,
    hcov.add hgf hgg, add_apply, inner_add_left, hessian_def, hessian_def]

private lemma hessian_smul_of_contMDiffAt (c : ℝ) {f : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (X Y : TangentSpace I q) :
    hessian I (c • f) q X Y = c * hessian I f q X Y := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) f q := by simpa only [one_add_one_eq_two] using hf
  have hgf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) hf2).mdifferentiableAt one_ne_zero
  simp only [hessian_def, mgradient_smul,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hgf,
    smul_apply, real_inner_smul_left]

private lemma hessian_mul_of_contMDiffAt {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q)
    (X Y : TangentSpace I q) :
    hessian I (v * w) q X Y =
      v q * hessian I w q X Y + w q * hessian I v q X Y +
        inner ℝ (mgradient I v q) X * inner ℝ (mgradient I w q) Y +
        inner ℝ (mgradient I w q) X * inner ℝ (mgradient I v q) Y := by
  have hpol : (fun y : M ↦ (v y + w y) ^ 2) =
      (fun y : M ↦ v y ^ 2) + (fun y : M ↦ w y ^ 2) + (2 : ℝ) • (v * w) := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hv_md : MDifferentiableAt I 𝓘(ℝ) v q := hv.mdifferentiableAt (by norm_num)
  have hw_md : MDifferentiableAt I 𝓘(ℝ) w q := hw.mdifferentiableAt (by norm_num)
  have h2vw : ContMDiffAt I 𝓘(ℝ) 2 ((2 : ℝ) • (v * w)) q := by
    change ContMDiffAt I 𝓘(ℝ) 2 (fun y : M ↦ (2 : ℝ) * (v y * w y)) q
    exact contMDiffAt_const.mul (hv.mul hw)
  have h1 := hessian_sq (f := v + w) (hv.add hw) X Y
  change hessian I (fun y : M ↦ (v y + w y) ^ 2) q X Y = _ at h1
  simp only [mvfderiv_add hv_md hw_md, add_apply, ← inner_mgradient,
    hessian_add_of_contMDiffAt hv hw, Pi.add_apply] at h1
  have h2 : hessian I (fun y : M ↦ (v y + w y) ^ 2) q X Y =
      hessian I (fun y : M ↦ v y ^ 2) q X Y + hessian I (fun y : M ↦ w y ^ 2) q X Y +
        2 * hessian I (v * w) q X Y := by
    rw [hpol, hessian_add_of_contMDiffAt ((hv.pow 2).add (hw.pow 2)) h2vw,
      hessian_add_of_contMDiffAt (hv.pow 2) (hw.pow 2),
      hessian_smul_of_contMDiffAt 2 (hv.mul hw)]
  simp only [hessian_sq hv, hessian_sq hw, ← inner_mgradient] at h2
  linarith

private lemma laplaceBeltrami_add_of_contMDiffAt {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q) :
    laplaceBeltrami I (v + w) q = laplaceBeltrami I v q + laplaceBeltrami I w q := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  simp only [laplaceBeltrami_eq_sum_hessian I _ q b, hessian_add_of_contMDiffAt hv hw,
    Finset.sum_add_distrib]

private lemma laplaceBeltrami_smul_of_contMDiffAt (c : ℝ) {v : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) :
    laplaceBeltrami I (c • v) q = c * laplaceBeltrami I v q := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  simp only [laplaceBeltrami_eq_sum_hessian I _ q b, hessian_smul_of_contMDiffAt c hv,
    ← Finset.mul_sum]

private lemma laplaceBeltrami_mul_of_contMDiffAt {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q) :
    laplaceBeltrami I (v * w) q =
      v q * laplaceBeltrami I w q + w q * laplaceBeltrami I v q +
        2 * inner ℝ (mgradient I v q) (mgradient I w q) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hinner : ∑ i, inner ℝ (mgradient I v q) (b i) * inner ℝ (mgradient I w q) (b i) =
      inner ℝ (mgradient I v q) (mgradient I w q) := by
    calc
      ∑ i, inner ℝ (mgradient I v q) (b i) * inner ℝ (mgradient I w q) (b i)
          = ∑ i, inner ℝ (mgradient I v q) (b i) * inner ℝ (b i) (mgradient I w q) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (mgradient I w q) (b i)]
      _ = inner ℝ (mgradient I v q) (mgradient I w q) :=
            b.sum_inner_mul_inner (mgradient I v q) (mgradient I w q)
  have hinner' : ∑ i, inner ℝ (mgradient I w q) (b i) * inner ℝ (mgradient I v q) (b i) =
      inner ℝ (mgradient I v q) (mgradient I w q) := by
    simp_rw [mul_comm (inner ℝ (mgradient I w q) (b _))]
    exact hinner
  rw [laplaceBeltrami_eq_sum_hessian I (v * w) q b, laplaceBeltrami_eq_sum_hessian I v q b,
    laplaceBeltrami_eq_sum_hessian I w q b]
  simp_rw [hessian_mul_of_contMDiffAt hv hw, Finset.sum_add_distrib, ← Finset.mul_sum,
    hinner, hinner']
  ring

private lemma laplaceBeltrami_comp_of_contDiffAt {ψ : ℝ → ℝ} {v : M → ℝ} {q : M}
    (hψ : ContDiffAt ℝ 2 ψ (v q)) (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) :
    laplaceBeltrami I (ψ ∘ v) q =
      deriv ψ (v q) * laplaceBeltrami I v q +
        deriv (deriv ψ) (v q) * ‖mgradient I v q‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  rw [laplaceBeltrami_eq_sum_hessian I (ψ ∘ v) q b, laplaceBeltrami_eq_sum_hessian I v q b]
  simp_rw [hessian_comp hψ hv, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
    ← Finset.mul_sum, ← inner_mgradient, ← sq, sum_inner_sq_orthonormalBasis]

@[simp]
theorem principalOp_const (u : M → ℝ) (c : ℝ) (q : M) :
    principalOp I u (fun _ : M ↦ c) q = 0 := by
  simp [principalOp_def]

@[simp]
theorem principalOp_zero (u : M → ℝ) (q : M) : principalOp I u (0 : M → ℝ) q = 0 :=
  principalOp_const u 0 q

/-- Local congruence of `principalOp`: if `v₁ =ᶠ[𝓝 q] v₂` and `v₁` is `C²` at `q`, then
`ℒ v₁(q) = ℒ v₂(q)`. -/
theorem principalOp_congr_nhds (u : M → ℝ) {v₁ v₂ : M → ℝ} {q : M}
    (hv₁ : ContMDiffAt I 𝓘(ℝ) 2 v₁ q) (heq : v₁ =ᶠ[𝓝 q] v₂) :
    principalOp I u v₁ q = principalOp I u v₂ q := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hv₂ : ContMDiffAt I 𝓘(ℝ) 2 v₂ q := hv₁.congr_of_eventuallyEq heq.symm
  obtain ⟨V, hV_mem, hV_open, hqV⟩ := mem_nhds_iff.mp heq
  have hgrad_ev : ∀ᶠ y in 𝓝 q, mgradient I v₁ y = mgradient I v₂ y := by
    filter_upwards [hV_open.mem_nhds hqV] with y hy
    have hy_eq : v₁ =ᶠ[𝓝 y] v₂ := Filter.eventually_of_mem (hV_open.mem_nhds hy) hV_mem
    refine ext_inner_right ℝ fun X ↦ ?_
    rw [inner_mgradient, inner_mgradient, hy_eq.mvfderiv_eq]
  have hv₁' : ContMDiffAt I 𝓘(ℝ) 2 v₁ q := hv₁
  have hv₂' : ContMDiffAt I 𝓘(ℝ) 2 v₂ q := hv₂
  have hg₁ : MDiffAt (T% (mgradient I v₁)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hv₁'))
      |>.mdifferentiableAt one_ne_zero
  have hg₂ : MDiffAt (T% (mgradient I v₂)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hv₂'))
      |>.mdifferentiableAt one_ne_zero
  have hhess_eq : ∀ X Y : TangentSpace I q, hessian I v₁ q X Y = hessian I v₂ q X Y :=
    fun X Y ↦ by
      rw [hessian_def, hessian_def,
        (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hg₁ hg₂ Filter.univ_mem hgrad_ev]
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  rw [principalOp_def, principalOp_def, laplaceBeltrami_eq_sum_hessian I v₁ q b,
    laplaceBeltrami_eq_sum_hessian I v₂ q b, hhess_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hhess_eq (b i) (b i)

/-- Additivity `ℒ(v + w)(q) = ℒ v(q) + ℒ w(q)` for `C²` functions at `q`. -/
theorem principalOp_add (u : M → ℝ) {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q) :
    principalOp I u (v + w) q = principalOp I u v q + principalOp I u w q := by
  rw [principalOp_def, principalOp_def, principalOp_def, laplaceBeltrami_add_of_contMDiffAt hv hw,
    hessian_add_of_contMDiffAt hv hw]
  ring

/-- Scalar linearity `ℒ(c • v)(q) = c * ℒ v(q)` for a `C²` function at `q`. -/
theorem principalOp_smul (u : M → ℝ) (c : ℝ) {v : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) :
    principalOp I u (c • v) q = c * principalOp I u v q := by
  rw [principalOp_def, principalOp_def, laplaceBeltrami_smul_of_contMDiffAt c hv,
    hessian_smul_of_contMDiffAt c hv]
  ring

/-- Subtractivity `ℒ(v - w)(q) = ℒ v(q) - ℒ w(q)` for `C²` functions at `q`. -/
theorem principalOp_sub (u : M → ℝ) {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q) :
    principalOp I u (v - w) q = principalOp I u v q - principalOp I u w q := by
  have hsub : v - w = v + (-1 : ℝ) • w := by ext y; simp [sub_eq_add_neg]
  have hw' : ContMDiffAt I 𝓘(ℝ) 2 ((-1 : ℝ) • w) q := by
    change ContMDiffAt I 𝓘(ℝ) 2 (fun y : M ↦ (-1 : ℝ) * w y) q
    exact contMDiffAt_const.mul hw
  rw [hsub, principalOp_add u hv hw', principalOp_smul u (-1) hw]
  ring

/-- Product rule for `principalOp`:
`ℒ(v w)(q) = v(q) ℒ w(q) + w(q) ℒ v(q) + 2 ℒ^{ij}(q) v_i(q) w_j(q)`. -/
theorem principalOp_mul (u : M → ℝ) {v w : M → ℝ} {q : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) (hw : ContMDiffAt I 𝓘(ℝ) 2 w q) :
    principalOp I u (v * w) q =
      v q * principalOp I u w q + w q * principalOp I u v q +
        2 * principalForm I u q (mgradient I v q) (mgradient I w q) := by
  rw [principalOp_def, principalOp_def, principalOp_def, principalForm_def,
    laplaceBeltrami_mul_of_contMDiffAt hv hw,
    hessian_mul_of_contMDiffAt hv hw (mgradient I u q) (mgradient I u q),
    real_inner_comm (mgradient I v q) (mgradient I u q),
    real_inner_comm (mgradient I w q) (mgradient I u q)]
  ring

/-- Chain rule for `principalOp`:
`ℒ(ψ ∘ v)(q) = ψ'(v(q)) ℒ v(q) + ψ''(v(q)) ℒ^{ij}(q) v_i(q) v_j(q)`. -/
theorem principalOp_comp (u : M → ℝ) {ψ : ℝ → ℝ} {v : M → ℝ} {q : M}
    (hψ : ContDiffAt ℝ 2 ψ (v q)) (hv : ContMDiffAt I 𝓘(ℝ) 2 v q) :
    principalOp I u (ψ ∘ v) q =
      deriv ψ (v q) * principalOp I u v q +
        deriv (deriv ψ) (v q) * principalForm I u q (mgradient I v q) (mgradient I v q) := by
  rw [principalOp_def, principalOp_def, principalForm_def,
    laplaceBeltrami_comp_of_contDiffAt hψ hv,
    hessian_comp hψ hv (mgradient I u q) (mgradient I u q),
    ← inner_mgradient, real_inner_comm (mgradient I v q) (mgradient I u q),
    real_inner_self_eq_norm_sq]
  ring

/-- Logarithmic chain rule for `principalOp`:
`ℒ(log v)(q) = ℒ v(q) / v(q) - ℒ^{ij}(q) v_i(q) v_j(q) / v(q)²` when `0 < v(q)` and `v` is `C²`
at `q`. -/
theorem principalOp_log (u : M → ℝ) {v : M → ℝ} {q : M} (hv : ContMDiffAt I 𝓘(ℝ) 2 v q)
    (hv_pos : 0 < v q) :
    principalOp I u (fun x ↦ Real.log (v x)) q =
      principalOp I u v q / v q -
        principalForm I u q (mgradient I v q) (mgradient I v q) / v q ^ 2 := by
  have hdd : deriv (deriv Real.log) (v q) = -(v q ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change principalOp I u (Real.log ∘ v) q = _
  rw [principalOp_comp u (Iff.mpr Real.contDiffAt_log hv_pos.ne') hv, Real.deriv_log, hdd]
  ring

end PrincipalOperator

/-! ### 6. Oscillation and geometric-analytic scale parameters (`\eqref{eq-scales}`) -/

section ScaleParameters

/-- Real-valued oscillation `osc_s u = sup_s u - inf_s u` of `u` on `s ⊆ M`. -/
def oscillationOn {M : Type*} (u : M → ℝ) (s : Set M) : ℝ :=
  sSup (u '' s) - sInf (u '' s)

theorem oscillationOn_def {M : Type*} (u : M → ℝ) (s : Set M) :
    oscillationOn u s = sSup (u '' s) - sInf (u '' s) := by
  rfl

/-- Extended-nonnegative oscillation `eosc_s u = ediam(u '' s) ∈ [0, ∞]`. -/
def eoscillationOn {M : Type*} (u : M → ℝ) (s : Set M) : ℝ≥0∞ :=
  Metric.ediam (u '' s)

theorem eoscillationOn_def {M : Type*} (u : M → ℝ) (s : Set M) :
    eoscillationOn u s = Metric.ediam (u '' s) := by
  rfl

@[simp]
theorem oscillationOn_empty {M : Type*} (u : M → ℝ) : oscillationOn u ∅ = 0 := by
  simp [oscillationOn_def]

@[simp]
theorem eoscillationOn_empty {M : Type*} (u : M → ℝ) : eoscillationOn u ∅ = 0 := by
  simp [eoscillationOn_def]

/-- For a bounded image `u '' s`, `oscillationOn u s` equals the metric diameter
`Metric.diam (u '' s)`. -/
theorem oscillationOn_eq_diam {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) :
    oscillationOn u s = Metric.diam (u '' s) := by
  rw [oscillationOn_def, ← Real.diam_eq hb]

/-- Nonnegativity `0 ≤ oscillationOn u s` whenever `u '' s` is bounded. -/
theorem oscillationOn_nonneg {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) :
    0 ≤ oscillationOn u s := by
  rw [oscillationOn_eq_diam hb]
  exact Metric.diam_nonneg

/-- Pointwise bound `u(x) - inf_s u ≤ osc_s u` for `x ∈ s` when `u '' s` is bounded. -/
theorem sub_sInf_le_oscillationOn {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) {x : M} (hx : x ∈ s) :
    u x - sInf (u '' s) ≤ oscillationOn u s := by
  rw [oscillationOn_def]
  exact sub_le_sub_right (le_csSup hb.bddAbove ⟨x, hx, rfl⟩) _

/-- Pointwise bound `sup_s u - u(x) ≤ osc_s u` for `x ∈ s` when `u '' s` is bounded. -/
theorem sSup_sub_le_oscillationOn {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) {x : M} (hx : x ∈ s) :
    sSup (u '' s) - u x ≤ oscillationOn u s := by
  rw [oscillationOn_def]
  exact sub_le_sub_left (csInf_le hb.bddBelow ⟨x, hx, rfl⟩) _

/-- Pointwise difference bound `|u(x) - u(y)| ≤ osc_s u` for `x, y ∈ s` when `u '' s` is
bounded. -/
theorem abs_sub_le_oscillationOn {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    |u x - u y| ≤ oscillationOn u s := by
  rw [oscillationOn_eq_diam hb, ← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hb ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Subset monotonicity of `eoscillationOn` without boundedness hypotheses. -/
theorem eoscillationOn_mono {M : Type*} (u : M → ℝ) {s₁ s₂ : Set M} (h : s₁ ⊆ s₂) :
    eoscillationOn u s₁ ≤ eoscillationOn u s₂ := by
  rw [eoscillationOn_def, eoscillationOn_def]
  exact Metric.ediam_mono (Set.image_mono h)

/-- Subset monotonicity of `oscillationOn` when `u '' s₂` is bounded. -/
theorem oscillationOn_mono {M : Type*} {u : M → ℝ} {s₁ s₂ : Set M} (h : s₁ ⊆ s₂)
    (hb : Bornology.IsBounded (u '' s₂)) :
    oscillationOn u s₁ ≤ oscillationOn u s₂ := by
  rw [oscillationOn_eq_diam (hb.subset (Set.image_mono h)), oscillationOn_eq_diam hb]
  exact Metric.diam_mono (Set.image_mono h) hb

/-- Exact bridge `eoscillationOn u s = ENNReal.ofReal (oscillationOn u s)` whenever `u '' s` is
bounded. -/
theorem eoscillationOn_eq_ofReal_oscillationOn {M : Type*} {u : M → ℝ} {s : Set M}
    (hb : Bornology.IsBounded (u '' s)) :
    eoscillationOn u s = ENNReal.ofReal (oscillationOn u s) := by
  rw [eoscillationOn_def, oscillationOn_def, Real.ediam_eq hb]

/-- Unconditional converse `eoscillationOn u s ≠ ⊤ → Bornology.IsBounded (u '' s)`. -/
theorem isBounded_image_of_eoscillationOn_ne_top {M : Type*} {u : M → ℝ} {s : Set M}
    (hfin : eoscillationOn u s ≠ ⊤) :
    Bornology.IsBounded (u '' s) := by
  rw [eoscillationOn_def] at hfin
  exact Metric.isBounded_iff_ediam_ne_top.mpr hfin

/-- On a proper metric space, any continuous function has bounded image on every open ball
`B_R(p)`. -/
theorem isBounded_image_ball_of_continuous {M : Type*} [MetricSpace M] [ProperSpace M]
    {u : M → ℝ} (hu : Continuous u) (p : M) (R : ℝ) :
    Bornology.IsBounded (u '' Metric.ball p R) :=
  ((isCompact_closedBall p R).image hu).isBounded.subset
    (Set.image_mono Metric.ball_subset_closedBall)

/-- On a proper metric space, if `u` is continuous on `B_R(p)` and `R₀ < R`, then `u '' B_{R₀}(p)`
is bounded. -/
theorem isBounded_image_ball_of_continuousOn_ball {M : Type*} [MetricSpace M] [ProperSpace M]
    {u : M → ℝ} {p : M} {R₀ R : ℝ} (hR : R₀ < R) (hu : ContinuousOn u (Metric.ball p R)) :
    Bornology.IsBounded (u '' Metric.ball p R₀) := by
  by_cases hR₀ : R₀ ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR₀, Set.image_empty]
    exact Bornology.isBounded_empty
  · have hsub : Metric.closedBall p R₀ ⊆ Metric.ball p R := Metric.closedBall_subset_ball hR
    exact ((isCompact_closedBall p R₀).image_of_continuousOn (hu.mono hsub)).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)

/-- Distance-cutoff scale parameter `K(R, μ) = (1 + μ R) / R²`. -/
def cutoffScale (R μ : ℝ) : ℝ :=
  (1 + μ * R) / R ^ 2

theorem cutoffScale_def (R μ : ℝ) : cutoffScale R μ = (1 + μ * R) / R ^ 2 := by
  rfl

/-- Combined geometric-analytic scale parameter
`Λ(R, μ, κ, σ_h) = K(R, μ) + (n - 1) κ² + n σ_h²`. -/
def geomAnalyticScale (n : ℕ) (R μ κ σh : ℝ) : ℝ :=
  cutoffScale R μ + ((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2

theorem geomAnalyticScale_def (n : ℕ) (R μ κ σh : ℝ) :
    geomAnalyticScale n R μ κ σh =
      cutoffScale R μ + ((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2 := by
  rfl

/-- Strict positivity `0 < K(R, μ)` for `0 < R` and `0 ≤ μ`. -/
theorem cutoffScale_pos {R μ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) : 0 < cutoffScale R μ := by
  rw [cutoffScale_def]
  exact div_pos (by nlinarith) (sq_pos_of_pos hR)

/-- Lower bound `K(R, μ) ≤ Λ(R, μ, κ, σ_h)` for `1 ≤ n`. -/
theorem cutoffScale_le_geomAnalyticScale {n : ℕ} (hn : 1 ≤ n) (R μ κ σh : ℝ) :
    cutoffScale R μ ≤ geomAnalyticScale n R μ κ σh := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : 0 ≤ ((n : ℝ) - 1) * κ ^ 2 := mul_nonneg hn1 (sq_nonneg κ)
  have h2 : 0 ≤ (n : ℝ) * σh ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg σh)
  rw [geomAnalyticScale_def]
  linarith

/-- Strict positivity `0 < Λ(R, μ, κ, σ_h)` for `2 ≤ n`, `0 < R`, and `0 ≤ μ`. -/
theorem geomAnalyticScale_pos {n : ℕ} {R μ κ σh : ℝ} (hn : 2 ≤ n) (hR : 0 < R) (hμ : 0 ≤ μ) :
    0 < geomAnalyticScale n R μ κ σh :=
  lt_of_lt_of_le (cutoffScale_pos hR hμ) (cutoffScale_le_geomAnalyticScale (by omega) R μ κ σh)

/-- Antitonicity `K(R, μ) ≤ K(R₀, μ)` for `0 < R₀ ≤ R` and `0 ≤ μ`. -/
theorem cutoffScale_le_of_le {R₀ R μ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ R) (hμ : 0 ≤ μ) :
    cutoffScale R μ ≤ cutoffScale R₀ μ := by
  have hR_pos : 0 < R := hR₀.trans_le hR
  have hsplit : ∀ r : ℝ, r ≠ 0 → cutoffScale r μ = 1 / r ^ 2 + μ / r := fun r hr ↦ by
    rw [cutoffScale_def]; field_simp [hr]
  rw [hsplit R hR_pos.ne', hsplit R₀ hR₀.ne']
  have h1 : 1 / R ^ 2 ≤ 1 / R₀ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hR₀) (pow_le_pow_left₀ hR₀.le hR 2)
  have h2 : μ / R ≤ μ / R₀ := div_le_div_of_nonneg_left hμ hR₀ hR
  linarith

/-- Continuity of `R₀ ↦ cutoffScale R₀ μ` away from `0`. -/
theorem continuousAt_cutoffScale {R : ℝ} (hR : R ≠ 0) (μ : ℝ) :
    ContinuousAt (fun R₀ ↦ cutoffScale R₀ μ) R := by
  rw [show (fun R₀ ↦ cutoffScale R₀ μ) = fun R₀ : ℝ ↦ (1 + μ * R₀) / R₀ ^ 2 from
    funext fun R₀ ↦ cutoffScale_def R₀ μ]
  exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
    (continuousAt_id.pow 2) (pow_ne_zero 2 hR)

/-- Continuity of `R₀ ↦ geomAnalyticScale n R₀ μ κ σh` away from `0`. -/
theorem continuousAt_geomAnalyticScale (n : ℕ) {R : ℝ} (hR : R ≠ 0) (μ κ σh : ℝ) :
    ContinuousAt (fun R₀ ↦ geomAnalyticScale n R₀ μ κ σh) R := by
  rw [show (fun R₀ ↦ geomAnalyticScale n R₀ μ κ σh) =
      fun R₀ : ℝ ↦ cutoffScale R₀ μ + ((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2 from
    funext fun R₀ ↦ geomAnalyticScale_def n R₀ μ κ σh]
  exact ((continuousAt_cutoffScale hR μ).add continuousAt_const).add continuousAt_const

/-- Left-hand limit `geomAnalyticScale n R₀ μ κ σh → geomAnalyticScale n R μ κ σh` as `R₀ → R⁻`
for `0 < R`. -/
theorem tendsto_geomAnalyticScale_nhdsLT (n : ℕ) {R : ℝ} (hR : 0 < R) (μ κ σh : ℝ) :
    Tendsto (fun R₀ ↦ geomAnalyticScale n R₀ μ κ σh) (𝓝[<] R)
      (𝓝 (geomAnalyticScale n R μ κ σh)) :=
  (continuousAt_geomAnalyticScale n hR.ne' μ κ σh).continuousWithinAt

end ScaleParameters

end Papers.arxiv_2610_24745
