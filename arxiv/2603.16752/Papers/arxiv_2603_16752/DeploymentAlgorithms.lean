module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Caelenberg, Akylas
   Stratigakos, Elina Spyrou, "Constructing Deployment Scenarios for Reserve Deliverability via
   Adaptive Robust Optimization", arXiv:2603.16752, https://arxiv.org/abs/2603.16752. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16752.AdaptiveRobustReformulation
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Basic.Real.Sign

/-!
# Extreme Deployment Scenarios, Alternating Direction Method, and CCG Convergence

Nodal marginal quantile allocation factors, Euclidean metric projection onto $\mathcal{U}$,
closed-form two-vertex box maximization for ADM initialization, ADM monotone ascent, limit
convergence, coordinatewise KKT stationarity, multi-start dominance over extreme scenarios, and
CCG bounds, strict vertex insertion, and finite termination, formalized in Lean with standard
Lean axioms.

## Main declarations

- `nodalQuantileUp`, `nodalQuantileDown`, `allocFactorUp`, `allocFactorDown`, `rawExtScenarioUp`,
  `rawExtScenarioDown`, `sum_allocFactorUp_eq_one`, `sum_allocFactorDown_eq_one`,
  `sum_rawExtScenarioUp_eq_reqResUp`, `sum_rawExtScenarioDown_eq_reqResDown`.
- `projectOntoUncertaintySet`, `projectOntoUncertaintySet_mem`, `projectOntoUncertaintySet_eq_self`,
  `projectOntoUncertaintySet_variational`, `extScenarioUp`, `extScenarioDown`, `extScenarios`,
  `extScenarioUp_mem_uncertaintySet`, `extScenarioDown_mem_uncertaintySet`.
- `initVertexPos`, `initVertexNeg`, `initVertexPaper`, `initVertexPos_mem_uncertaintyBox`,
  `initVertexNeg_mem_uncertaintyBox`, `initVertexPaper_mem_uncertaintyBox`,
  `abs_flow_sub_le_max_initVertices`, `initVertexPaper_optimal_of_midpoint`,
  `initVertexPaper_optimal_iff_of_ne_zero`, `exists_counterexample_initVertexPaper`.
- `AdmRun`, `admLb`, `admUb`, `admApproxVal`, `exists_admRun`, `admLb_le_admUb`,
  `admUb_le_admLb_succ`, `admUb_le_worstCaseRtValue`, `adm_tendsto_limit`,
  `adm_coordinatewise_max_of_eq`, `adm_variational_stationarity_of_eq`,
  `rtValue_init_le_admApproxVal`, `multiStartAdm_dominates_ext`.
- `CcgState`, `ccgStepLiteral`, `ccgStepLiteral_fixed_point_at_zero`, `CcgRun`,
  `exists_isMasterOptimal_of_daNonempty`, `exists_ccgRun`, `ccg_lower_bound`, `ccg_upper_bound`,
  `ccg_optimal_of_worstCase_le_eta`, `ccg_xiWc_notMem_of_eta_lt`, `ccg_finite_termination`.

## Source correspondence

From `main.tex` (`arXiv:2603.16752v3`):
- Section III-B: nodal allocation factors and Euclidean projection onto $\mathcal{U}$.
- Section III-C: CCG, ADM,
  and box-maximization initialization.

## Formalization Notes

1. **Two-vertex box maximization**: Across asymmetric boxes,
   $\max_{\boldsymbol{\xi} \in \mathcal{U}^{\mathrm{box}}} |\dot{f}^e_\ell -
   \mathbf{M}_\ell \boldsymbol{\xi}|$ is attained over `initVertexPos` and `initVertexNeg`; for
   $\dot{f}^e_\ell \ne 0$, the single-vertex formula holds iff $\mathbf{M}_\ell \boldsymbol{\xi}$
   is constant on $\mathcal{U}^{\mathrm{box}}$ or $\dot{f}^e_\ell$ lies on the same side of the
   box-midpoint flow as of $0$ (`initVertexPaper_optimal_iff_of_ne_zero`), failing on
   $\mathcal{U}^{\mathrm{box}} = [0, 5]$, $\dot{f}^e_\ell = 1$
   (`exists_counterexample_initVertexPaper`).
2. **Strict gap guard in CCG**: Algorithm 1 pairs
   $\texttt{UB} - \texttt{LB} \ge 0$ with vertex insertion only on
   $\tilde{Q}(\dot{\mathbf{x}}_j) > 0$, creating an infinite fixed point at
   $\texttt{UB} = \texttt{LB} = 0$ (`ccgStepLiteral_fixed_point_at_zero`); replacing the guard
   with $\texttt{UB} > \texttt{LB}$ terminates at global ARO optimality
   (`ccg_optimal_of_worstCase_le_eta`, `ccg_finite_termination`).
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2603_16752

/-! ### Extreme Deployment Scenarios from Marginal Quantiles -/

/-- Nodal upward forecast error quantile $q_{(1 + \alpha)/2}(\{\hat{\xi}_{j, k}\}_{k \in K})$. -/
@[expose] def nodalQuantileUp {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (j : N) : ℝ := empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 + fc.reliability) / 2)

/-- Definitional unfolding of `nodalQuantileUp`. -/
lemma nodalQuantileUp_def {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (j : N) : nodalQuantileUp fc j =
      empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 + fc.reliability) / 2) := rfl

/-- Coordinate evaluation of `nodalQuantileUp`. -/
@[simp, grind =] lemma nodalQuantileUp_apply {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) : nodalQuantileUp fc j =
      empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 + fc.reliability) / 2) := rfl

/-- Nodal downward quantile $q_{(1 - \alpha)/2}(\{\hat{\xi}_{j, k}\}_{k \in K})$. -/
@[expose] def nodalQuantileDown {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (j : N) : ℝ := empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 - fc.reliability) / 2)

/-- Definitional unfolding of `nodalQuantileDown`. -/
lemma nodalQuantileDown_def {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (j : N) : nodalQuantileDown fc j =
      empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 - fc.reliability) / 2) := rfl

/-- Coordinate evaluation of `nodalQuantileDown`. -/
@[simp, grind =] lemma nodalQuantileDown_apply {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) : nodalQuantileDown fc j =
      empiricalQuantile (fun k ↦ fc.scenarios k j) ((1 - fc.reliability) / 2) := rfl

/-- Upward nodal allocation factor $e^+_j$. -/
@[expose] def allocFactorUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) : ℝ := nodalQuantileUp fc j / ∑ n, nodalQuantileUp fc n

/-- Definitional unfolding of `allocFactorUp`. -/
lemma allocFactorUp_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (j : N) : allocFactorUp fc j = nodalQuantileUp fc j / ∑ n, nodalQuantileUp fc n := rfl

/-- Coordinate evaluation of `allocFactorUp`. -/
@[simp, grind =] lemma allocFactorUp_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) :
    allocFactorUp fc j = nodalQuantileUp fc j / ∑ n, nodalQuantileUp fc n := rfl

/-- Downward nodal allocation factor $e^-_j$. -/
@[expose] def allocFactorDown {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) : ℝ := nodalQuantileDown fc j / ∑ n, nodalQuantileDown fc n

/-- Definitional unfolding of `allocFactorDown`. -/
lemma allocFactorDown_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) :
    allocFactorDown fc j = nodalQuantileDown fc j / ∑ n, nodalQuantileDown fc n := rfl

/-- Coordinate evaluation of `allocFactorDown`. -/
@[simp, grind =] lemma allocFactorDown_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (j : N) :
    allocFactorDown fc j = nodalQuantileDown fc j / ∑ n, nodalQuantileDown fc n := rfl

/-- Unprojected upward extreme deployment scenario $\xi^+_n = \hat{\rho}^+ \cdot e^+_n$. -/
@[expose] def rawExtScenarioUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) : ℝ := reqResUp fc * allocFactorUp fc n

/-- Definitional unfolding of `rawExtScenarioUp`. -/
lemma rawExtScenarioUp_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) :
    rawExtScenarioUp fc n = reqResUp fc * allocFactorUp fc n := rfl

/-- Coordinate evaluation of `rawExtScenarioUp`. -/
@[simp, grind =] lemma rawExtScenarioUp_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) :
    rawExtScenarioUp fc n = reqResUp fc * allocFactorUp fc n := rfl

/-- Unprojected downward extreme deployment scenario $\xi^-_n = \hat{\rho}^- \cdot e^-_n$. -/
@[expose] def rawExtScenarioDown {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) : ℝ := reqResDown fc * allocFactorDown fc n

/-- Definitional unfolding of `rawExtScenarioDown`. -/
lemma rawExtScenarioDown_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) :
    rawExtScenarioDown fc n = reqResDown fc * allocFactorDown fc n := rfl

/-- Coordinate evaluation of `rawExtScenarioDown`. -/
@[simp, grind =] lemma rawExtScenarioDown_apply {N K : Type*} [Fintype N] [Fintype K]
    [Nonempty K] (fc : DemandForecast N K) (n : N) :
    rawExtScenarioDown fc n = reqResDown fc * allocFactorDown fc n := rfl

/-- When upward nodal quantiles have nonzero sum, upward allocation factors sum to `1`. -/
theorem sum_allocFactorUp_eq_one {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (hsum : (∑ n, nodalQuantileUp fc n) ≠ 0) :
    (∑ j, allocFactorUp fc j) = 1 := by
  simp only [allocFactorUp_apply fc, ← Finset.sum_div]; exact div_self hsum

/-- When downward nodal quantiles have nonzero sum, downward allocation factors sum to `1`. -/
theorem sum_allocFactorDown_eq_one {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (hsum : (∑ n, nodalQuantileDown fc n) ≠ 0) :
    (∑ j, allocFactorDown fc j) = 1 := by
  simp only [allocFactorDown_apply fc, ← Finset.sum_div]; exact div_self hsum

/-- When upward nodal quantiles have nonzero sum, `rawExtScenarioUp fc` sums to $\hat{\rho}^+$. -/
theorem sum_rawExtScenarioUp_eq_reqResUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (hsum : (∑ n, nodalQuantileUp fc n) ≠ 0) :
    (∑ n, rawExtScenarioUp fc n) = reqResUp fc := by
  simp only [rawExtScenarioUp_apply, ← Finset.mul_sum, sum_allocFactorUp_eq_one fc hsum, mul_one]

/-- When downward quantiles have nonzero sum, `rawExtScenarioDown fc` sums to $\hat{\rho}^-$. -/
theorem sum_rawExtScenarioDown_eq_reqResDown {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (hsum : (∑ n, nodalQuantileDown fc n) ≠ 0) :
    (∑ n, rawExtScenarioDown fc n) = reqResDown fc := by
  simp only [rawExtScenarioDown_apply, ← Finset.mul_sum, sum_allocFactorDown_eq_one fc hsum,
    mul_one]

/-! ### Euclidean Metric Projection onto the Uncertainty Set -/

private lemma mem_toLp_uncertaintySet_iff {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    {fc : DemandForecast N K} {z : EuclideanSpace ℝ N} :
    z ∈ (WithLp.toLp 2 '' uncertaintySet fc) ↔ WithLp.ofLp z ∈ uncertaintySet fc :=
  ⟨fun ⟨_, hξ, hEq⟩ ↦ hEq ▸ hξ, fun hz ↦ ⟨WithLp.ofLp z, hz, rfl⟩⟩

/-- Euclidean metric projection of `ξ : N → ℝ` onto `uncertaintySet fc`. -/
@[expose] def projectOntoUncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (ξ : N → ℝ) : N → ℝ := WithLp.ofLp (GameTheory.hilbertProjection
      (WithLp.toLp 2 '' uncertaintySet fc) ((uncertaintySet_nonempty fc h0 h1).image _)
      ((isCompact_uncertaintySet fc).image (PiLp.continuous_toLp 2 _)).isComplete
      ((convex_uncertaintySet fc).linear_image
        (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap) (WithLp.toLp 2 ξ))

/-- Definitional unfolding of `projectOntoUncertaintySet`. -/
lemma projectOntoUncertaintySet_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) (ξ : N → ℝ) :
    projectOntoUncertaintySet fc h0 h1 ξ = WithLp.ofLp (GameTheory.hilbertProjection
      (WithLp.toLp 2 '' uncertaintySet fc) ((uncertaintySet_nonempty fc h0 h1).image _)
      ((isCompact_uncertaintySet fc).image (PiLp.continuous_toLp 2 _)).isComplete
      ((convex_uncertaintySet fc).linear_image
        (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap) (WithLp.toLp 2 ξ)) := rfl

/-- Coordinate evaluation of `projectOntoUncertaintySet`. -/
@[simp, grind =] lemma projectOntoUncertaintySet_apply {N K : Type*} [Fintype N] [Fintype K]
    [Nonempty K] (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (ξ : N → ℝ) (n : N) : projectOntoUncertaintySet fc h0 h1 ξ n = (GameTheory.hilbertProjection
      (WithLp.toLp 2 '' uncertaintySet fc) ((uncertaintySet_nonempty fc h0 h1).image _)
      ((isCompact_uncertaintySet fc).image (PiLp.continuous_toLp 2 _)).isComplete
      ((convex_uncertaintySet fc).linear_image
        (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap) (WithLp.toLp 2 ξ)) n := rfl

/-- The Euclidean projection `projectOntoUncertaintySet fc h0 h1 ξ` lies in `uncertaintySet fc`. -/
theorem projectOntoUncertaintySet_mem {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (ξ : N → ℝ) : projectOntoUncertaintySet fc h0 h1 ξ ∈ uncertaintySet fc := by
  rw [projectOntoUncertaintySet_def fc h0 h1 ξ]
  exact mem_toLp_uncertaintySet_iff.mp (GameTheory.hilbertProjection_mem _ _ _ _ _)

/-- Points already in `uncertaintySet fc` are fixed by `projectOntoUncertaintySet`. -/
theorem projectOntoUncertaintySet_eq_self {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    {ξ : N → ℝ} (hξ : ξ ∈ uncertaintySet fc) : projectOntoUncertaintySet fc h0 h1 ξ = ξ :=
  congrArg WithLp.ofLp (GameTheory.hilbertProjection_eq_self
    ((uncertaintySet_nonempty fc h0 h1).image _)
    ((isCompact_uncertaintySet fc).image (PiLp.continuous_toLp 2 _)).isComplete
    ((convex_uncertaintySet fc).linear_image
      (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap) ⟨ξ, hξ, rfl⟩)

/-- Variational characterization of `projectOntoUncertaintySet` over `uncertaintySet fc`. -/
theorem projectOntoUncertaintySet_variational {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (ξ : N → ℝ) {η : N → ℝ} (hη : η ∈ uncertaintySet fc) :
    ∑ n, (ξ n - projectOntoUncertaintySet fc h0 h1 ξ n) *
      (η n - projectOntoUncertaintySet fc h0 h1 ξ n) ≤ 0 := by
  have hvi := GameTheory.inner_hilbertProjection_le_zero
    ((uncertaintySet_nonempty fc h0 h1).image _)
    ((isCompact_uncertaintySet fc).image (PiLp.continuous_toLp 2 _)).isComplete
    ((convex_uncertaintySet fc).linear_image
      (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap) (WithLp.toLp 2 ξ) ⟨η, hη, rfl⟩
  simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hvi

/-- Projected upward extreme deployment scenario $\boldsymbol{\xi}^+ \in \mathcal{U}$. -/
@[expose] def extScenarioUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) : N → ℝ :=
  projectOntoUncertaintySet fc h0 h1 (rawExtScenarioUp fc)

/-- Definitional unfolding of `extScenarioUp`. -/
lemma extScenarioUp_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    extScenarioUp fc h0 h1 = projectOntoUncertaintySet fc h0 h1 (rawExtScenarioUp fc) := rfl

/-- Coordinate evaluation of `extScenarioUp`. -/
@[simp, grind =] lemma extScenarioUp_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) (n : N) :
    extScenarioUp fc h0 h1 n = projectOntoUncertaintySet fc h0 h1 (rawExtScenarioUp fc) n := rfl

/-- Projected downward extreme deployment scenario $\boldsymbol{\xi}^- \in \mathcal{U}$. -/
@[expose] def extScenarioDown {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) : N → ℝ :=
  projectOntoUncertaintySet fc h0 h1 (rawExtScenarioDown fc)

/-- Definitional unfolding of `extScenarioDown`. -/
lemma extScenarioDown_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    extScenarioDown fc h0 h1 = projectOntoUncertaintySet fc h0 h1 (rawExtScenarioDown fc) := rfl

/-- Coordinate evaluation of `extScenarioDown`. -/
@[simp, grind =] lemma extScenarioDown_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) (n : N) :
    extScenarioDown fc h0 h1 n = projectOntoUncertaintySet fc h0 h1 (rawExtScenarioDown fc) n := rfl

/-- Pair of projected extreme deployment scenarios $\{\boldsymbol{\xi}^+, \boldsymbol{\xi}^-\}$. -/
@[expose] def extScenarios {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) : Set (N → ℝ) :=
  {extScenarioUp fc h0 h1, extScenarioDown fc h0 h1}

/-- Definitional unfolding of `extScenarios`. -/
lemma extScenarios_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K] (fc : DemandForecast N K)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    extScenarios fc h0 h1 = {extScenarioUp fc h0 h1, extScenarioDown fc h0 h1} := rfl

/-- Membership characterization for `extScenarios`. -/
@[simp, grind =] lemma mem_extScenarios_iff {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    {fc : DemandForecast N K} {h0 : 0 < fc.reliability} {h1 : fc.reliability < 1} {ξ : N → ℝ} :
    ξ ∈ extScenarios fc h0 h1 ↔ ξ = extScenarioUp fc h0 h1 ∨ ξ = extScenarioDown fc h0 h1 :=
  Iff.rfl

/-- `extScenarioUp fc h0 h1` belongs to `uncertaintySet fc`. -/
theorem extScenarioUp_mem_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    extScenarioUp fc h0 h1 ∈ uncertaintySet fc :=
  projectOntoUncertaintySet_mem fc h0 h1 (rawExtScenarioUp fc)

/-- `extScenarioDown fc h0 h1` belongs to `uncertaintySet fc`. -/
theorem extScenarioDown_mem_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    extScenarioDown fc h0 h1 ∈ uncertaintySet fc :=
  projectOntoUncertaintySet_mem fc h0 h1 (rawExtScenarioDown fc)

/-! ### Closed-Form Two-Vertex Box Maximization for ADM Initialization -/

/-- Box vertex minimizing $\mathbf{M}_\ell \boldsymbol{\xi}$ over $\mathcal{U}^{\mathrm{box}}$. -/
@[expose] def initVertexPos {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) : N → ℝ :=
  fun j ↦ if grid.ptdf l j < 0 then boxUpper fc j else boxLower fc j

/-- Definitional unfolding of `initVertexPos`. -/
lemma initVertexPos_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) :
    initVertexPos grid fc l =
      fun j ↦ if grid.ptdf l j < 0 then boxUpper fc j else boxLower fc j := rfl

/-- Coordinate evaluation of `initVertexPos`. -/
@[simp, grind =] lemma initVertexPos_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) (j : N) :
    initVertexPos grid fc l j = if grid.ptdf l j < 0 then boxUpper fc j else boxLower fc j := rfl

/-- Box vertex maximizing $\mathbf{M}_\ell \boldsymbol{\xi}$ over $\mathcal{U}^{\mathrm{box}}$. -/
@[expose] def initVertexNeg {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) : N → ℝ :=
  fun j ↦ if 0 < grid.ptdf l j then boxUpper fc j else boxLower fc j

/-- Definitional unfolding of `initVertexNeg`. -/
lemma initVertexNeg_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) :
    initVertexNeg grid fc l =
      fun j ↦ if 0 < grid.ptdf l j then boxUpper fc j else boxLower fc j := rfl

/-- Coordinate evaluation of `initVertexNeg`. -/
@[simp, grind =] lemma initVertexNeg_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) (j : N) :
    initVertexNeg grid fc l j = if 0 < grid.ptdf l j then boxUpper fc j else boxLower fc j := rfl

/-- Single-vertex box initialization choosing `boxUpper fc j` on negative signed sensitivity. -/
@[expose] def initVertexPaper {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G)
    (l : L) : N → ℝ :=
  fun j ↦
    if Real.sign (daFlow grid fc x l) * grid.ptdf l j < 0 then boxUpper fc j else boxLower fc j

/-- Definitional unfolding of `initVertexPaper`. -/
lemma initVertexPaper_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) : initVertexPaper grid fc x l = fun j ↦
      if Real.sign (daFlow grid fc x l) * grid.ptdf l j < 0 then boxUpper fc j
      else boxLower fc j := rfl

/-- Coordinate evaluation of `initVertexPaper`. -/
@[simp, grind =] lemma initVertexPaper_apply {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) (j : N) : initVertexPaper grid fc x l j =
      if Real.sign (daFlow grid fc x l) * grid.ptdf l j < 0 then boxUpper fc j
      else boxLower fc j := rfl

private lemma ite_box_mem_uncertaintyBox {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (p : N → Prop) [DecidablePred p] :
    (fun j ↦ if p j then boxUpper fc j else boxLower fc j) ∈ uncertaintyBox fc := by
  rw [mem_uncertaintyBox_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only <;> split_ifs <;>
    first | exact le_rfl | exact boxLower_le_boxUpper fc j

/-- `initVertexPos grid fc l` belongs to `uncertaintyBox fc`. -/
theorem initVertexPos_mem_uncertaintyBox {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) :
    initVertexPos grid fc l ∈ uncertaintyBox fc :=
  ite_box_mem_uncertaintyBox fc (fun j ↦ grid.ptdf l j < 0)

/-- `initVertexNeg grid fc l` belongs to `uncertaintyBox fc`. -/
theorem initVertexNeg_mem_uncertaintyBox {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L) :
    initVertexNeg grid fc l ∈ uncertaintyBox fc :=
  ite_box_mem_uncertaintyBox fc (fun j ↦ 0 < grid.ptdf l j)

/-- `initVertexPaper grid fc x l` belongs to `uncertaintyBox fc`. -/
theorem initVertexPaper_mem_uncertaintyBox {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) : initVertexPaper grid fc x l ∈ uncertaintyBox fc :=
  ite_box_mem_uncertaintyBox fc (fun j ↦ Real.sign (daFlow grid fc x l) * grid.ptdf l j < 0)

private lemma ptdf_initVertexPos_le {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L)
    {ξ : N → ℝ} (hξ : ξ ∈ uncertaintyBox fc) :
    (grid.ptdf *ᵥ initVertexPos grid fc l) l ≤ (grid.ptdf *ᵥ ξ) l := by
  rw [mem_uncertaintyBox_iff] at hξ; refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [initVertexPos_apply]; split_ifs with h
  · exact mul_le_mul_of_nonpos_left (hξ.2 j) h.le
  · exact mul_le_mul_of_nonneg_left (hξ.1 j) (not_lt.mp h)

private lemma ptdf_le_initVertexNeg {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (l : L)
    {ξ : N → ℝ} (hξ : ξ ∈ uncertaintyBox fc) :
    (grid.ptdf *ᵥ ξ) l ≤ (grid.ptdf *ᵥ initVertexNeg grid fc l) l := by
  rw [mem_uncertaintyBox_iff] at hξ; refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [initVertexNeg_apply]; split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hξ.2 j) h.le
  · exact mul_le_mul_of_nonpos_left (hξ.1 j) (not_lt.mp h)

/-- Two-vertex box bound on $|\dot{f}^e_\ell - \mathbf{M}_\ell \boldsymbol{\xi}|$. -/
theorem abs_flow_sub_le_max_initVertices {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) {ξ : N → ℝ} (hξ : ξ ∈ uncertaintyBox fc) :
    |daFlow grid fc x l - (grid.ptdf *ᵥ ξ) l| ≤
      max |daFlow grid fc x l - (grid.ptdf *ᵥ initVertexPos grid fc l) l|
        |daFlow grid fc x l - (grid.ptdf *ᵥ initVertexNeg grid fc l) l| := by
  have h1 := ptdf_initVertexPos_le grid fc l hξ; have h2 := ptdf_le_initVertexNeg grid fc l hξ
  rw [abs_le]; constructor
  · exact neg_le.mp ((by linarith : -(daFlow grid fc x l - (grid.ptdf *ᵥ ξ) l) ≤
      -(daFlow grid fc x l - (grid.ptdf *ᵥ initVertexNeg grid fc l) l)).trans
      ((neg_le_abs _).trans (le_max_right _ _)))
  · exact (by linarith : daFlow grid fc x l - (grid.ptdf *ᵥ ξ) l ≤
      daFlow grid fc x l - (grid.ptdf *ᵥ initVertexPos grid fc l) l).trans
      ((le_abs_self _).trans (le_max_left _ _))

private lemma ptdf_initVertexPaper_of_pos {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) (hpos : 0 < daFlow grid fc x l) :
    (grid.ptdf *ᵥ initVertexPaper grid fc x l) l = (grid.ptdf *ᵥ initVertexPos grid fc l) l := by
  simp only [Matrix.mulVec, dotProduct, initVertexPaper_apply, initVertexPos_apply,
    Real.sign_of_pos hpos, one_mul]

private lemma ptdf_initVertexPaper_of_neg {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (l : L) (hneg : daFlow grid fc x l < 0) :
    (grid.ptdf *ᵥ initVertexPaper grid fc x l) l = (grid.ptdf *ᵥ initVertexNeg grid fc l) l := by
  simp only [Matrix.mulVec, dotProduct, initVertexPaper_apply, initVertexNeg_apply,
    Real.sign_of_neg hneg, neg_one_mul, neg_lt_zero]

private lemma abs_sub_le_abs_sub_of_le {f a b : ℝ} (hab : a ≤ b) :
    |f - b| ≤ |f - a| ↔ a = b ∨ (a + b) / 2 ≤ f := by
  rw [← sq_le_sq, ← sub_nonneg,
    show (f - a) ^ 2 - (f - b) ^ 2 = (b - a) * (2 * f - (a + b)) by ring]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.mpr hlt)]
    exact ⟨fun h ↦ Or.inr (by linarith),
      fun h ↦ h.elim (fun e ↦ False.elim (hlt.ne e)) (fun hm ↦ by linarith)⟩

private lemma abs_sub_le_abs_sub_of_le' {f a b : ℝ} (hab : a ≤ b) :
    |f - a| ≤ |f - b| ↔ a = b ∨ f ≤ (a + b) / 2 := by
  rw [← sq_le_sq, ← sub_nonneg,
    show (f - b) ^ 2 - (f - a) ^ 2 = (b - a) * (a + b - 2 * f) by ring]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.mpr hlt)]
    exact ⟨fun h ↦ Or.inr (by linarith),
      fun h ↦ h.elim (fun e ↦ False.elim (hlt.ne e)) (fun hm ↦ by linarith)⟩

/-- Sufficient midpoint condition for `initVertexPaper` to attain the box maximum. -/
theorem initVertexPaper_optimal_of_midpoint {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) (l : L)
    (hMid :
      (0 < daFlow grid fc x l ∧ ((grid.ptdf *ᵥ initVertexPos grid fc l) l +
        (grid.ptdf *ᵥ initVertexNeg grid fc l) l) / 2 ≤ daFlow grid fc x l) ∨
      (daFlow grid fc x l < 0 ∧ daFlow grid fc x l ≤ ((grid.ptdf *ᵥ initVertexPos grid fc l) l +
        (grid.ptdf *ᵥ initVertexNeg grid fc l) l) / 2)) :
    ∀ ξ ∈ uncertaintyBox fc,
      |daFlow grid fc x l - (grid.ptdf *ᵥ ξ) l| ≤
        |daFlow grid fc x l - (grid.ptdf *ᵥ initVertexPaper grid fc x l) l| := by
  have hab := ptdf_initVertexPos_le grid fc l (initVertexNeg_mem_uncertaintyBox grid fc l)
  intro ξ hξ; have hbox := abs_flow_sub_le_max_initVertices grid fc x l hξ
  rcases hMid with ⟨hpos, hm⟩ | ⟨hneg, hm⟩
  · rw [ptdf_initVertexPaper_of_pos grid fc x l hpos]
    exact hbox.trans (max_le le_rfl ((abs_sub_le_abs_sub_of_le hab).mpr (Or.inr hm)))
  · rw [ptdf_initVertexPaper_of_neg grid fc x l hneg]
    exact hbox.trans (max_le ((abs_sub_le_abs_sub_of_le' hab).mpr (Or.inr hm)) le_rfl)

/-- Characterization of `initVertexPaper` box optimality for $\dot{f}^e_\ell \ne 0$. -/
theorem initVertexPaper_optimal_iff_of_ne_zero {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) (l : L)
    (hne : daFlow grid fc x l ≠ 0) :
    (∀ ξ ∈ uncertaintyBox fc,
      |daFlow grid fc x l - (grid.ptdf *ᵥ ξ) l| ≤
        |daFlow grid fc x l - (grid.ptdf *ᵥ initVertexPaper grid fc x l) l|) ↔
      (grid.ptdf *ᵥ initVertexPos grid fc l) l = (grid.ptdf *ᵥ initVertexNeg grid fc l) l ∨
      (0 < daFlow grid fc x l ∧ ((grid.ptdf *ᵥ initVertexPos grid fc l) l +
        (grid.ptdf *ᵥ initVertexNeg grid fc l) l) / 2 ≤ daFlow grid fc x l) ∨
      (daFlow grid fc x l < 0 ∧ daFlow grid fc x l ≤ ((grid.ptdf *ᵥ initVertexPos grid fc l) l +
        (grid.ptdf *ᵥ initVertexNeg grid fc l) l) / 2) := by
  have hab := ptdf_initVertexPos_le grid fc l (initVertexNeg_mem_uncertaintyBox grid fc l)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨fun hmax ↦ ?_, ?_⟩
    · have hle := hmax (initVertexPos grid fc l) (initVertexPos_mem_uncertaintyBox grid fc l)
      rw [ptdf_initVertexPaper_of_neg grid fc x l hneg, abs_sub_le_abs_sub_of_le' hab] at hle
      exact hle.elim Or.inl fun hm ↦ Or.inr (Or.inr ⟨hneg, hm⟩)
    · rintro (heq | ⟨hpos', _⟩ | hm)
      · intro ξ hξ; rw [ptdf_initVertexPaper_of_neg grid fc x l hneg]
        exact (abs_flow_sub_le_max_initVertices grid fc x l hξ).trans (by rw [heq, max_self])
      · exact False.elim (hneg.asymm hpos')
      · exact initVertexPaper_optimal_of_midpoint grid fc x l (Or.inr hm)
  · refine ⟨fun hmax ↦ ?_, ?_⟩
    · have hle := hmax (initVertexNeg grid fc l) (initVertexNeg_mem_uncertaintyBox grid fc l)
      rw [ptdf_initVertexPaper_of_pos grid fc x l hpos, abs_sub_le_abs_sub_of_le hab] at hle
      exact hle.elim Or.inl fun hm ↦ Or.inr (Or.inl ⟨hpos, hm⟩)
    · rintro (heq | hm | ⟨hneg', _⟩)
      · intro ξ hξ; rw [ptdf_initVertexPaper_of_pos grid fc x l hpos]
        exact (abs_flow_sub_le_max_initVertices grid fc x l hξ).trans (by rw [heq, max_self])
      · exact initVertexPaper_optimal_of_midpoint grid fc x l (Or.inl hm)
      · exact False.elim (hpos.asymm hneg')

/-- Counterexample showing `initVertexPaper` can fail to attain the box maximum. -/
theorem exists_counterexample_initVertexPaper :
    ∃ (grid : PowerGrid (Fin 1) (Fin 1) (Fin 1)) (fc : DemandForecast (Fin 1) (Fin 2))
      (x : DayAheadSchedule (Fin 1)) (ξ : Fin 1 → ℝ),
      0 < fc.reliability ∧ fc.reliability < 1 ∧ ξ ∈ uncertaintyBox fc ∧
      |daFlow grid fc x 0 - (grid.ptdf *ᵥ initVertexPaper grid fc x 0) 0| <
        |daFlow grid fc x 0 - (grid.ptdf *ᵥ ξ) 0| := by
  let grid : PowerGrid (Fin 1) (Fin 1) (Fin 1) :=
    { ptdf := Matrix.of ![![1]], genBus := Matrix.of ![![1]], lineMax := ![10], genMin := ![0],
      genMax := ![10], costEnergy := ![1], costResUp := ![1], costResDown := ![1],
      violPenaltyGenUp := fun _ ↦ 1000, violPenaltyGenDown := fun _ ↦ 1000,
      violPenaltyLineUp := fun _ ↦ 1000, violPenaltyLineDown := fun _ ↦ 1000 }
  let fc : DemandForecast (Fin 1) (Fin 2) :=
    { nominal := ![1], scenarios := ![ ![0], ![5] ], reliability := 1 / 2 }
  let x : DayAheadSchedule (Fin 1) := ⟨![2], ![5], ![5]⟩
  refine ⟨grid, fc, x, initVertexNeg grid fc 0, by norm_num, by norm_num,
    initVertexNeg_mem_uncertaintyBox grid fc 0, ?_⟩
  have hflow : daFlow grid fc x 0 = 1 := by
    simp [daFlow_apply, Matrix.mulVec, dotProduct, grid, fc, x]; norm_num
  have hboxLo : boxLower fc 0 = 0 := le_antisymm
    (Finset.inf'_le (fun k ↦ fc.scenarios k 0) (Finset.mem_univ (0 : Fin 2)))
    (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ by fin_cases k <;> norm_num [fc])
  have hboxHi : boxUpper fc 0 = 5 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by fin_cases k <;> norm_num [fc])
    (Finset.le_sup' (fun k ↦ fc.scenarios k 0) (Finset.mem_univ (1 : Fin 2)))
  have hPaper : (grid.ptdf *ᵥ initVertexPaper grid fc x 0) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, initVertexPaper_apply, hflow, Real.sign_one, one_mul,
      show grid.ptdf 0 0 = 1 from rfl]; split_ifs <;> linarith
  have hNeg : (grid.ptdf *ᵥ initVertexNeg grid fc 0) 0 = 5 := by
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, initVertexNeg_apply, show grid.ptdf 0 0 = 1 from rfl]
    split_ifs <;> linarith
  rw [hflow, hPaper, hNeg]; norm_num

/-! ### Alternating Direction Method (ADM) -/

/-- Trajectory of the Alternating Direction Method (ADM) for $Q(\dot{\mathbf{x}})$. -/
@[ext]
structure AdmRun {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) where
  /-- Sequence of uncertainty realizations $\boldsymbol{\xi}_l \in \mathcal{U}$. -/
  xi : ℕ → N → ℝ
  /-- Sequence of dual-feasible multipliers $\boldsymbol{\pi}_l$. -/
  pi : ℕ → DualMultipliers L G
  /-- Every iterate $\boldsymbol{\xi}_l$ belongs to `uncertaintySet fc`. -/
  xi_mem : ∀ l, xi l ∈ uncertaintySet fc
  /-- Every iterate $\boldsymbol{\pi}_l$ satisfies second-stage dual feasibility. -/
  pi_feas : ∀ l, IsRtDualFeasible grid (pi l)
  /-- Each $\boldsymbol{\pi}_l$ maximizes `rtDualObj grid fc x (xi l)`. -/
  pi_max : ∀ l π', IsRtDualFeasible grid π' →
    rtDualObj grid fc x (xi l) π' ≤ rtDualObj grid fc x (xi l) (pi l)
  /-- Each $\boldsymbol{\xi}_{l+1}$ maximizes `rtDualObj grid fc x · (pi l)`. -/
  xi_max : ∀ l ξ', ξ' ∈ uncertaintySet fc →
    rtDualObj grid fc x ξ' (pi l) ≤ rtDualObj grid fc x (xi (l + 1)) (pi l)

/-- ADM lower bound $\texttt{LB}^Q_l = L(\boldsymbol{\xi}_l, \boldsymbol{\pi}_l)$. -/
@[expose] def admLb {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : ℝ := rtDualObj grid fc x (run.xi l) (run.pi l)

/-- Definitional unfolding of `admLb`. -/
lemma admLb_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) :
    admLb run l = rtDualObj grid fc x (run.xi l) (run.pi l) := rfl

/-- Evaluation lemma for `admLb`. -/
@[simp, grind =] lemma admLb_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} (run : AdmRun grid fc x) (l : ℕ) :
    admLb run l = rtDualObj grid fc x (run.xi l) (run.pi l) := rfl

/-- ADM upper bound $\texttt{UB}^Q_l = L(\boldsymbol{\xi}_{l+1}, \boldsymbol{\pi}_l)$. -/
@[expose] def admUb {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : ℝ := rtDualObj grid fc x (run.xi (l + 1)) (run.pi l)

/-- Definitional unfolding of `admUb`. -/
lemma admUb_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) :
    admUb run l = rtDualObj grid fc x (run.xi (l + 1)) (run.pi l) := rfl

/-- Evaluation lemma for `admUb`. -/
@[simp, grind =] lemma admUb_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} (run : AdmRun grid fc x) (l : ℕ) :
    admUb run l = rtDualObj grid fc x (run.xi (l + 1)) (run.pi l) := rfl

/-- ADM midpoint approximation $\tilde{Q}_l(\dot{\mathbf{x}})$. -/
@[expose] def admApproxVal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : ℝ := (admUb run l + admLb run l) / 2

/-- Definitional unfolding of `admApproxVal`. -/
lemma admApproxVal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : admApproxVal run l = (admUb run l + admLb run l) / 2 := rfl

/-- Evaluation lemma for `admApproxVal`. -/
@[simp, grind =] lemma admApproxVal_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} (run : AdmRun grid fc x) (l : ℕ) :
    admApproxVal run l = (admUb run l + admLb run l) / 2 := rfl

private lemma continuous_rtDualObj_xi {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G)
    (π : DualMultipliers L G) : Continuous (fun ξ : N → ℝ ↦ rtDualObj grid fc x ξ π) := by
  simp only [rtDualObj_apply, aggError_apply, Matrix.mulVec, dotProduct]; fun_prop

private lemma rtValue_le_worstCaseRtValue_local {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    {ξ : N → ℝ} (hξ : ξ ∈ uncertaintySet fc) :
    rtValue grid fc x ξ ≤ worstCaseRtValue grid fc x := by
  rw [worstCaseRtValue_apply]
  exact le_csSup ((isCompact_uncertaintySet fc).image
    (continuous_rtValue grid fc x hviol)).bddAbove ⟨ξ, hξ, rfl⟩

/-- Existence of an ADM trajectory initialized at any point $\boldsymbol{\xi}_0 \in \mathcal{U}$. -/
theorem exists_admRun {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (ξ₀ : N → ℝ) (hξ₀ : ξ₀ ∈ uncertaintySet fc) :
    ∃ run : AdmRun grid fc x, run.xi 0 = ξ₀ := by
  have hPi : ∀ ξ, ∃ π, IsRtDualFeasible grid π ∧
      ∀ π', IsRtDualFeasible grid π' → rtDualObj grid fc x ξ π' ≤ rtDualObj grid fc x ξ π :=
    fun ξ ↦ let ⟨_, π, _, hπ, _⟩ := exists_isRtOptimal_and_isRtDualOptimal grid fc x ξ hviol
      ⟨π, hπ.1, hπ.2⟩
  have hXi : ∀ π, ∃ ξ' ∈ uncertaintySet fc,
      ∀ ξ ∈ uncertaintySet fc, rtDualObj grid fc x ξ π ≤ rtDualObj grid fc x ξ' π :=
    fun π ↦ (isCompact_uncertaintySet fc).exists_isMaxOn (uncertaintySet_nonempty fc h0 h1)
      (continuous_rtDualObj_xi grid fc x π).continuousOn
  let seq : ℕ → {ξ // ξ ∈ uncertaintySet fc} := Nat.rec ⟨ξ₀, hξ₀⟩ fun _ u ↦
    ⟨(hXi (hPi u.1).choose).choose, (hXi (hPi u.1).choose).choose_spec.1⟩
  exact ⟨⟨fun l ↦ (seq l).1, fun l ↦ (hPi (seq l).1).choose, fun l ↦ (seq l).2,
    fun l ↦ (hPi (seq l).1).choose_spec.1, fun l ↦ (hPi (seq l).1).choose_spec.2,
    fun l ↦ (hXi (hPi (seq l).1).choose).choose_spec.2⟩, rfl⟩

/-- First half of the ADM ascent step: $\texttt{LB}^Q_l \le \texttt{UB}^Q_l$. -/
theorem admLb_le_admUb {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : admLb run l ≤ admUb run l :=
  run.xi_max l (run.xi l) (run.xi_mem l)

/-- Second half of the ADM ascent step: $\texttt{UB}^Q_l \le \texttt{LB}^Q_{l+1}$. -/
theorem admUb_le_admLb_succ {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) (l : ℕ) : admUb run l ≤ admLb run (l + 1) :=
  run.pi_max (l + 1) (run.pi l) (run.pi_feas l)

/-- Every ADM upper bound $\texttt{UB}^Q_l$ is bounded above by $Q(\dot{\mathbf{x}})$. -/
theorem admUb_le_worstCaseRtValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : AdmRun grid fc x) (l : ℕ) :
    admUb run l ≤ worstCaseRtValue grid fc x :=
  (le_rtValue_of_isRtDualFeasible (run.pi_feas l)).trans
    (rtValue_le_worstCaseRtValue_local grid fc x hviol (run.xi_mem (l + 1)))

private lemma admLb_monotone {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) : Monotone (admLb run) :=
  monotone_nat_of_le_succ fun l ↦ (admLb_le_admUb run l).trans (admUb_le_admLb_succ run l)

private lemma admUb_monotone {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) : Monotone (admUb run) :=
  monotone_nat_of_le_succ fun l ↦ (admUb_le_admLb_succ run l).trans (admLb_le_admUb run (l + 1))

/-- Convergence of the ADM bounds and midpoint sequence to $L_{\lim} \le Q(\dot{\mathbf{x}})$. -/
theorem adm_tendsto_limit {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : AdmRun grid fc x) :
    ∃ L_lim : ℝ, L_lim ≤ worstCaseRtValue grid fc x ∧
      Filter.Tendsto (admLb run) Filter.atTop (𝓝 L_lim) ∧
      Filter.Tendsto (admUb run) Filter.atTop (𝓝 L_lim) ∧
      Filter.Tendsto (admApproxVal run) Filter.atTop (𝓝 L_lim) := by
  have hBddUb : BddAbove (Set.range (admUb run)) := ⟨worstCaseRtValue grid fc x,
    Set.forall_mem_range.mpr (admUb_le_worstCaseRtValue hviol run)⟩
  have hBddLb : BddAbove (Set.range (admLb run)) :=
    ⟨worstCaseRtValue grid fc x, Set.forall_mem_range.mpr fun l ↦
      (admLb_le_admUb run l).trans (admUb_le_worstCaseRtValue hviol run l)⟩
  have hSupEq : (⨆ l, admLb run l) = ⨆ l, admUb run l :=
    le_antisymm (ciSup_le fun l ↦ (admLb_le_admUb run l).trans (le_ciSup hBddUb l))
      (ciSup_le fun l ↦ (admUb_le_admLb_succ run l).trans (le_ciSup hBddLb (l + 1)))
  have hLimLb := tendsto_atTop_ciSup (admLb_monotone run) hBddLb
  have hLimUb := hSupEq ▸ tendsto_atTop_ciSup (admUb_monotone run) hBddUb
  have hAvg := (hLimUb.add hLimLb).div_const 2
  rw [show ((⨆ l, admLb run l) + ⨆ l, admLb run l) / 2 = ⨆ l, admLb run l by ring] at hAvg
  exact ⟨⨆ l, admLb run l, ciSup_le fun l ↦
    (admLb_le_admUb run l).trans (admUb_le_worstCaseRtValue hviol run l), hLimLb, hLimUb, hAvg⟩

/-- Coordinatewise saddle stationarity when $\texttt{UB}^Q_l = \texttt{LB}^Q_l$. -/
theorem adm_coordinatewise_max_of_eq {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) {l : ℕ} (heq : admUb run l = admLb run l) :
    (∀ π', IsRtDualFeasible grid π' →
      rtDualObj grid fc x (run.xi l) π' ≤ rtDualObj grid fc x (run.xi l) (run.pi l)) ∧
    (∀ ξ' ∈ uncertaintySet fc,
      rtDualObj grid fc x ξ' (run.pi l) ≤ rtDualObj grid fc x (run.xi l) (run.pi l)) :=
  ⟨run.pi_max l, fun ξ' hξ' ↦
    (run.xi_max l ξ' hξ').trans (le_of_eq (by simpa [admUb_apply, admLb_apply] using heq))⟩

private lemma rtDualObj_sub_eq_local {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (π : DualMultipliers L G) (ξ₁ ξ₂ : N → ℝ) :
    rtDualObj grid fc x ξ₁ π - rtDualObj grid fc x ξ₂ π =
      ∑ n : N, (π.balanceDual + ∑ l : L, (π.lineDualDown l - π.lineDualUp l) *
        grid.ptdf l n) * (ξ₁ n - ξ₂ n) := by
  simp only [rtDualObj_apply, aggError_apply, Matrix.mulVec, dotProduct]
  have hL : ∀ l : L,
      (π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - ∑ n, grid.ptdf l n * ξ₁ n) -
        π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - ∑ n, grid.ptdf l n * ξ₂ n)) +
      (π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + ∑ n, grid.ptdf l n * ξ₁ n) -
        π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + ∑ n, grid.ptdf l n * ξ₂ n)) =
      ∑ n : N, ((π.lineDualDown l - π.lineDualUp l) * grid.ptdf l n) * (ξ₁ n - ξ₂ n) := fun l ↦ by
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset N) = Finset.univ) fun n _ ↦
      show ((π.lineDualDown l - π.lineDualUp l) * grid.ptdf l n) * (ξ₁ n - ξ₂ n) =
        (π.lineDualDown l - π.lineDualUp l) * (grid.ptdf l n * ξ₁ n - grid.ptdf l n * ξ₂ n) by
      ring
    rw [hs, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [show ∀ a₁ b₁ c₁ d e a₂ b₂ c₂ : ℝ, (a₁ + b₁ + c₁ - d - e) - (a₂ + b₂ + c₂ - d - e) =
      (a₁ - a₂) + ((b₁ - b₂) + (c₁ - c₂)) from fun _ _ _ _ _ _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun l _ ↦ hL l, Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp only [← Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- First-order normal-cone condition at $\texttt{UB}^Q_l = \texttt{LB}^Q_l$ over $\mathcal{U}$. -/
theorem adm_variational_stationarity_of_eq {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (run : AdmRun grid fc x) {l : ℕ} (heq : admUb run l = admLb run l)
    {ξ' : N → ℝ} (hξ' : ξ' ∈ uncertaintySet fc) :
    ∑ n : N, ((run.pi l).balanceDual +
      ∑ line : L, ((run.pi l).lineDualDown line - (run.pi l).lineDualUp line) *
        grid.ptdf line n) * (ξ' n - run.xi l n) ≤ 0 := by
  rw [← rtDualObj_sub_eq_local]
  exact sub_nonpos.mpr ((adm_coordinatewise_max_of_eq run heq).2 ξ' hξ')

/-- Lower bound from $\boldsymbol{\xi}_0$ on $\tilde{Q}_l(\dot{\mathbf{x}})$. -/
theorem rtValue_init_le_admApproxVal {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : AdmRun grid fc x) (l : ℕ) :
    rtValue grid fc x (run.xi 0) ≤ admApproxVal run l := by
  have hInitEq : rtValue grid fc x (run.xi 0) = admLb run 0 :=
    (rtValue_eq_sSup_rtDualObj grid fc x (run.xi 0) hviol).trans (show IsGreatest (rtDualObj grid
      fc x (run.xi 0) '' {π : DualMultipliers L G | IsRtDualFeasible grid π}) (admLb run 0)
      from ⟨⟨run.pi 0, run.pi_feas 0, rfl⟩, fun _ ⟨π', hπ', h⟩ ↦ h ▸ run.pi_max 0 π' hπ'⟩).csSup_eq
  rw [admApproxVal_apply]; linarith [admLb_monotone run (Nat.zero_le l), admLb_le_admUb run l]

/-- Multi-start ADM dominance over `extScenarios fc h0 h1`. -/
theorem multiStartAdm_dominates_ext {N L G K ι : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    [Fintype ι] [Nonempty ι]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (runs : ι → AdmRun grid fc x) (steps : ι → ℕ)
    (hExt : ∀ ξ ∈ extScenarios fc h0 h1, ∃ i : ι, (runs i).xi 0 = ξ) :
    (∀ ξ ∈ extScenarios fc h0 h1,
      rtValue grid fc x ξ ≤
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ admApproxVal (runs i) (steps i)) ∧
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ admApproxVal (runs i) (steps i)) ≤
      worstCaseRtValue grid fc x := by
  refine ⟨fun ξ hξ ↦ ?_, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hExt ξ hξ
    exact (rtValue_init_le_admApproxVal hviol (runs i) (steps i)).trans
      (Finset.le_sup' (fun j ↦ admApproxVal (runs j) (steps j)) (Finset.mem_univ i))
  · rw [admApproxVal_apply]; linarith [admLb_le_admUb (runs i) (steps i),
      admUb_le_worstCaseRtValue hviol (runs i) (steps i)]

/-! ### Column-and-Constraint Generation (CCG) -/

/-- State of the literal CCG loop (`scenarios`, `lb`, `ub`, `iter`). -/
@[ext]
structure CcgState (N : Type*) where
  /-- Current set of deployment scenarios $\mathcal{S}_j$. -/
  scenarios : Set (N → ℝ)
  /-- Current lower bound $\texttt{LB}$ on the second-stage violation penalty. -/
  lb : ℝ
  /-- Current upper bound $\texttt{UB}$ on the second-stage violation penalty. -/
  ub : ℝ
  /-- Current iteration counter $j$. -/
  iter : ℕ

/-- One literal CCG iteration with non-strict gap guard and insertion only on `0 < ub'`. -/
@[expose] def ccgStepLiteral {N : Type*} (maxIter : ℕ) (masterEta : Set (N → ℝ) → ℝ)
    (subVal : Set (N → ℝ) → ℝ) (subScenario : Set (N → ℝ) → N → ℝ) (st : CcgState N) :
    CcgState N := if st.ub - st.lb ≥ 0 ∧ st.iter ≤ maxIter then
      let lb' := masterEta st.scenarios; let ub' := subVal st.scenarios
      if 0 < ub' then ⟨insert (subScenario st.scenarios) st.scenarios, lb', ub', st.iter + 1⟩
      else ⟨st.scenarios, lb', ub', st.iter⟩
    else st

/-- Definitional unfolding of `ccgStepLiteral`. -/
lemma ccgStepLiteral_def {N : Type*} (maxIter : ℕ) (masterEta : Set (N → ℝ) → ℝ)
    (subVal : Set (N → ℝ) → ℝ) (subScenario : Set (N → ℝ) → N → ℝ) (st : CcgState N) :
    ccgStepLiteral maxIter masterEta subVal subScenario st =
      if st.ub - st.lb ≥ 0 ∧ st.iter ≤ maxIter then
        let lb' := masterEta st.scenarios; let ub' := subVal st.scenarios
        if 0 < ub' then ⟨insert (subScenario st.scenarios) st.scenarios, lb', ub', st.iter + 1⟩
        else ⟨st.scenarios, lb', ub', st.iter⟩
      else st := rfl

/-- Evaluation lemma for `ccgStepLiteral`. -/
@[simp, grind =] lemma ccgStepLiteral_apply {N : Type*} (maxIter : ℕ)
    (masterEta : Set (N → ℝ) → ℝ) (subVal : Set (N → ℝ) → ℝ)
    (subScenario : Set (N → ℝ) → N → ℝ) (st : CcgState N) :
    ccgStepLiteral maxIter masterEta subVal subScenario st =
      if st.ub - st.lb ≥ 0 ∧ st.iter ≤ maxIter then
        let lb' := masterEta st.scenarios; let ub' := subVal st.scenarios
        if 0 < ub' then ⟨insert (subScenario st.scenarios) st.scenarios, lb', ub', st.iter + 1⟩
        else ⟨st.scenarios, lb', ub', st.iter⟩
      else st := rfl

/-- At `st.lb = 0`, `st.ub = 0` with `st.iter ≤ maxIter`, `ccgStepLiteral` is a fixed point. -/
theorem ccgStepLiteral_fixed_point_at_zero {N : Type*} (maxIter : ℕ)
    (masterEta : Set (N → ℝ) → ℝ) (subVal : Set (N → ℝ) → ℝ)
    (subScenario : Set (N → ℝ) → N → ℝ) (st : CcgState N)
    (hlb : st.lb = 0) (hub : st.ub = 0) (hiter : st.iter ≤ maxIter)
    (hm : masterEta st.scenarios = 0) (hs : subVal st.scenarios = 0) :
    ccgStepLiteral maxIter masterEta subVal subScenario st = st := by
  rw [ccgStepLiteral_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by linarith, hiter⟩)]
  dsimp only
  rw [hs, ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h), hm]; ext <;> simp [hlb, hub]

private lemma abs_sum_genDual_mul_le {G : Type*} [Fintype G] {d : ℝ}
    (w V : G → ℝ) (hw0 : ∀ g, 0 ≤ w g) (hwV : ∀ g, w g ≤ V g) (u : G → ℝ) (hu : ∀ g, |u g| ≤ d) :
    |∑ g, w g * u g| ≤ (∑ g, V g) * d := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hG : ∀ g : G, |w g * u g| ≤ V g * d := fun g ↦ by
    rw [abs_mul, abs_of_nonneg (hw0 g)]
    exact mul_le_mul (hwV g) (hu g) (abs_nonneg _) (le_trans (hw0 g) (hwV g))
  exact (Finset.sum_le_sum fun g _ ↦ hG g).trans (by rw [Finset.sum_mul])

private lemma abs_sum_lineDual_mul_le {L G : Type*} [Fintype L] [Fintype G] {d : ℝ}
    (u₁ u₂ V₁ V₂ : L → ℝ) (hu₁0 : ∀ l, 0 ≤ u₁ l) (hu₁V : ∀ l, u₁ l ≤ V₁ l)
    (hu₂0 : ∀ l, 0 ≤ u₂ l) (hu₂V : ∀ l, u₂ l ≤ V₂ l) (ma : Matrix L G ℝ)
    (f : L → ℝ) (hf : ∀ l, |f l| ≤ (∑ g, |ma l g|) * d) :
    |∑ l, (u₁ l - u₂ l) * f l| ≤ (∑ l, (∑ g, |ma l g|) * max (V₁ l) (V₂ l)) * d := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hL : ∀ l, |(u₁ l - u₂ l) * f l| ≤ max (V₁ l) (V₂ l) * ((∑ g, |ma l g|) * d) := fun l ↦ by
    rw [abs_mul]
    have hV : 0 ≤ max (V₁ l) (V₂ l) := le_max_of_le_left ((hu₁0 l).trans (hu₁V l))
    exact mul_le_mul (abs_sub_le_iff.mpr
      ⟨by linarith [hu₁V l, hu₂0 l, le_max_left (V₁ l) (V₂ l)],
       by linarith [hu₂V l, hu₁0 l, le_max_right (V₁ l) (V₂ l)]⟩) (hf l) (abs_nonneg _) hV
  refine (Finset.sum_le_sum fun l _ ↦ hL l).trans ?_
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun l _ ↦ by ring)

private lemma rtValue_sub_le_in_x {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Nonempty G] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (ξ : N → ℝ) :
    ∃ C : ℝ, ∀ v₁ v₂ : G ⊕ G ⊕ G → ℝ,
      rtValue grid fc ((daScheduleEquiv G).symm v₁) ξ -
        rtValue grid fc ((daScheduleEquiv G).symm v₂) ξ ≤ C * dist v₁ v₂ := by
  let ma : Matrix L G ℝ := grid.ptdf * grid.genBus
  refine ⟨(∑ l : L, (∑ g : G, |ma l g|) *
      max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l)) +
      (∑ g : G, grid.violPenaltyGenUp g) + (∑ g : G, grid.violPenaltyGenDown g),
    fun v₁ v₂ ↦ ?_⟩
  set x₁ := (daScheduleEquiv G).symm v₁; set x₂ := (daScheduleEquiv G).symm v₂
  obtain ⟨y, π, hy, hπ, hEq⟩ := exists_isRtOptimal_and_isRtDualOptimal grid fc x₁ ξ hviol
  have hx₁Eq : rtValue grid fc x₁ ξ = rtDualObj grid fc x₁ ξ π :=
    (show IsLeast (rtPenalty grid '' {y' | IsRtFeasible grid fc x₁ ξ y'}) (rtPenalty grid y) from
      ⟨⟨y, hy.1, rfl⟩, fun _ ⟨y', hy', h⟩ ↦ h ▸ hy.2 y' hy'⟩).csInf_eq.trans hEq
  have hx₂Le : rtDualObj grid fc x₂ ξ π ≤ rtValue grid fc x₂ ξ :=
    le_rtValue_of_isRtDualFeasible hπ.1
  have hDiff : rtDualObj grid fc x₁ ξ π - rtDualObj grid fc x₂ ξ π =
      (∑ l, (π.lineDualUp l - π.lineDualDown l) * (daFlow grid fc x₁ l - daFlow grid fc x₂ l)) -
      (∑ g, π.genDualUp g * (x₁.resUp g - x₂.resUp g)) -
      (∑ g, π.genDualDown g * (x₁.resDown g - x₂.resDown g)) := by
    simp only [rtDualObj_apply]
    rw [show ∀ a b c d e f g h i j : ℝ, (a + b + c - d - e) - (f + g + h - i - j) =
        (a - f) + ((b - g) + (c - h)) - (d - i) - (e - j) from fun _ _ _ _ _ _ _ _ _ _ ↦ by ring,
      sub_self, zero_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun l _ ↦ by ring) (Finset.sum_congr rfl fun g _ ↦ by ring))
      (Finset.sum_congr rfl fun g _ ↦ by ring)
  have hFlowSub (l : L) : daFlow grid fc x₁ l - daFlow grid fc x₂ l =
      ∑ g : G, ma l g * (v₁ (Sum.inl g) - v₂ (Sum.inl g)) := by
    rw [daFlow_apply, daFlow_apply, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      sub_sub_sub_cancel_right, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]; rfl
  have hTerm1 := abs_sum_lineDual_mul_le π.lineDualUp π.lineDualDown
    grid.violPenaltyLineUp grid.violPenaltyLineDown
    hπ.1.lineDualUpNonneg hπ.1.lineDualUpLe hπ.1.lineDualDownNonneg hπ.1.lineDualDownLe ma
    (fun l ↦ daFlow grid fc x₁ l - daFlow grid fc x₂ l) fun l ↦ by
      rw [hFlowSub l, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using dist_le_pi_dist v₁ v₂ (Sum.inl g)) (abs_nonneg _))
  have hTerm2 := abs_sum_genDual_mul_le π.genDualUp grid.violPenaltyGenUp
    hπ.1.genDualUpNonneg hπ.1.genDualUpLe
    (fun g ↦ x₁.resUp g - x₂.resUp g) fun g ↦ by
      change |v₁ (Sum.inr (Sum.inl g)) - v₂ (Sum.inr (Sum.inl g))| ≤ dist v₁ v₂
      simpa [Real.dist_eq] using dist_le_pi_dist v₁ v₂ (Sum.inr (Sum.inl g))
  have hTerm3 := abs_sum_genDual_mul_le π.genDualDown grid.violPenaltyGenDown
    hπ.1.genDualDownNonneg hπ.1.genDualDownLe
    (fun g ↦ x₁.resDown g - x₂.resDown g) fun g ↦ by
      change |v₁ (Sum.inr (Sum.inr g)) - v₂ (Sum.inr (Sum.inr g))| ≤ dist v₁ v₂
      simpa [Real.dist_eq] using dist_le_pi_dist v₁ v₂ (Sum.inr (Sum.inr g))
  have hAlg : ((∑ l : L, (∑ g : G, |ma l g|) *
      max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l)) +
      (∑ g : G, grid.violPenaltyGenUp g) + (∑ g : G, grid.violPenaltyGenDown g)) * dist v₁ v₂ =
      (∑ l : L, (∑ g : G, |ma l g|) *
        max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l)) * dist v₁ v₂ +
      (∑ g : G, grid.violPenaltyGenUp g) * dist v₁ v₂ +
      (∑ g : G, grid.violPenaltyGenDown g) * dist v₁ v₂ := by ring
  linarith [le_abs_self (∑ l, (π.lineDualUp l - π.lineDualDown l) *
      (daFlow grid fc x₁ l - daFlow grid fc x₂ l)),
    neg_le_abs (∑ g, π.genDualUp g * (x₁.resUp g - x₂.resUp g)),
    neg_le_abs (∑ g, π.genDualDown g * (x₁.resDown g - x₂.resDown g))]

private lemma continuous_rtValue_in_x {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Nonempty G] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (ξ : N → ℝ) :
    Continuous (fun v : G ⊕ G ⊕ G → ℝ ↦ rtValue grid fc ((daScheduleEquiv G).symm v) ξ) := by
  obtain ⟨C, hC⟩ := rtValue_sub_le_in_x grid fc hviol ξ
  refine continuous_iff_continuousAt.mpr fun v₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let Kpos := max C 1; have hKpos : 0 < Kpos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨ε / Kpos, div_pos hε hKpos, fun {v} hv ↦ ?_⟩
  have hCK := mul_le_mul_of_nonneg_right (le_max_left C 1) (dist_nonneg (x := v) (y := v₀))
  have hlt : Kpos * dist v v₀ < ε := (lt_div_iff₀' hKpos).mp hv
  have h2 := (hC v₀ v).trans_eq (by rw [dist_comm])
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hC v v₀], by linarith⟩

/-- Existence of an optimal master solution `(x, η)` for finite nonempty $V$. -/
theorem exists_isMasterOptimal_of_daNonempty {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    {V : Set (N → ℝ)} (hV_ne : V.Nonempty) (hV_fin : V.Finite)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hne : (daFeasibleVecSet grid fc).Nonempty) :
    ∃ x η, IsMasterOptimal grid fc V x η := by
  classical
  let Vfin : Finset (N → ℝ) := hV_fin.toFinset
  have hVfin_ne : Vfin.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
  let phi : (G ⊕ G ⊕ G → ℝ) → ℝ := fun v ↦
    Vfin.sup' hVfin_ne fun ξ ↦ rtValue grid fc ((daScheduleEquiv G).symm v) ξ
  have hsup : ∀ (s : Finset (N → ℝ)) (hs : s.Nonempty),
      Continuous (fun v ↦ s.sup' hs fun ξ ↦ rtValue grid fc ((daScheduleEquiv G).symm v) ξ) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s ha ih =>
      intro _; by_cases hs : s.Nonempty
      · exact (funext fun v ↦ Finset.sup'_insert hs (f := fun ξ ↦
            rtValue grid fc ((daScheduleEquiv G).symm v) ξ) : (fun v ↦ (insert a s).sup'
            (Finset.insert_nonempty a s) fun ξ ↦ rtValue grid fc ((daScheduleEquiv G).symm v) ξ) =
            _) ▸ (continuous_rtValue_in_x grid fc hviol a).max (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simpa using continuous_rtValue_in_x grid fc hviol a
  let costVec : (G ⊕ G ⊕ G → ℝ) → ℝ := fun v ↦ (∑ g, grid.costEnergy g * v (Sum.inl g)) +
    (∑ g, grid.costResUp g * v (Sum.inr (Sum.inl g))) +
    (∑ g, grid.costResDown g * v (Sum.inr (Sum.inr g)))
  obtain ⟨v, hv_mem, hv_min⟩ := (isCompact_daFeasibleVecSet grid fc).exists_isMinOn hne
    ((by fun_prop : Continuous costVec).add (hsup Vfin hVfin_ne)).continuousOn
  set x := (daScheduleEquiv G).symm v; set η := phi v; refine ⟨x, η, ?_⟩; rw [isMasterOptimal_iff]
  refine ⟨(isMasterFeasible_iff grid fc V x η).mpr ⟨(mem_daFeasibleVecSet_iff).mp hv_mem,
    fun ξ hξ ↦ ?_⟩, fun x' η' hm' ↦ ?_⟩
  · obtain ⟨y, hy⟩ := exists_isRtOptimal_of_nonempty grid fc x ξ hviol
      (complete_recourse_nonempty grid fc x ξ)
    exact ⟨y, hy.1, (show IsLeast (rtPenalty grid '' {y' | IsRtFeasible grid fc x ξ y'})
        (rtPenalty grid y) from ⟨⟨y, hy.1, rfl⟩, fun _ ⟨y', hy', h⟩ ↦ h ▸ hy.2 y' hy'⟩).csInf_eq ▸
      Finset.le_sup' (fun ξ' ↦ rtValue grid fc x ξ') (hV_fin.mem_toFinset.mpr hξ)⟩
  · rw [isMasterFeasible_iff] at hm'
    have hv'_mem : daScheduleEquiv G x' ∈ daFeasibleVecSet grid fc :=
      mem_daFeasibleVecSet_iff.mpr (by simpa using hm'.1)
    have hphi_le : phi (daScheduleEquiv G x') ≤ η' := Finset.sup'_le hVfin_ne _ fun ξ hξ ↦ by
      obtain ⟨y, hy, hyLe⟩ := hm'.2 ξ (hV_fin.mem_toFinset.mp hξ)
      simpa [(daScheduleEquiv G).symm_apply_apply] using
        (rtValue_le_of_isRtFeasible hviol hy).trans hyLe
    have hCostEq : ∀ z, costVec (daScheduleEquiv G z) = daCost grid z := fun z ↦ by
      rw [daCost_apply]; rfl
    have hMin : costVec v + phi v ≤ costVec (daScheduleEquiv G x') + phi (daScheduleEquiv G x') :=
      hv_min hv'_mem
    have hEqV := congrArg costVec ((daScheduleEquiv G).apply_symm_apply v).symm
    linarith [hMin, hEqV, hCostEq x, hCostEq x']

/-- Exact-oracle CCG trajectory initialized at $\mathcal{S}_0 = \emptyset$. -/
@[ext]
structure CcgRun {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) where
  /-- Sequence of active deployment scenario sets $\mathcal{S}_j \subseteq \mathcal{U}$. -/
  V : ℕ → Set (N → ℝ)
  /-- Sequence of first-stage master schedules $\dot{\mathbf{x}}_j$. -/
  x : ℕ → DayAheadSchedule G
  /-- Sequence of master epigraph lower bounds $\eta_j$. -/
  eta : ℕ → ℝ
  /-- Sequence of worst-case extreme-point scenarios $\boldsymbol{\xi}_j^{\mathrm{wc}}$. -/
  xiWc : ℕ → N → ℝ
  /-- Initial deployment scenario set $\mathcal{S}_0 = \emptyset$. -/
  V_zero : V 0 = ∅
  /-- Strict-gap vertex insertion update $\mathcal{S}_{j+1}$. -/
  V_succ : ∀ j, V (j + 1) =
    if eta j < worstCaseRtValue grid fc (x j) then insert (xiWc j) (V j) else V j
  /-- Master optimality at each iteration. -/
  master_opt : ∀ j, (V j = ∅ → IsDaOptimal grid fc (x j) ∧ eta j = 0) ∧
    ((V j).Nonempty → IsMasterOptimal grid fc (V j) (x j) (eta j))
  /-- Each oracle scenario $\boldsymbol{\xi}_j^{\mathrm{wc}}$ lies in `extremePoints`. -/
  xiWc_ext : ∀ j, xiWc j ∈ Set.extremePoints ℝ (uncertaintySet fc)
  /-- Each oracle scenario $\boldsymbol{\xi}_j^{\mathrm{wc}}$ attains $Q(\dot{\mathbf{x}}_j)$. -/
  xiWc_max : ∀ j, rtValue grid fc (x j) (xiWc j) = worstCaseRtValue grid fc (x j)

private lemma CcgRun.isDaFeasible {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} (run : CcgRun grid fc) (j : ℕ) :
    IsDaFeasible grid fc (run.x j) :=
  if hV : run.V j = ∅ then ((run.master_opt j).1 hV).1.1
  else ((run.master_opt j).2 (Set.nonempty_iff_ne_empty.mpr hV)).1.1

private lemma CcgRun.V_subset_uncertaintySet {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} (run : CcgRun grid fc) (j : ℕ) :
    run.V j ⊆ uncertaintySet fc := by
  induction j with
  | zero => rw [run.V_zero]; exact Set.empty_subset _
  | succ j ih =>
    rw [run.V_succ j]; split_ifs
    exacts [Set.insert_subset (extremePoints_subset (run.xiWc_ext j)) ih, ih]

private lemma CcgRun.isMasterFeasible {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} (run : CcgRun grid fc) (j : ℕ) :
    IsMasterFeasible grid fc (run.V j) (run.x j) (run.eta j) :=
  if hV : run.V j = ∅ then (isMasterFeasible_iff grid fc _ _ _).mpr
    ⟨run.isDaFeasible j, fun _ hξ ↦ False.elim (by rw [hV] at hξ; exact hξ)⟩
  else ((run.master_opt j).2 (Set.nonempty_iff_ne_empty.mpr hV)).1

/-- Existence of an exact-oracle CCG trajectory when `daFeasibleVecSet grid fc` is nonempty. -/
theorem exists_ccgRun {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hne : (daFeasibleVecSet grid fc).Nonempty) :
    Nonempty (CcgRun grid fc) := by
  let State := {st : Set (N → ℝ) × DayAheadSchedule G × ℝ × (N → ℝ) // st.1 ⊆ uncertaintySet fc
    ∧ st.1.Finite ∧ ((st.1 = ∅ → IsDaOptimal grid fc st.2.1 ∧ st.2.2.1 = 0) ∧
      (st.1.Nonempty → IsMasterOptimal grid fc st.1 st.2.1 st.2.2.1)) ∧
    st.2.2.2 ∈ Set.extremePoints ℝ (uncertaintySet fc) ∧
    rtValue grid fc st.2.1 st.2.2.2 = worstCaseRtValue grid fc st.2.1}
  have mkState : ∀ V : Set (N → ℝ), V ⊆ uncertaintySet fc → V.Finite →
      ∃ st : State, st.1.1 = V := fun V hSub hFin ↦ by
    obtain ⟨x, η, hx⟩ : ∃ x η, (V = ∅ → IsDaOptimal grid fc x ∧ η = 0) ∧
        (V.Nonempty → IsMasterOptimal grid fc V x η) := by
      by_cases hV : V = ∅
      · obtain ⟨x₀, hx₀⟩ := exists_isDaOptimal_of_nonempty grid fc hne
        exact ⟨x₀, 0, fun _ ↦ ⟨hx₀, rfl⟩, fun h ↦ False.elim (h.ne_empty hV)⟩
      · obtain ⟨x', η', hm'⟩ := exists_isMasterOptimal_of_daNonempty grid fc
          (Set.nonempty_iff_ne_empty.mpr hV) hFin hviol hne
        exact ⟨x', η', fun e ↦ False.elim (hV e), fun _ ↦ hm'⟩
    obtain ⟨ξ, h1', h2'⟩ :=
      exists_mem_extremePoints_uncertaintySet_isGreatest grid fc x h0 h1 hviol
    exact ⟨⟨(V, x, η, ξ), hSub, hFin, hx, h1',
      (worstCaseRtValue_apply grid fc x ▸ h2'.csSup_eq).symm⟩, rfl⟩
  have mkNext : ∀ st : State, ∃ st' : State, st'.1.1 = if st.1.2.2.1 < worstCaseRtValue grid fc
      st.1.2.1 then insert st.1.2.2.2 st.1.1 else st.1.1 := fun st ↦
    mkState _ (by split_ifs; exacts [Set.insert_subset (extremePoints_subset st.2.2.2.2.1) st.2.1,
      st.2.1]) (by split_ifs; exacts [st.2.2.1.insert st.1.2.2.2, st.2.2.1])
  let traj : ℕ → State := Nat.rec (mkState ∅ (Set.empty_subset _) Set.finite_empty).choose
    fun _ st ↦ (mkNext st).choose
  exact ⟨⟨fun j ↦ (traj j).1.1, fun j ↦ (traj j).1.2.1, fun j ↦ (traj j).1.2.2.1,
    fun j ↦ (traj j).1.2.2.2, (mkState ∅ (Set.empty_subset _) Set.finite_empty).choose_spec,
    fun j ↦ (mkNext (traj j)).choose_spec, fun j ↦ (traj j).2.2.2.1,
    fun j ↦ (traj j).2.2.2.2.1, fun j ↦ (traj j).2.2.2.2.2⟩⟩

private lemma CcgRun.master_le_aro {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) (j : ℕ) {x' : DayAheadSchedule G} (hx' : IsAroFeasible grid fc x') :
    daCost grid (run.x j) + run.eta j ≤ daCost grid x' + worstCaseRtValue grid fc x' := by
  by_cases hV : run.V j = ∅
  · obtain ⟨hDaOpt, _⟩ := (run.master_opt j).1 hV
    obtain ⟨ξ₀, hξ₀⟩ := uncertaintySet_nonempty fc h0 h1
    linarith [hDaOpt.2 x' hx'.1, (rtValue_nonneg grid fc x' ξ₀ hviol).trans
      (rtValue_le_worstCaseRtValue_local grid fc x' hviol hξ₀)]
  · exact ((run.master_opt j).2 (Set.nonempty_iff_ne_empty.mpr hV)).2 x' _
      (isMasterFeasible_worstCaseRtValue (run.V_subset_uncertaintySet j) hviol hx'.1)

/-- Relaxation lower bound: `daCost grid (run.x j) + run.eta j ≤ aroValue grid fc`. -/
theorem ccg_lower_bound {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) (j : ℕ) : daCost grid (run.x j) + run.eta j ≤ aroValue grid fc := by
  rw [aroValue_apply]; refine le_csInf ⟨daCost grid (run.x 0) + worstCaseRtValue grid fc (run.x 0),
    run.x 0, ⟨run.isDaFeasible 0, fun ξ _ ↦ complete_recourse_nonempty grid fc (run.x 0) ξ⟩, rfl⟩
    fun z ⟨x', hx', h⟩ ↦ h ▸ run.master_le_aro h0 h1 hviol j hx'

/-- Incumbent upper bound on `aroValue grid fc` at iteration `j`. -/
theorem ccg_upper_bound {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) (j : ℕ) :
    aroValue grid fc ≤ daCost grid (run.x j) + worstCaseRtValue grid fc (run.x j) := by
  rw [aroValue_apply]; exact csInf_le ⟨daCost grid (run.x 0) + run.eta 0,
    fun z ⟨x', hx', h⟩ ↦ h ▸ run.master_le_aro h0 h1 hviol 0 hx'⟩
    ⟨run.x j, ⟨run.isDaFeasible j, fun ξ _ ↦ complete_recourse_nonempty grid fc (run.x j) ξ⟩, rfl⟩

/-- Global ARO optimality when `worstCaseRtValue grid fc (run.x j) ≤ run.eta j`. -/
theorem ccg_optimal_of_worstCase_le_eta {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Nonempty G] [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) {j : ℕ} (hle : worstCaseRtValue grid fc (run.x j) ≤ run.eta j) :
    IsAroOptimal grid fc (run.x j) := by
  rw [isAroOptimal_iff]; exact ⟨⟨run.isDaFeasible j,
    fun ξ _ ↦ complete_recourse_nonempty grid fc (run.x j) ξ⟩,
    fun x' hx' ↦ by linarith [run.master_le_aro h0 h1 hviol j hx']⟩

/-- Strict vertex insertion: `run.xiWc j ∉ run.V j` under strict gap. -/
theorem ccg_xiWc_notMem_of_eta_lt {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) {j : ℕ}
    (hlt : run.eta j < worstCaseRtValue grid fc (run.x j)) : run.xiWc j ∉ run.V j := by
  rintro hmem; obtain ⟨y, hy, hyLe⟩ := (run.isMasterFeasible j).2 (run.xiWc j) hmem
  linarith [rtValue_le_of_isRtFeasible hviol hy, run.xiWc_max j]

/-- Finite termination of exact-oracle CCG within $|\mathrm{ext}(\mathcal{U})|$ iterations. -/
theorem ccg_finite_termination {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Nonempty G] [Fintype K] [Nonempty K] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (run : CcgRun grid fc) :
    ∃ j ≤ (finite_extremePoints_uncertaintySet fc).toFinset.card,
      worstCaseRtValue grid fc (run.x j) ≤ run.eta j ∧ IsAroOptimal grid fc (run.x j) := by
  classical
  let E : Finset (N → ℝ) := (finite_extremePoints_uncertaintySet fc).toFinset
  by_contra hNo; push Not at hNo
  have hLt : ∀ j ≤ E.card, run.eta j < worstCaseRtValue grid fc (run.x j) := fun j hj ↦
    lt_of_not_ge fun hGe ↦ hNo j hj hGe (ccg_optimal_of_worstCase_le_eta h0 h1 hviol run hGe)
  let S : ℕ → Finset (N → ℝ) := Nat.rec ∅ (fun j s ↦ insert (run.xiWc j) s)
  let rec hInv : ∀ j ≤ E.card + 1, (∀ ξ, ξ ∈ S j ↔ ξ ∈ run.V j) ∧ S j ⊆ E ∧ (S j).card = j
    | 0, _ => by simp [S, run.V_zero]
    | j + 1, hj => by
      obtain ⟨hSet, hSub, hCard⟩ := hInv j (Nat.le_of_succ_le hj)
      have hjLt := hLt j (Nat.lt_succ_iff.mp hj)
      have hVsucc : run.V (j + 1) = insert (run.xiWc j) (run.V j) := by
        rw [run.V_succ j, ite_eq_left_iff.mpr fun h ↦ False.elim (h hjLt)]
      exact ⟨fun ξ ↦ by simp [S, hVsucc, hSet ξ], Finset.insert_subset
        ((finite_extremePoints_uncertaintySet fc).mem_toFinset.mpr (run.xiWc_ext j)) hSub,
        by simp [S, Finset.card_insert_of_notMem
          (fun hMem ↦ ccg_xiWc_notMem_of_eta_lt hviol run hjLt ((hSet _).mp hMem)), hCard]⟩
  exact absurd (Finset.card_le_card (hInv (E.card + 1) le_rfl).2.1)
    (by have := (hInv (E.card + 1) le_rfl).2.2; omega)

end Papers.arxiv_2603_16752
