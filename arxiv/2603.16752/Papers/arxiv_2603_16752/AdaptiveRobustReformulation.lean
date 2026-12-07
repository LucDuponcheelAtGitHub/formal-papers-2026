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

public import Papers.arxiv_2603_16752.NetworkFramework
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import PaperLib.Optimization.Benders.IntegerLShaped
import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Polyhedral Uncertainty Set, Second-Stage Duality, and Two-Stage ARO Reformulation

Polyhedral uncertainty set construction, repaired second-stage real-time linear programming dual,
strong LP duality, convexity and global Lipschitz continuity of the recourse value function,
extreme-point worst-case attainment, and exact equivalence between the two-stage adaptive robust
optimization (ARO) problem and its finite vertex master reformulation, formalized in Lean with
standard Lean axioms.

## Main declarations

- `boxLower`, `boxUpper`, `uncertaintyAgg`, `uncertaintyBox`, `uncertaintySet`,
  `boxLower_le_scenario`, `scenario_le_boxUpper`, `boxLower_le_boxUpper`, `uncertaintySet_nonempty`,
  `uncertaintySet_eq_halfspacePolyhedron`, `convex_uncertaintySet`, `isClosed_uncertaintySet`,
  `isCompact_uncertaintySet`, `finite_extremePoints_uncertaintySet`,
  `nonempty_extremePoints_uncertaintySet`: polyhedral uncertainty set
  $\mathcal{U} = \mathcal{U}_\alpha^{\mathrm{agg}} \cap \mathcal{U}^{\mathrm{box}}$, its
  half-space representation, compactness, and extreme-point structure.
- `DualMultipliers`, `IsRtDualFeasible`, `rtDualObj`, `IsRtDualOptimal`, `rt_weak_duality`,
  `exists_isRtOptimal_and_isRtDualOptimal`: repaired second-stage dual with sign-unrestricted and
  unbounded equality multiplier `balanceDual` and bounded inequality multipliers in
  $[0, c^{\mathrm{viol}}]$, weak duality, and strong LP duality via
  `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible`.
- `rtValue`, `rtValue_eq_sSup_rtDualObj`, `rtValue_nonneg`, `rtValue_le_of_isRtFeasible`,
  `le_rtValue_of_isRtDualFeasible`, `exists_isRtOptimal_of_nonempty`, `convexOn_rtValue`,
  `lipschitzWith_rtValue`, `continuous_rtValue`: second-stage value function $Q_{\mathrm{in}}$,
  dual supremum representation, convexity, and global Lipschitz continuity.
- `exists_mem_extremePoints_isGreatest_of_convexOn`, `worstCaseRtValue`,
  `exists_mem_extremePoints_uncertaintySet_isGreatest`, `IsMasterFeasible`, `IsMasterOptimal`,
  `masterValue`, `IsAroFeasible`, `IsAroOptimal`, `aroValue`,
  `worstCaseRtValue_le_of_isMasterFeasible`, `isMasterFeasible_worstCaseRtValue`,
  `isAroOptimal_iff_isMasterOptimal`, `aroValue_eq_masterValue`,
  `zero_violation_everywhere_of_master_zero`: extreme-point attainment and equivalence between
  the two-stage ARO problem and the vertex master reformulation.

## Source correspondence

From `main.tex` (`arXiv:2603.16752v3`):
- Section II-B: two-stage ARO and master
  reformulation.
- Section III-A: aggregate and box uncertainty sets
  $\mathcal{U}_\alpha^{\mathrm{agg}}$ and $\mathcal{U}^{\mathrm{box}}$ and
  $\mathcal{U} = \mathcal{U}_\alpha^{\mathrm{agg}} \cap \mathcal{U}^{\mathrm{box}}$.
- Section III-C: second-stage value function $Q(\dot{\mathbf{x}})$ and inner dual maximization.

## Formalization Notes

In the inner dual problem (Eq. (10), Section III-C of `arXiv:2603.16752v3`), Eq. (10c) and
Algorithm 2 (line 3) write all dual bounds uniformly as $\mathbf{0} \le \boldsymbol{\pi} \le
\mathbf{c}^{\mathrm{viol}}$, with a footnote on Eq. (10c) noting that the upper bound should be
omitted for the equality power-balance multiplier. Because real-time power balance
$\mathbf{1}^\top \mathbf{p}^{\mathrm{rec}} = \mathbf{1}^\top \boldsymbol{\xi}_0$ is an equality
with zero slack coefficient in $\mathbf{s} = (\mathbf{0}, \mathbf{g}^+, \mathbf{g}^-,
\boldsymbol{\ell}^+, \boldsymbol{\ell}^-)$, the two opposite inequality multipliers for power
balance have no upper bound, so their difference `balanceDual : ℝ` is sign-unrestricted and
unbounded in $\mathbb{R}$ (bounded indirectly via dual stationarity when $\mathcal{G} \neq
\emptyset$). Bounding `balanceDual` by the penalty scale would violate strong duality whenever the
marginal penalty of aggregate forecast error exceeds that bound.
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2603_16752

/-! ### Polyhedral Uncertainty Set -/

/-- Nodewise minimum forecast error $\min_{k \in K} \hat{\xi}_{k, n}$ across sample scenarios. -/
@[expose] def boxLower {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K) : N → ℝ :=
  fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ fc.scenarios k n
lemma boxLower_def {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K) :
    boxLower fc = fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ fc.scenarios k n := rfl
@[simp, grind =] lemma boxLower_apply {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) :
    boxLower fc n = Finset.univ.inf' Finset.univ_nonempty fun k ↦ fc.scenarios k n := rfl

/-- Nodewise maximum forecast error $\max_{k \in K} \hat{\xi}_{k, n}$ across sample scenarios. -/
@[expose] def boxUpper {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K) : N → ℝ :=
  fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ fc.scenarios k n
lemma boxUpper_def {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K) :
    boxUpper fc = fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ fc.scenarios k n := rfl
@[simp, grind =] lemma boxUpper_apply {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (n : N) :
    boxUpper fc n = Finset.univ.sup' Finset.univ_nonempty fun k ↦ fc.scenarios k n := rfl

/-- Every sample scenario is bounded below nodewise by `boxLower fc`. -/
theorem boxLower_le_scenario {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (k : K) : boxLower fc ≤ fc.scenarios k := fun n ↦
  Finset.inf'_le (fun k' ↦ fc.scenarios k' n) (Finset.mem_univ k)

/-- Every sample scenario is bounded above nodewise by `boxUpper fc`. -/
theorem scenario_le_boxUpper {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (k : K) : fc.scenarios k ≤ boxUpper fc := fun n ↦
  Finset.le_sup' (fun k' ↦ fc.scenarios k' n) (Finset.mem_univ k)

/-- The nodewise scenario lower bound `boxLower fc` never exceeds `boxUpper fc`. -/
theorem boxLower_le_boxUpper {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : boxLower fc ≤ boxUpper fc := by
  obtain ⟨k₀⟩ := ‹Nonempty K›; exact (boxLower_le_scenario fc k₀).trans (scenario_le_boxUpper fc k₀)

/-- Aggregate net demand forecast error uncertainty interval
$\mathcal{U}_\alpha^{\mathrm{agg}} = \{\boldsymbol{\xi} : \hat{\rho}^- \le \mathbf{1}^\top
\boldsymbol{\xi} \le \hat{\rho}^+\}$. -/
@[expose] def uncertaintyAgg {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : Set (N → ℝ) :=
  {ξ | reqResDown fc ≤ aggError ξ ∧ aggError ξ ≤ reqResUp fc}
lemma uncertaintyAgg_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    uncertaintyAgg fc = {ξ | reqResDown fc ≤ aggError ξ ∧ aggError ξ ≤ reqResUp fc} := rfl
@[simp, grind =] lemma mem_uncertaintyAgg_iff {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    {fc : DemandForecast N K} {ξ : N → ℝ} :
    ξ ∈ uncertaintyAgg fc ↔ reqResDown fc ≤ aggError ξ ∧ aggError ξ ≤ reqResUp fc := Iff.rfl

/-- Nodal box uncertainty set
$\mathcal{U}^{\mathrm{box}} = \{\boldsymbol{\xi} : \min_k \hat{\boldsymbol{\xi}}_k \le
\boldsymbol{\xi} \le \max_k \hat{\boldsymbol{\xi}}_k\}$. -/
@[expose] def uncertaintyBox {N K : Type*} [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : Set (N → ℝ) := {ξ | boxLower fc ≤ ξ ∧ ξ ≤ boxUpper fc}
lemma uncertaintyBox_def {N K : Type*} [Fintype K] [Nonempty K] (fc : DemandForecast N K) :
    uncertaintyBox fc = {ξ | boxLower fc ≤ ξ ∧ ξ ≤ boxUpper fc} := rfl
@[simp, grind =] lemma mem_uncertaintyBox_iff {N K : Type*} [Fintype K] [Nonempty K]
    {fc : DemandForecast N K} {ξ : N → ℝ} :
    ξ ∈ uncertaintyBox fc ↔ boxLower fc ≤ ξ ∧ ξ ≤ boxUpper fc := Iff.rfl

/-- Polyhedral uncertainty set
$\mathcal{U} = \mathcal{U}_\alpha^{\mathrm{agg}} \cap \mathcal{U}^{\mathrm{box}}$. -/
@[expose] def uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : Set (N → ℝ) := uncertaintyAgg fc ∩ uncertaintyBox fc
lemma uncertaintySet_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    uncertaintySet fc = uncertaintyAgg fc ∩ uncertaintyBox fc := rfl
@[simp, grind =] lemma mem_uncertaintySet_iff {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    {fc : DemandForecast N K} {ξ : N → ℝ} :
    ξ ∈ uncertaintySet fc ↔ (reqResDown fc ≤ aggError ξ ∧ aggError ξ ≤ reqResUp fc) ∧
      (boxLower fc ≤ ξ ∧ ξ ≤ boxUpper fc) := Iff.rfl

/-- For any reliability target $\alpha \in (0, 1)$, the polyhedral uncertainty set
`uncertaintySet fc` is nonempty. -/
theorem uncertaintySet_nonempty {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    (uncertaintySet fc).Nonempty := by
  obtain ⟨k₁, hk₁⟩ := exists_le_empiricalQuantile (scenarioAggError fc)
    (u := (1 + fc.reliability) / 2) (by linarith) (by linarith)
  obtain ⟨k₂, hk₂⟩ := exists_empiricalQuantile_le (scenarioAggError fc)
    (u := (1 - fc.reliability) / 2) (by linarith) (by linarith)
  rw [scenarioAggError_apply, ← aggError_apply, ← reqResUp_apply] at hk₁
  rw [scenarioAggError_apply, ← aggError_apply, ← reqResDown_apply] at hk₂
  have hDownUp := reqResDown_le_reqResUp fc h0 h1
  have hbox₁ : fc.scenarios k₁ ∈ uncertaintyBox fc :=
    ⟨boxLower_le_scenario fc k₁, scenario_le_boxUpper fc k₁⟩
  have hbox₂ : fc.scenarios k₂ ∈ uncertaintyBox fc :=
    ⟨boxLower_le_scenario fc k₂, scenario_le_boxUpper fc k₂⟩
  by_cases hCase : reqResDown fc ≤ aggError (fc.scenarios k₁)
  · exact ⟨fc.scenarios k₁, ⟨hCase, hk₁⟩, hbox₁⟩
  · push Not at hCase
    have hDenPos : 0 < aggError (fc.scenarios k₂) - aggError (fc.scenarios k₁) := by linarith
    let t : ℝ := (reqResDown fc - aggError (fc.scenarios k₁)) /
      (aggError (fc.scenarios k₂) - aggError (fc.scenarios k₁))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hDenPos.le
    have ht1 : t ≤ 1 := (div_le_one hDenPos).mpr (by linarith)
    let ξ : N → ℝ := (1 - t) • fc.scenarios k₁ + t • fc.scenarios k₂
    have hAgg : aggError ξ = reqResDown fc := by
      simp only [ξ, aggError_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hMul : t * (∑ n, fc.scenarios k₂ n - ∑ n, fc.scenarios k₁ n) =
          reqResDown fc - ∑ n, fc.scenarios k₁ n := by
        simpa [t, aggError_apply] using div_mul_cancel₀
          (reqResDown fc - aggError (fc.scenarios k₁)) hDenPos.ne'
      linarith
    exact ⟨ξ, ⟨hAgg.ge, hAgg.le.trans hDownUp⟩,
      convex_Icc (boxLower fc) (boxUpper fc) hbox₁ hbox₂ (by linarith) ht0 (by ring)⟩

private abbrev UncertaintyRow (N : Type*) : Type _ := Bool ⊕ (Bool × N)
private def uncertaintyRawMatrix (N : Type*) : Matrix (UncertaintyRow N) N ℝ := by
  classical
  exact Matrix.of fun r n ↦ match r with
    | Sum.inl true => 1 | Sum.inl false => -1
    | Sum.inr (true, n') => if n = n' then 1 else 0
    | Sum.inr (false, n') => if n = n' then -1 else 0
private def uncertaintyRawRhs {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : UncertaintyRow N → ℝ := fun r ↦ match r with
  | Sum.inl true => reqResUp fc | Sum.inl false => -reqResDown fc
  | Sum.inr (true, n) => boxUpper fc n | Sum.inr (false, n) => -boxLower fc n
private lemma mulVec_uncertaintyRawMatrix_apply {N : Type*} [Fintype N]
    (ξ : N → ℝ) (r : UncertaintyRow N) :
    (uncertaintyRawMatrix N *ᵥ ξ) r = match r with
      | Sum.inl true => aggError ξ | Sum.inl false => -aggError ξ
      | Sum.inr (true, n) => ξ n | Sum.inr (false, n) => -ξ n := by
  classical
  rcases r with (false | true) | ⟨false | true, n⟩ <;>
    simp [uncertaintyRawMatrix, aggError_apply, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
private lemma mulVec_uncertaintyRawMatrix_le_iff {N K : Type*}
    [Fintype N] [Fintype K] [Nonempty K] (fc : DemandForecast N K) (ξ : N → ℝ) :
    uncertaintyRawMatrix N *ᵥ ξ ≤ uncertaintyRawRhs fc ↔ ξ ∈ uncertaintySet fc := by
  rw [Pi.le_def, mem_uncertaintySet_iff, Pi.le_def]; simp only [mulVec_uncertaintyRawMatrix_apply]
  refine ⟨fun h ↦ ⟨⟨neg_le_neg_iff.mp (h (Sum.inl false)), h (Sum.inl true)⟩,
    fun n ↦ neg_le_neg_iff.mp (h (Sum.inr (false, n))), fun n ↦ h (Sum.inr (true, n))⟩,
    fun ⟨⟨hLo, hHi⟩, hBoxLo, hBoxHi⟩ r ↦ ?_⟩
  rcases r with (false | true) | ⟨false | true, n⟩ <;>
    first | exact neg_le_neg hLo | exact hHi | exact neg_le_neg (hBoxLo n) | exact hBoxHi n

/-- The polyhedral uncertainty set `uncertaintySet fc` is a finite-dimensional matrix half-space
polyhedron `A.halfspacePolyhedron b`. -/
theorem uncertaintySet_eq_halfspacePolyhedron {N K : Type*}
    [Fintype N] [Fintype K] [Nonempty K] (fc : DemandForecast N K) :
    ∃ (m : ℕ) (A : Matrix (Fin m) N ℝ) (b : Fin m → ℝ),
      uncertaintySet fc = A.halfspacePolyhedron b := by
  classical
  let e := Fintype.equivFin (UncertaintyRow N)
  refine ⟨Fintype.card (UncertaintyRow N),
    Matrix.of (fun i j ↦ uncertaintyRawMatrix N (e.symm i) j),
    fun i ↦ uncertaintyRawRhs fc (e.symm i), ?_⟩
  ext ξ
  rw [← mulVec_uncertaintyRawMatrix_le_iff fc ξ, Matrix.mem_halfspacePolyhedron_iff,
    Pi.le_def, Pi.le_def]
  exact e.forall_congr_left

/-- The polyhedral uncertainty set `uncertaintySet fc` is convex. -/
theorem convex_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : Convex ℝ (uncertaintySet fc) := by
  obtain ⟨m, A, b, h⟩ := uncertaintySet_eq_halfspacePolyhedron fc
  exact h ▸ A.convex_halfspacePolyhedron b

/-- The polyhedral uncertainty set `uncertaintySet fc` is closed in `N → ℝ`. -/
theorem isClosed_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : IsClosed (uncertaintySet fc) := by
  obtain ⟨m, A, b, h⟩ := uncertaintySet_eq_halfspacePolyhedron fc
  exact h ▸ A.isClosed_halfspacePolyhedron b

/-- The polyhedral uncertainty set `uncertaintySet fc` is compact in `N → ℝ`. -/
theorem isCompact_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : IsCompact (uncertaintySet fc) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_uncertaintySet fc) (fun _ hξ n _ ↦ ⟨hξ.2.1 n, hξ.2.2 n⟩)

/-- The polyhedral uncertainty set `uncertaintySet fc` has finitely many extreme points. -/
theorem finite_extremePoints_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : (Set.extremePoints ℝ (uncertaintySet fc)).Finite := by
  obtain ⟨m, A, b, h⟩ := uncertaintySet_eq_halfspacePolyhedron fc
  exact h ▸ Optimization.finite_extremePoints_halfspacePolyhedron A b

/-- For any reliability target $\alpha \in (0, 1)$, the polyhedral uncertainty set
`uncertaintySet fc` has at least one extreme point. -/
theorem nonempty_extremePoints_uncertaintySet {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    (Set.extremePoints ℝ (uncertaintySet fc)).Nonempty :=
  (isCompact_uncertaintySet fc).extremePoints_nonempty (uncertaintySet_nonempty fc h0 h1)

/-! ### Second-Stage Dual Problem and Strong LP Duality -/

/-- Dual multipliers for the second-stage real-time recourse problem, consisting of a
sign-unrestricted power-balance multiplier and bounded nonnegative inequality multipliers. -/
@[ext]
structure DualMultipliers (L G : Type*) where
  /-- Sign-unrestricted dual multiplier for the real-time active power balance equality. -/
  balanceDual : ℝ
  /-- Nonnegative dual multipliers for upper transmission line flow constraints. -/
  lineDualUp : L → ℝ
  /-- Nonnegative dual multipliers for lower transmission line flow constraints. -/
  lineDualDown : L → ℝ
  /-- Nonnegative dual multipliers for upward generation reserve constraints. -/
  genDualUp : G → ℝ
  /-- Nonnegative dual multipliers for downward generation reserve constraints. -/
  genDualDown : G → ℝ

instance (L G : Type*) : Zero (DualMultipliers L G) := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Dual feasibility predicate for the second-stage real-time recourse LP. -/
structure IsRtDualFeasible {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (π : DualMultipliers L G) : Prop where
  /-- Dual stationarity with respect to corrective active power redispatch. -/
  balanceEq : ∀ g, ((grid.ptdf * grid.genBus)ᵀ *ᵥ (π.lineDualUp - π.lineDualDown)) g +
    π.genDualUp g - π.genDualDown g = π.balanceDual
  /-- Nonnegativity of upper transmission line flow multipliers. -/
  lineDualUpNonneg : ∀ l, 0 ≤ π.lineDualUp l
  /-- Violation-penalty upper bound on upper transmission line flow multipliers. -/
  lineDualUpLe : ∀ l, π.lineDualUp l ≤ grid.violPenaltyLineUp l
  /-- Nonnegativity of lower transmission line flow multipliers. -/
  lineDualDownNonneg : ∀ l, 0 ≤ π.lineDualDown l
  /-- Violation-penalty upper bound on lower transmission line flow multipliers. -/
  lineDualDownLe : ∀ l, π.lineDualDown l ≤ grid.violPenaltyLineDown l
  /-- Nonnegativity of upward generation reserve multipliers. -/
  genDualUpNonneg : ∀ g, 0 ≤ π.genDualUp g
  /-- Violation-penalty upper bound on upward generation reserve multipliers. -/
  genDualUpLe : ∀ g, π.genDualUp g ≤ grid.violPenaltyGenUp g
  /-- Nonnegativity of downward generation reserve multipliers. -/
  genDualDownNonneg : ∀ g, 0 ≤ π.genDualDown g
  /-- Violation-penalty upper bound on downward generation reserve multipliers. -/
  genDualDownLe : ∀ g, π.genDualDown g ≤ grid.violPenaltyGenDown g

@[grind =] lemma isRtDualFeasible_iff {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (π : DualMultipliers L G) :
    IsRtDualFeasible grid π ↔
      (∀ g, ((grid.ptdf * grid.genBus)ᵀ *ᵥ (π.lineDualUp - π.lineDualDown)) g +
        π.genDualUp g - π.genDualDown g = π.balanceDual) ∧
      (∀ l, 0 ≤ π.lineDualUp l) ∧ (∀ l, π.lineDualUp l ≤ grid.violPenaltyLineUp l) ∧
      (∀ l, 0 ≤ π.lineDualDown l) ∧ (∀ l, π.lineDualDown l ≤ grid.violPenaltyLineDown l) ∧
      (∀ g, 0 ≤ π.genDualUp g) ∧ (∀ g, π.genDualUp g ≤ grid.violPenaltyGenUp g) ∧
      (∀ g, 0 ≤ π.genDualDown g) ∧ (∀ g, π.genDualDown g ≤ grid.violPenaltyGenDown g) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

private lemma zero_isRtDualFeasible {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    IsRtDualFeasible grid 0 := by
  rcases hviol with ⟨hGu, hGd, hLu, hLd⟩
  refine ⟨fun g ↦ ?_, fun _ ↦ le_rfl, hLu, fun _ ↦ le_rfl, hLd,
    fun _ ↦ le_rfl, hGu, fun _ ↦ le_rfl, hGd⟩
  change ((grid.ptdf * grid.genBus)ᵀ *ᵥ (0 - 0)) g + 0 - 0 = (0 : ℝ); simp

/-- Objective value of the second-stage real-time dual problem for first-stage schedule `x`,
forecast error `ξ`, and dual multipliers `π`. -/
@[expose] def rtDualObj {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) : ℝ :=
  π.balanceDual * aggError ξ +
    (∑ l, π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ) l)) +
    (∑ l, π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ) l)) -
    (∑ g, π.genDualUp g * x.resUp g) - (∑ g, π.genDualDown g * x.resDown g)
lemma rtDualObj_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) :
    rtDualObj grid fc x ξ π = π.balanceDual * aggError ξ +
      (∑ l, π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ) l)) +
      (∑ l, π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ) l)) -
      (∑ g, π.genDualUp g * x.resUp g) - (∑ g, π.genDualDown g * x.resDown g) := rfl
@[simp, grind =] lemma rtDualObj_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) :
    rtDualObj grid fc x ξ π = π.balanceDual * aggError ξ +
      (∑ l, π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ) l)) +
      (∑ l, π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ) l)) -
      (∑ g, π.genDualUp g * x.resUp g) - (∑ g, π.genDualDown g * x.resDown g) := rfl

/-- Optimality predicate for second-stage dual multipliers `π`. -/
@[expose] def IsRtDualOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) : Prop :=
  IsRtDualFeasible grid π ∧
    ∀ π', IsRtDualFeasible grid π' → rtDualObj grid fc x ξ π' ≤ rtDualObj grid fc x ξ π
lemma isRtDualOptimal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) :
    IsRtDualOptimal grid fc x ξ π = (IsRtDualFeasible grid π ∧
      ∀ π', IsRtDualFeasible grid π' → rtDualObj grid fc x ξ π' ≤ rtDualObj grid fc x ξ π) := rfl
@[grind =] lemma isRtDualOptimal_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) :
    IsRtDualOptimal grid fc x ξ π ↔ IsRtDualFeasible grid π ∧
      ∀ π', IsRtDualFeasible grid π' → rtDualObj grid fc x ξ π' ≤ rtDualObj grid fc x ξ π := Iff.rfl

private abbrev RtVar (L G : Type*) : Type _ := (G ⊕ G ⊕ G) ⊕ (L ⊕ L)
private abbrev RtMainRow (L G : Type*) : Type _ := Bool ⊕ (Bool × L) ⊕ (Bool × G)
private abbrev RtSlackRow (L G : Type*) : Type _ := (G ⊕ G) ⊕ (L ⊕ L)
private def rtPrimalCost {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : RtVar L G → ℝ := fun c ↦ match c with
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (Sum.inl g)) => grid.violPenaltyGenUp g
  | Sum.inl (Sum.inr (Sum.inr g)) => grid.violPenaltyGenDown g
  | Sum.inr (Sum.inl l) => grid.violPenaltyLineUp l
  | Sum.inr (Sum.inr l) => grid.violPenaltyLineDown l
private def rtMainMatrix {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : Matrix (RtMainRow L G) (RtVar L G) ℝ := by
  classical
  let ma : Matrix L G ℝ := grid.ptdf * grid.genBus
  exact Matrix.of fun r c ↦ match r, c with
    | Sum.inl b, Sum.inl (Sum.inl _) => if b then 1 else -1
    | Sum.inl _, _ => 0
    | Sum.inr (Sum.inl (b, l)), Sum.inl (Sum.inl g) => if b then -ma l g else ma l g
    | Sum.inr (Sum.inl (b, l)), Sum.inr (Sum.inl l') => if b ∧ l = l' then 1 else 0
    | Sum.inr (Sum.inl (b, l)), Sum.inr (Sum.inr l') => if ¬b ∧ l = l' then 1 else 0
    | Sum.inr (Sum.inl _), _ => 0
    | Sum.inr (Sum.inr (b, g)), Sum.inl (Sum.inl g') => if g = g' then (if b then -1 else 1) else 0
    | Sum.inr (Sum.inr (b, g)), Sum.inl (Sum.inr (Sum.inl g')) => if b ∧ g = g' then 1 else 0
    | Sum.inr (Sum.inr (b, g)), Sum.inl (Sum.inr (Sum.inr g')) => if ¬b ∧ g = g' then 1 else 0
    | Sum.inr (Sum.inr _), _ => 0
private def rtSlackMatrix (L G : Type*) : Matrix (RtSlackRow L G) (RtVar L G) ℝ := by
  classical
  exact Matrix.of fun r c ↦ match r, c with
    | Sum.inl (Sum.inl g), Sum.inl (Sum.inr (Sum.inl g')) => if g = g' then 1 else 0
    | Sum.inl (Sum.inr g), Sum.inl (Sum.inr (Sum.inr g')) => if g = g' then 1 else 0
    | Sum.inr (Sum.inl l), Sum.inr (Sum.inl l') => if l = l' then 1 else 0
    | Sum.inr (Sum.inr l), Sum.inr (Sum.inr l') => if l = l' then 1 else 0
    | _, _ => 0
private def rtMainRhs {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) : RtMainRow L G → ℝ := fun r ↦ match r with
  | Sum.inl true => aggError ξ | Sum.inl false => -aggError ξ
  | Sum.inr (Sum.inl (true, l)) => daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ) l
  | Sum.inr (Sum.inl (false, l)) => -daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ) l
  | Sum.inr (Sum.inr (true, g)) => -x.resUp g | Sum.inr (Sum.inr (false, g)) => -x.resDown g
private lemma rtPrimalCost_dotProduct {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (y : RealTimeRecourse L G) :
    rtPrimalCost grid ⬝ᵥ rtRecourseEquiv L G y = rtPenalty grid y := by
  simp only [dotProduct, rtPrimalCost, Fintype.sum_sum_type, zero_mul,
    Finset.sum_const_zero, zero_add, rtPenalty_apply]
  have h1 : ∀ g, rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inl g))) = y.slackGenUp g :=
    fun _ ↦ rfl
  have h2 : ∀ g, rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inr g))) = y.slackGenDown g :=
    fun _ ↦ rfl
  have h3 : ∀ l, rtRecourseEquiv L G y (Sum.inr (Sum.inl l)) = y.slackLineUp l := fun _ ↦ rfl
  have h4 : ∀ l, rtRecourseEquiv L G y (Sum.inr (Sum.inr l)) = y.slackLineDown l := fun _ ↦ rfl
  simp_rw [h1, h2, h3, h4]; ring
private lemma mulVec_rtMainMatrix_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (z : RtVar L G → ℝ) (r : RtMainRow L G) :
    (rtMainMatrix grid *ᵥ z) r = match r with
      | Sum.inl true => ∑ g, z (Sum.inl (Sum.inl g))
      | Sum.inl false => -∑ g, z (Sum.inl (Sum.inl g))
      | Sum.inr (Sum.inl (true, l)) => -((grid.ptdf * grid.genBus) *ᵥ
          fun g ↦ z (Sum.inl (Sum.inl g))) l + z (Sum.inr (Sum.inl l))
      | Sum.inr (Sum.inl (false, l)) => ((grid.ptdf * grid.genBus) *ᵥ
          fun g ↦ z (Sum.inl (Sum.inl g))) l + z (Sum.inr (Sum.inr l))
      | Sum.inr (Sum.inr (true, g)) => -z (Sum.inl (Sum.inl g)) + z (Sum.inl (Sum.inr (Sum.inl g)))
      | Sum.inr (Sum.inr (false, g)) =>
          z (Sum.inl (Sum.inl g)) + z (Sum.inl (Sum.inr (Sum.inr g))) := by
  classical
  rcases r with (false | true) | ⟨false | true, l⟩ | ⟨false | true, g⟩ <;>
    simp [rtMainMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, add_comm]
private lemma mulVec_rtSlackMatrix_apply {L G : Type*} [Fintype L] [Fintype G]
    (z : RtVar L G → ℝ) (r : RtSlackRow L G) :
    (rtSlackMatrix L G *ᵥ z) r = match r with
      | Sum.inl (Sum.inl g) => z (Sum.inl (Sum.inr (Sum.inl g)))
      | Sum.inl (Sum.inr g) => z (Sum.inl (Sum.inr (Sum.inr g)))
      | Sum.inr (Sum.inl l) => z (Sum.inr (Sum.inl l))
      | Sum.inr (Sum.inr l) => z (Sum.inr (Sum.inr l)) := by
  classical
  rcases r with (g | g) | (l | l) <;>
    simp [rtSlackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma isUnrestrictedIneqPrimalFeasible_rt_iff {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (Matrix.fromRows (rtMainMatrix grid) (rtSlackMatrix L G))
        (Sum.elim (rtMainRhs grid fc x ξ) 0) (rtRecourseEquiv L G y) ↔
      IsRtFeasible grid fc x ξ y := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isRtFeasible_iff]
  have hflow : ∀ l, ((grid.ptdf * grid.genBus) *ᵥ y.recGen) l - (grid.ptdf *ᵥ ξ) l =
      (grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l := fun l ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
  have hda : ∀ l, daFlow grid fc x l = (grid.ptdf *ᵥ (grid.genBus *ᵥ x.gen - fc.nominal)) l :=
    fun _ ↦ rfl
  have hRec (g : G) : rtRecourseEquiv L G y (Sum.inl (Sum.inl g)) = y.recGen g := rfl
  have hGu (g : G) : rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inl g))) = y.slackGenUp g := rfl
  have hGd (g : G) : rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inr g))) = y.slackGenDown g := rfl
  have hLu (l : L) : rtRecourseEquiv L G y (Sum.inr (Sum.inl l)) = y.slackLineUp l := rfl
  have hLd (l : L) : rtRecourseEquiv L G y (Sum.inr (Sum.inr l)) = y.slackLineDown l := rfl
  simp only [mulVec_rtMainMatrix_apply, mulVec_rtSlackMatrix_apply, hRec, hGu, hGd, hLu, hLd]
  constructor
  · rintro ⟨hM, hS⟩
    refine ⟨?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
      fun g ↦ hS (Sum.inl (Sum.inl g)), fun g ↦ hS (Sum.inl (Sum.inr g)),
      fun l ↦ hS (Sum.inr (Sum.inl l)), fun l ↦ hS (Sum.inr (Sum.inr l))⟩
    · have hT := hM (Sum.inl true); have hF := hM (Sum.inl false)
      dsimp [rtMainRhs] at hT hF; rw [aggError_apply]; linarith
    · have hl := hM (Sum.inr (Sum.inl (true, l)))
      dsimp [rtMainRhs] at hl; linarith [hflow l, hda l]
    · have hl := hM (Sum.inr (Sum.inl (false, l)))
      dsimp [rtMainRhs] at hl; linarith [hflow l, hda l]
    · have hg := hM (Sum.inr (Sum.inr (true, g))); dsimp [rtMainRhs] at hg; linarith
    · have hg := hM (Sum.inr (Sum.inr (false, g))); dsimp [rtMainRhs] at hg; linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · rcases r with (false | true) | ⟨false | true, l⟩ | ⟨false | true, g⟩ <;> dsimp [rtMainRhs]
      · rw [aggError_apply] at h1; linarith
      · rw [aggError_apply] at h1; linarith
      · linarith [hflow l, hda l, h3 l]
      · linarith [hflow l, hda l, h2 l]
      · linarith [h5 g]
      · linarith [h4 g]
    · rcases r with (g | g) | (l | l) <;> first | exact h6 _ | exact h7 _ | exact h8 _ | exact h9 _
private def rtDualToVec {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (π : DualMultipliers L G) : RtMainRow L G ⊕ RtSlackRow L G → ℝ :=
  Sum.elim
    (fun r ↦ match r with
      | Sum.inl true => max π.balanceDual 0 | Sum.inl false => max (-π.balanceDual) 0
      | Sum.inr (Sum.inl (true, l)) => π.lineDualUp l
      | Sum.inr (Sum.inl (false, l)) => π.lineDualDown l
      | Sum.inr (Sum.inr (true, g)) => π.genDualUp g
      | Sum.inr (Sum.inr (false, g)) => π.genDualDown g)
    (fun r ↦ match r with
      | Sum.inl (Sum.inl g) => grid.violPenaltyGenUp g - π.genDualUp g
      | Sum.inl (Sum.inr g) => grid.violPenaltyGenDown g - π.genDualDown g
      | Sum.inr (Sum.inl l) => grid.violPenaltyLineUp l - π.lineDualUp l
      | Sum.inr (Sum.inr l) => grid.violPenaltyLineDown l - π.lineDualDown l)
private def vecToRtDual {L G : Type*}
    (w : RtMainRow L G ⊕ RtSlackRow L G → ℝ) : DualMultipliers L G where
  balanceDual := w (Sum.inl (Sum.inl true)) - w (Sum.inl (Sum.inl false))
  lineDualUp := fun l ↦ w (Sum.inl (Sum.inr (Sum.inl (true, l))))
  lineDualDown := fun l ↦ w (Sum.inl (Sum.inr (Sum.inl (false, l))))
  genDualUp := fun g ↦ w (Sum.inl (Sum.inr (Sum.inr (true, g))))
  genDualDown := fun g ↦ w (Sum.inl (Sum.inr (Sum.inr (false, g))))
private lemma transpose_rtMain_add_rtSlack {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (w₁ : RtMainRow L G → ℝ) (w₂ : RtSlackRow L G → ℝ) (c : RtVar L G) :
    ((rtMainMatrix grid)ᵀ *ᵥ w₁ + (rtSlackMatrix L G)ᵀ *ᵥ w₂) c = match c with
      | Sum.inl (Sum.inl g) => (w₁ (Sum.inl true) - w₁ (Sum.inl false)) -
          ((grid.ptdf * grid.genBus)ᵀ *ᵥ
            (fun l ↦ w₁ (Sum.inr (Sum.inl (true, l))) - w₁ (Sum.inr (Sum.inl (false, l))))) g -
          w₁ (Sum.inr (Sum.inr (true, g))) + w₁ (Sum.inr (Sum.inr (false, g)))
      | Sum.inl (Sum.inr (Sum.inl g)) =>
          w₁ (Sum.inr (Sum.inr (true, g))) + w₂ (Sum.inl (Sum.inl g))
      | Sum.inl (Sum.inr (Sum.inr g)) =>
          w₁ (Sum.inr (Sum.inr (false, g))) + w₂ (Sum.inl (Sum.inr g))
      | Sum.inr (Sum.inl l) => w₁ (Sum.inr (Sum.inl (true, l))) + w₂ (Sum.inr (Sum.inl l))
      | Sum.inr (Sum.inr l) => w₁ (Sum.inr (Sum.inl (false, l))) + w₂ (Sum.inr (Sum.inr l)) := by
  classical
  rcases c with (g | g | g) | (l | l) <;>
    simp [rtMainMatrix, rtSlackMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib];
    ring
private lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
private lemma rtDualToVec_feasible {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {π : DualMultipliers L G} (hπ : IsRtDualFeasible grid π) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible
      (Matrix.fromRows (rtMainMatrix grid) (rtSlackMatrix L G))
      (rtPrimalCost grid) (rtDualToVec grid π) := by
  rw [rtDualToVec, LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff]
  refine ⟨funext fun c ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [transpose_rtMain_add_rtSlack]
    rcases c with (g | g | g) | (l | l)
    · have hbal := hπ.balanceEq g
      have hsub : ((grid.ptdf * grid.genBus)ᵀ *ᵥ (fun l ↦ π.lineDualUp l - π.lineDualDown l)) g =
          ((grid.ptdf * grid.genBus)ᵀ *ᵥ (π.lineDualUp - π.lineDualDown)) g := rfl
      dsimp only [rtPrimalCost]; linarith [max_sub_max_neg π.balanceDual]
    all_goals (dsimp only [rtPrimalCost]; ring)
  · rcases r with (false | true) | ⟨false | true, l⟩ | ⟨false | true, g⟩ <;>
      first | exact le_max_right _ 0 | exact hπ.lineDualDownNonneg l |
        exact hπ.lineDualUpNonneg l | exact hπ.genDualDownNonneg g | exact hπ.genDualUpNonneg g
  · rcases r with (g | g) | (l | l) <;>
      first | exact sub_nonneg.mpr (hπ.genDualUpLe g) | exact sub_nonneg.mpr (hπ.genDualDownLe g) |
        exact sub_nonneg.mpr (hπ.lineDualUpLe l) | exact sub_nonneg.mpr (hπ.lineDualDownLe l)
private lemma rtDualToVec_dotProduct {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (π : DualMultipliers L G) :
    Sum.elim (rtMainRhs grid fc x ξ) (0 : RtSlackRow L G → ℝ) ⬝ᵥ rtDualToVec grid π =
      rtDualObj grid fc x ξ π := by
  simp only [rtDualToVec, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    rtMainRhs, rtDualObj_apply]
  have hbal : aggError ξ * max π.balanceDual 0 - aggError ξ * max (-π.balanceDual) 0 =
      aggError ξ * π.balanceDual := by
    calc aggError ξ * max π.balanceDual 0 - aggError ξ * max (-π.balanceDual) 0 =
        aggError ξ * (max π.balanceDual 0 - max (-π.balanceDual) 0) := by ring
      _ = aggError ξ * π.balanceDual := by rw [max_sub_max_neg]
  simp_rw [mul_comm _ (π.lineDualUp _), mul_comm _ (π.lineDualDown _),
    mul_comm _ (π.genDualUp _), mul_comm _ (π.genDualDown _)]
  simp only [mul_neg, Finset.sum_neg_distrib]; linarith
private lemma vecToRtDual_feasible {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {w : RtMainRow L G ⊕ RtSlackRow L G → ℝ}
    (hw : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (Matrix.fromRows (rtMainMatrix grid) (rtSlackMatrix L G)) (rtPrimalCost grid) w) :
    IsRtDualFeasible grid (vecToRtDual w) := by
  have hw' : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (Matrix.fromRows (rtMainMatrix grid) (rtSlackMatrix L G))
      (rtPrimalCost grid) (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
    simpa [Sum.elim_comp_inl_inr] using hw
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff] at hw'
  rcases hw' with ⟨hEq, hw₁, hw₂⟩
  dsimp only [Function.comp_apply] at hw₁ hw₂
  refine ⟨fun g ↦ ?_, fun l ↦ hw₁ _, fun l ↦ ?_, fun l ↦ hw₁ _, fun l ↦ ?_,
    fun g ↦ hw₁ _, fun g ↦ ?_, fun g ↦ hw₁ _, fun g ↦ ?_⟩
  · have hg := congrFun hEq (Sum.inl (Sum.inl g)); rw [transpose_rtMain_add_rtSlack] at hg
    have hsub : ((grid.ptdf * grid.genBus)ᵀ *ᵥ
        ((vecToRtDual w).lineDualUp - (vecToRtDual w).lineDualDown)) g =
        ((grid.ptdf * grid.genBus)ᵀ *ᵥ fun l ↦ w (Sum.inl (Sum.inr (Sum.inl (true, l)))) -
          w (Sum.inl (Sum.inr (Sum.inl (false, l))))) g := rfl
    rw [hsub]; dsimp [rtPrimalCost, vecToRtDual] at hg ⊢; linarith
  · have hl := congrFun hEq (Sum.inr (Sum.inl l)); rw [transpose_rtMain_add_rtSlack] at hl
    dsimp [rtPrimalCost, vecToRtDual] at hl ⊢; linarith [hw₂ (Sum.inr (Sum.inl l))]
  · have hl := congrFun hEq (Sum.inr (Sum.inr l)); rw [transpose_rtMain_add_rtSlack] at hl
    dsimp [rtPrimalCost, vecToRtDual] at hl ⊢; linarith [hw₂ (Sum.inr (Sum.inr l))]
  · have hg := congrFun hEq (Sum.inl (Sum.inr (Sum.inl g))); rw [transpose_rtMain_add_rtSlack] at hg
    dsimp [rtPrimalCost, vecToRtDual] at hg ⊢; linarith [hw₂ (Sum.inl (Sum.inl g))]
  · have hg := congrFun hEq (Sum.inl (Sum.inr (Sum.inr g))); rw [transpose_rtMain_add_rtSlack] at hg
    dsimp [rtPrimalCost, vecToRtDual] at hg ⊢; linarith [hw₂ (Sum.inl (Sum.inr g))]
private lemma vecToRtDual_dotProduct {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (w : RtMainRow L G ⊕ RtSlackRow L G → ℝ) :
    rtDualObj grid fc x ξ (vecToRtDual w) =
      Sum.elim (rtMainRhs grid fc x ξ) (0 : RtSlackRow L G → ℝ) ⬝ᵥ w := by
  rw [← Sum.elim_comp_inl_inr w, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Sum.elim_inl, Function.comp_apply, rtMainRhs, rtDualObj_apply, vecToRtDual]
  simp_rw [mul_comm _ (w (Sum.inl (Sum.inr (Sum.inl (true, _))))),
    mul_comm _ (w (Sum.inl (Sum.inr (Sum.inl (false, _))))),
    mul_comm _ (w (Sum.inl (Sum.inr (Sum.inr (true, _))))),
    mul_comm _ (w (Sum.inl (Sum.inr (Sum.inr (false, _)))))]
  simp only [mul_neg, Finset.sum_neg_distrib]; ring

/-- **Weak LP duality** for the second-stage real-time recourse problem: for any primal feasible
recourse `y` and dual feasible multiplier `π`, `rtDualObj grid fc x ξ π ≤ rtPenalty grid y`. -/
theorem rt_weak_duality {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G} {π : DualMultipliers L G}
    (hy : IsRtFeasible grid fc x ξ y) (hπ : IsRtDualFeasible grid π) :
    rtDualObj grid fc x ξ π ≤ rtPenalty grid y := by
  have hWeak := LinearProgramming.unrestrictedIneq_weak_duality
    ((isUnrestrictedIneqPrimalFeasible_rt_iff grid fc x ξ y).mpr hy) (rtDualToVec_feasible hπ)
  rwa [rtDualToVec_dotProduct, rtPrimalCost_dotProduct] at hWeak

private lemma exists_isRtOptimal_and_isRtDualOptimal_of_nonempty {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hne : {y : RealTimeRecourse L G | IsRtFeasible grid fc x ξ y}.Nonempty) :
    ∃ (y : RealTimeRecourse L G) (π : DualMultipliers L G),
      IsRtOptimal grid fc x ξ y ∧ IsRtDualOptimal grid fc x ξ π ∧
      rtPenalty grid y = rtDualObj grid fc x ξ π := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨z, w, hz, hw, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨rtRecourseEquiv L G y₀, (isUnrestrictedIneqPrimalFeasible_rt_iff grid fc x ξ y₀).mpr hy₀⟩
      ⟨rtDualToVec grid 0, rtDualToVec_feasible (zero_isRtDualFeasible hviol)⟩
  let y : RealTimeRecourse L G := (rtRecourseEquiv L G).symm z
  let π : DualMultipliers L G := vecToRtDual w
  have hy_eq : rtRecourseEquiv L G y = z := (rtRecourseEquiv L G).apply_symm_apply z
  have hyFeas : IsRtFeasible grid fc x ξ y :=
    (isUnrestrictedIneqPrimalFeasible_rt_iff grid fc x ξ y).mp
      (hy_eq ▸ hz.isUnrestrictedIneqPrimalFeasible)
  have hπFeas : IsRtDualFeasible grid π := vecToRtDual_feasible hw.isUnrestrictedIneqDualFeasible
  have hObjEq : rtPenalty grid y = rtDualObj grid fc x ξ π := by
    rw [← rtPrimalCost_dotProduct, hy_eq, hEq, vecToRtDual_dotProduct]
  exact ⟨y, π, ⟨hyFeas, fun y' hy' ↦ hObjEq.symm ▸ rt_weak_duality hy' hπFeas⟩,
    ⟨hπFeas, fun π' hπ' ↦ hObjEq ▸ rt_weak_duality hyFeas hπ'⟩, hObjEq⟩

/-- **Strong LP duality** for the second-stage real-time recourse problem: when `G` is nonempty
and penalty vectors are nonnegative, there exist primal optimal `y` and dual optimal `π` attaining
equal objective values `rtPenalty grid y = rtDualObj grid fc x ξ π`. -/
theorem exists_isRtOptimal_and_isRtDualOptimal {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    ∃ (y : RealTimeRecourse L G) (π : DualMultipliers L G),
      IsRtOptimal grid fc x ξ y ∧ IsRtDualOptimal grid fc x ξ π ∧
      rtPenalty grid y = rtDualObj grid fc x ξ π := by
  obtain ⟨y, π, hy, hπ, hEq⟩ := exists_isRtOptimal_and_isRtDualOptimal_of_nonempty grid fc x ξ hviol
    (complete_recourse_nonempty grid fc x ξ)
  exact ⟨y, π, hy, hπ, hEq⟩

/-! ### Second-Stage Value Function, Convexity, and Lipschitz Continuity -/

/-- Second-stage optimal real-time penalty value function $Q_{\mathrm{in}}(\mathbf{x},
\boldsymbol{\xi})$. -/
@[expose] def rtValue {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) : ℝ :=
  sInf (rtPenalty grid '' {y | IsRtFeasible grid fc x ξ y})
lemma rtValue_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) (ξ : N → ℝ) :
    rtValue grid fc x ξ = sInf (rtPenalty grid '' {y | IsRtFeasible grid fc x ξ y}) := rfl
@[simp, grind =] lemma rtValue_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) (ξ : N → ℝ) :
    rtValue grid fc x ξ = sInf (rtPenalty grid '' {y | IsRtFeasible grid fc x ξ y}) := rfl

private lemma rtValue_eq_of_isRtOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G}
    (hy : IsRtOptimal grid fc x ξ y) : rtValue grid fc x ξ = rtPenalty grid y :=
  (show IsLeast (rtPenalty grid '' {y' | IsRtFeasible grid fc x ξ y'}) (rtPenalty grid y) from
    ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩).csInf_eq

/-- Strong dual supremum characterization of `rtValue grid fc x ξ`. -/
theorem rtValue_eq_sSup_rtDualObj {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    rtValue grid fc x ξ =
      sSup (rtDualObj grid fc x ξ '' {π : DualMultipliers L G | IsRtDualFeasible grid π}) := by
  obtain ⟨y, π, hy, hπ, hEq⟩ := exists_isRtOptimal_and_isRtDualOptimal grid fc x ξ hviol
  have hGreat :
      IsGreatest (rtDualObj grid fc x ξ '' {π' : DualMultipliers L G | IsRtDualFeasible grid π'})
        (rtDualObj grid fc x ξ π) := ⟨⟨π, hπ.1, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hπ.2 π' hπ'⟩
  rw [rtValue_eq_of_isRtOptimal hy, hGreat.csSup_eq, hEq]

/-- Nonnegativity of `rtValue grid fc x ξ` when `G` is nonempty and penalty vectors are
nonnegative. -/
theorem rtValue_nonneg {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    0 ≤ rtValue grid fc x ξ := by
  obtain ⟨y₀, hy₀⟩ := complete_recourse_nonempty grid fc x ξ
  exact le_csInf ⟨rtPenalty grid y₀, y₀, hy₀, rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact rtPenalty_nonneg hviol hy)

/-- Every real-time feasible recourse `y` upper-bounds `rtValue grid fc x ξ`. -/
theorem rtValue_le_of_isRtFeasible {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hy : IsRtFeasible grid fc x ξ y) :
    rtValue grid fc x ξ ≤ rtPenalty grid y :=
  csInf_le ⟨0, by rintro _ ⟨y', hy', rfl⟩; exact rtPenalty_nonneg hviol hy'⟩ ⟨y, hy, rfl⟩

/-- Every dual feasible multiplier `π` lower-bounds `rtValue grid fc x ξ`. -/
theorem le_rtValue_of_isRtDualFeasible {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {π : DualMultipliers L G}
    (hπ : IsRtDualFeasible grid π) : rtDualObj grid fc x ξ π ≤ rtValue grid fc x ξ := by
  obtain ⟨y₀, hy₀⟩ := complete_recourse_nonempty grid fc x ξ
  exact le_csInf ⟨rtPenalty grid y₀, y₀, hy₀, rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact rt_weak_duality hy hπ)

/-- Whenever the real-time feasible set is nonempty and penalty vectors are nonnegative, there
exists an optimal real-time recourse `y`. -/
theorem exists_isRtOptimal_of_nonempty {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hne : {y : RealTimeRecourse L G | IsRtFeasible grid fc x ξ y}.Nonempty) :
    ∃ y : RealTimeRecourse L G, IsRtOptimal grid fc x ξ y := by
  obtain ⟨y, _, hy, _⟩ := exists_isRtOptimal_and_isRtDualOptimal_of_nonempty grid fc x ξ hviol hne
  exact ⟨y, hy⟩

private lemma rtDualObj_convex_comb {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (π : DualMultipliers L G)
    (ξ₁ ξ₂ : N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    rtDualObj grid fc x (a • ξ₁ + b • ξ₂) π =
      a * rtDualObj grid fc x ξ₁ π + b * rtDualObj grid fc x ξ₂ π := by
  have hagg : aggError (a • ξ₁ + b • ξ₂) = a * aggError ξ₁ + b * aggError ξ₂ := by
    simp only [aggError_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hptdf (l : L) : (grid.ptdf *ᵥ (a • ξ₁ + b • ξ₂)) l =
      a * (grid.ptdf *ᵥ ξ₁) l + b * (grid.ptdf *ᵥ ξ₂) l := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hAff (w c d₁ d₂ : ℝ) :
      w * (c + (a * d₁ + b * d₂)) = a * (w * (c + d₁)) + b * (w * (c + d₂)) := by
    calc w * (c + (a * d₁ + b * d₂)) = w * ((a + b) * c + (a * d₁ + b * d₂)) := by rw [hab, one_mul]
      _ = _ := by ring
  simp only [rtDualObj_apply, hagg, hptdf]
  have h1 (l : L) : π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l -
      (a * (grid.ptdf *ᵥ ξ₁) l + b * (grid.ptdf *ᵥ ξ₂) l)) =
      a * (π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ₁) l)) +
        b * (π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - (grid.ptdf *ᵥ ξ₂) l)) := by
    have h := hAff (π.lineDualUp l) (daFlow grid fc x l - grid.lineMax l)
      (-(grid.ptdf *ᵥ ξ₁) l) (-(grid.ptdf *ᵥ ξ₂) l)
    convert h using 2; ring
  have h2 (l : L) : π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l +
      (a * (grid.ptdf *ᵥ ξ₁) l + b * (grid.ptdf *ᵥ ξ₂) l)) =
      a * (π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ₁) l)) +
        b * (π.lineDualDown l * (-daFlow grid fc x l - grid.lineMax l + (grid.ptdf *ᵥ ξ₂) l)) :=
    hAff _ _ _ _
  have hConst (s : ℝ) : s = a * s + b * s := by rw [← add_mul, hab, one_mul]
  simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hConst (∑ g, π.genDualUp g * x.resUp g), hConst (∑ g, π.genDualDown g * x.resDown g)]

/-- Convexity of the second-stage value function
$\boldsymbol{\xi} \mapsto Q_{\mathrm{in}}(\mathbf{x}, \boldsymbol{\xi})$ on `N → ℝ`. -/
theorem convexOn_rtValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    ConvexOn ℝ Set.univ (rtValue grid fc x) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y, π, hy, hπ, hEq⟩ :=
    exists_isRtOptimal_and_isRtDualOptimal grid fc x (a • ξ₁ + b • ξ₂) hviol
  rw [rtValue_eq_of_isRtOptimal hy, hEq, rtDualObj_convex_comb grid fc x π ξ₁ ξ₂ hab]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_rtValue_of_isRtDualFeasible hπ.1) ha)
    (mul_le_mul_of_nonneg_left (le_rtValue_of_isRtDualFeasible hπ.1) hb)

private lemma sum_ptdf_sub {N L : Type*} [Fintype N] [Fintype L]
    (ptdf : Matrix L N ℝ) (w c : L → ℝ) (ξ₁ ξ₂ : N → ℝ) :
    (∑ l, w l * (c l + ∑ n, ptdf l n * ξ₁ n)) - (∑ l, w l * (c l + ∑ n, ptdf l n * ξ₂ n)) =
      ∑ n, (∑ l, w l * ptdf l n) * (ξ₁ n - ξ₂ n) := by
  rw [← Finset.sum_sub_distrib]
  have hTerm (l : L) : w l * (c l + ∑ n, ptdf l n * ξ₁ n) - w l * (c l + ∑ n, ptdf l n * ξ₂ n) =
      ∑ n, (w l * ptdf l n) * (ξ₁ n - ξ₂ n) := by
    rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hTerm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
private lemma rtDualObj_sub_eq {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (π : DualMultipliers L G) (ξ₁ ξ₂ : N → ℝ) :
    rtDualObj grid fc x ξ₁ π - rtDualObj grid fc x ξ₂ π =
      ∑ n : N,
        (π.balanceDual + ∑ l : L, (π.lineDualDown l - π.lineDualUp l) * grid.ptdf l n) *
          (ξ₁ n - ξ₂ n) := by
  simp only [rtDualObj_apply, aggError_apply, Matrix.mulVec, dotProduct]
  have hUp :
      (∑ l, π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - ∑ n, grid.ptdf l n * ξ₁ n)) -
        (∑ l, π.lineDualUp l * (daFlow grid fc x l - grid.lineMax l - ∑ n, grid.ptdf l n * ξ₂ n)) =
        ∑ n, (∑ l, (-π.lineDualUp l) * grid.ptdf l n) * (ξ₁ n - ξ₂ n) := by
    have h := sum_ptdf_sub grid.ptdf (fun l ↦ -π.lineDualUp l)
      (fun l ↦ -(daFlow grid fc x l - grid.lineMax l)) ξ₁ ξ₂
    convert h using 2 <;> exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hDn := sum_ptdf_sub grid.ptdf π.lineDualDown
    (fun l ↦ -daFlow grid fc x l - grid.lineMax l) ξ₁ ξ₂
  have hBal : π.balanceDual * (∑ n, ξ₁ n) - π.balanceDual * (∑ n, ξ₂ n) =
      ∑ n, π.balanceDual * (ξ₁ n - ξ₂ n) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hSub : ∀ a₁ b₁ c₁ d e a₂ b₂ c₂ : ℝ,
      (a₁ + b₁ + c₁ - d - e) - (a₂ + b₂ + c₂ - d - e) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hSub, hBal, hUp, hDn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← add_mul, ← add_mul, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (· * (ξ₁ n - ξ₂ n))
    (congrArg (π.balanceDual + ·) (Finset.sum_congr rfl fun l _ ↦ by ring))
private lemma abs_sum_mul_le' {ι : Type*} (s : Finset ι) (u v M : ι → ℝ)
    (hu : ∀ i, |u i| ≤ M i) : |∑ i ∈ s, u i * v i| ≤ ∑ i ∈ s, M i * |v i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
private lemma rtDualObj_sub_le {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} (fc : DemandForecast N K)
    (x : DayAheadSchedule G) {π : DualMultipliers L G} (hπ : IsRtDualFeasible grid π)
    (g₀ : G) (ξ₁ ξ₂ : N → ℝ) :
    rtDualObj grid fc x ξ₁ π - rtDualObj grid fc x ξ₂ π ≤
      (∑ n : N,
        ((∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
            |(grid.ptdf * grid.genBus) l g₀|) +
          max (grid.violPenaltyGenUp g₀) (grid.violPenaltyGenDown g₀) +
          ∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
            |grid.ptdf l n|)) * dist ξ₁ ξ₂ := by
  have hDiff {a b u v : ℝ} (ha0 : 0 ≤ a) (hau : a ≤ u) (hb0 : 0 ≤ b) (hbv : b ≤ v) :
      |a - b| ≤ max u v :=
    abs_sub_le_iff.mpr ⟨by linarith [le_max_left u v], by linarith [le_max_right u v]⟩
  have hBalEq := hπ.balanceEq g₀
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply] at hBalEq
  have hBalAbs :
      |π.balanceDual| ≤
        (∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
          |(grid.ptdf * grid.genBus) l g₀|) +
          max (grid.violPenaltyGenUp g₀) (grid.violPenaltyGenDown g₀) := by
    have h1 := abs_sum_mul_le' Finset.univ
      (fun l ↦ π.lineDualUp l - π.lineDualDown l) (fun l ↦ (grid.ptdf * grid.genBus) l g₀)
      (fun l ↦ max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l))
      (fun l ↦ hDiff (hπ.lineDualUpNonneg l) (hπ.lineDualUpLe l)
        (hπ.lineDualDownNonneg l) (hπ.lineDualDownLe l))
    simp_rw [mul_comm (π.lineDualUp _ - π.lineDualDown _) _] at h1
    have h2 := hDiff (hπ.genDualUpNonneg g₀) (hπ.genDualUpLe g₀)
      (hπ.genDualDownNonneg g₀) (hπ.genDualDownLe g₀)
    have h3 : |π.balanceDual| ≤
        |∑ l : L, (grid.ptdf * grid.genBus) l g₀ * (π.lineDualUp l - π.lineDualDown l)| +
          |π.genDualUp g₀ - π.genDualDown g₀| := by
      rw [← hBalEq, add_sub_assoc]; exact abs_add_le _ _
    linarith
  rw [rtDualObj_sub_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hPtdfAbs := abs_sum_mul_le' Finset.univ
    (fun l ↦ π.lineDualDown l - π.lineDualUp l) (fun l ↦ grid.ptdf l n)
    (fun l ↦ max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l))
    (fun l ↦ (abs_sub_comm (π.lineDualDown l) (π.lineDualUp l)).trans_le
      (hDiff (hπ.lineDualUpNonneg l) (hπ.lineDualUpLe l)
        (hπ.lineDualDownNonneg l) (hπ.lineDualDownLe l)))
  have hCoeffAbs :
      |π.balanceDual + ∑ l : L, (π.lineDualDown l - π.lineDualUp l) * grid.ptdf l n| ≤
        (∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
            |(grid.ptdf * grid.genBus) l g₀|) +
          max (grid.violPenaltyGenUp g₀) (grid.violPenaltyGenDown g₀) +
          ∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
            |grid.ptdf l n| := (abs_add_le _ _).trans (by linarith)
  have hDistCoord : |ξ₁ n - ξ₂ n| ≤ dist ξ₁ ξ₂ := by
    simpa [Real.dist_eq] using dist_le_pi_dist ξ₁ ξ₂ n
  have hLe : (π.balanceDual + ∑ l : L, (π.lineDualDown l - π.lineDualUp l) * grid.ptdf l n) *
      (ξ₁ n - ξ₂ n) ≤ |(π.balanceDual + ∑ l : L, (π.lineDualDown l - π.lineDualUp l) *
        grid.ptdf l n) * (ξ₁ n - ξ₂ n)| := le_abs_self _
  rw [abs_mul] at hLe
  have hBoundNn : 0 ≤ (∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
      |(grid.ptdf * grid.genBus) l g₀|) +
      max (grid.violPenaltyGenUp g₀) (grid.violPenaltyGenDown g₀) +
      ∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) * |grid.ptdf l n| :=
    le_trans (abs_nonneg _) hCoeffAbs
  exact hLe.trans (mul_le_mul hCoeffAbs hDistCoord (abs_nonneg _) hBoundNn)

/-- Global Lipschitz continuity of $\boldsymbol{\xi} \mapsto Q_{\mathrm{in}}(\mathbf{x},
\boldsymbol{\xi})$ on `N → ℝ` when `G` is nonempty and penalty vectors are nonnegative. -/
theorem lipschitzWith_rtValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    ∃ C : ℝ≥0, LipschitzWith C (rtValue grid fc x) := by
  let g₀ : G := Classical.arbitrary G
  let cReal : ℝ := ∑ n : N,
    ((∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) *
        |(grid.ptdf * grid.genBus) l g₀|) +
      max (grid.violPenaltyGenUp g₀) (grid.violPenaltyGenDown g₀) +
      ∑ l : L, max (grid.violPenaltyLineUp l) (grid.violPenaltyLineDown l) * |grid.ptdf l n|)
  have hcNn : 0 ≤ cReal := Finset.sum_nonneg fun n _ ↦ add_nonneg
    (add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (le_max_of_le_left (hviol.2.2.1 l))
        (abs_nonneg _))
      (le_max_of_le_left (hviol.1 g₀)))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (le_max_of_le_left (hviol.2.2.1 l)) (abs_nonneg _))
  refine ⟨⟨cReal, hcNn⟩, lipschitzWith_iff_dist_le_mul.mpr fun ξ₁ ξ₂ ↦ ?_⟩
  have hOneWay : ∀ u v : N → ℝ, rtValue grid fc x u - rtValue grid fc x v ≤ cReal * dist u v := by
    intro u v
    obtain ⟨y, π, hy, hπ, hEq⟩ := exists_isRtOptimal_and_isRtDualOptimal grid fc x u hviol
    have huEq : rtValue grid fc x u = rtDualObj grid fc x u π :=
      (rtValue_eq_of_isRtOptimal hy).trans hEq
    linarith [le_rtValue_of_isRtDualFeasible (fc := fc) (x := x) (ξ := v) hπ.1,
      rtDualObj_sub_le fc x hπ.1 g₀ u v]
  have h2 : rtValue grid fc x ξ₂ - rtValue grid fc x ξ₁ ≤ cReal * dist ξ₁ ξ₂ := by
    simpa [dist_comm] using hOneWay ξ₂ ξ₁
  rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨hOneWay ξ₁ ξ₂, h2⟩

/-- Continuity of $\boldsymbol{\xi} \mapsto Q_{\mathrm{in}}(\mathbf{x}, \boldsymbol{\xi})$ on
`N → ℝ` when `G` is nonempty and penalty vectors are nonnegative. -/
theorem continuous_rtValue {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    Continuous (rtValue grid fc x) := by
  obtain ⟨C, hC⟩ := lipschitzWith_rtValue grid fc x hviol; exact hC.continuous

/-! ### Extreme-Point Attainment and Two-Stage ARO Master Reformulation -/

/-- Bauer maximum principle via the Krein–Milman lemma: every continuous convex function `f` on a
nonempty compact subset `S` of a locally convex topological vector space attains its maximum over
`S` at some extreme point `x ∈ Set.extremePoints ℝ S`. -/
theorem exists_mem_extremePoints_isGreatest_of_convexOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {S : Set E} {f : E → ℝ} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hconv : ConvexOn ℝ S f) (hcont : ContinuousOn f S) :
    ∃ x ∈ Set.extremePoints ℝ S, IsGreatest (f '' S) (f x) := by
  obtain ⟨x₀, hx₀Mem, hx₀Max⟩ := hcomp.exists_isMaxOn hne hcont
  let F : Set E := {z ∈ S | f x₀ ≤ f z}
  have hF_closed : IsClosed F := hcont.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_Ici
  have hF_ext : IsExtreme ℝ S F := by
    refine ⟨Set.sep_subset S _, fun x₁ hx₁ x₂ hx₂ z hz hseg ↦ ⟨hx₁, ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hConv := hconv.2 hx₁ hx₂ ha.le hb.le hab; simp only [smul_eq_mul] at hConv
    by_contra hlt; push Not at hlt
    have haLt : a * f x₁ < a * f x₀ := mul_lt_mul_of_pos_left hlt ha
    have hbLe : b * f x₂ ≤ b * f x₀ := mul_le_mul_of_nonneg_left (hx₀Max hx₂) hb.le
    have hEq0 : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
    linarith [hz.2]
  obtain ⟨x, hxExtF⟩ :=
    (hcomp.of_isClosed_subset hF_closed (Set.sep_subset S _)).extremePoints_nonempty
      ⟨x₀, hx₀Mem, le_rfl⟩
  have hxMemF : x ∈ F := extremePoints_subset hxExtF
  refine ⟨x, hF_ext.extremePoints_subset_extremePoints hxExtF, ⟨x, hxMemF.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact (hx₀Max hz).trans hxMemF.2

/-- Worst-case second-stage real-time violation penalty
$Q(\dot{\mathbf{x}}) = \max_{\boldsymbol{\xi} \in \mathcal{U}} Q_{\mathrm{in}}(\dot{\mathbf{x}},
\boldsymbol{\xi})$. -/
@[expose] def worstCaseRtValue {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) : ℝ :=
  sSup (rtValue grid fc x '' uncertaintySet fc)
lemma worstCaseRtValue_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    worstCaseRtValue grid fc x = sSup (rtValue grid fc x '' uncertaintySet fc) := rfl
@[simp, grind =] lemma worstCaseRtValue_apply {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    worstCaseRtValue grid fc x = sSup (rtValue grid fc x '' uncertaintySet fc) := rfl

/-- Worst-case second-stage recourse value attainment at an extreme point (vertex) of the
polyhedral uncertainty set `uncertaintySet fc`. -/
theorem exists_mem_extremePoints_uncertaintySet_isGreatest {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    ∃ ξ ∈ Set.extremePoints ℝ (uncertaintySet fc),
      IsGreatest (rtValue grid fc x '' uncertaintySet fc) (rtValue grid fc x ξ) :=
  exists_mem_extremePoints_isGreatest_of_convexOn
    (uncertaintySet_nonempty fc h0 h1) (isCompact_uncertaintySet fc)
    ((convexOn_rtValue grid fc x hviol).subset (Set.subset_univ _) (convex_uncertaintySet fc))
    (continuous_rtValue grid fc x hviol).continuousOn

private lemma rtValue_le_worstCaseRtValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    {ξ : N → ℝ} (hξ : ξ ∈ uncertaintySet fc) :
    rtValue grid fc x ξ ≤ worstCaseRtValue grid fc x :=
  le_csSup ((isCompact_uncertaintySet fc).image
    (continuous_rtValue grid fc x hviol)).bddAbove ⟨ξ, hξ, rfl⟩

/-- Feasibility predicate for the finite vertex master reformulation of the two-stage ARO
problem over a vertex set `V ⊆ uncertaintySet fc`. -/
@[expose] def IsMasterFeasible {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (x : DayAheadSchedule G) (η : ℝ) : Prop :=
  IsDaFeasible grid fc x ∧
    ∀ ξ ∈ V, ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y ∧ rtPenalty grid y ≤ η
lemma isMasterFeasible_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (x : DayAheadSchedule G) (η : ℝ) : IsMasterFeasible grid fc V x η = (IsDaFeasible grid fc x ∧
      ∀ ξ ∈ V, ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y ∧ rtPenalty grid y ≤ η) := rfl
@[simp, grind =] lemma isMasterFeasible_iff {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (V : Set (N → ℝ)) (x : DayAheadSchedule G) (η : ℝ) :
    IsMasterFeasible grid fc V x η ↔ IsDaFeasible grid fc x ∧ ∀ ξ ∈ V,
      ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y ∧ rtPenalty grid y ≤ η := Iff.rfl

/-- Optimality predicate for the finite vertex master reformulation over `V`. -/
@[expose] def IsMasterOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (x : DayAheadSchedule G) (η : ℝ) : Prop :=
  IsMasterFeasible grid fc V x η ∧
    ∀ x' η', IsMasterFeasible grid fc V x' η' → daCost grid x + η ≤ daCost grid x' + η'
lemma isMasterOptimal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (x : DayAheadSchedule G) (η : ℝ) :
    IsMasterOptimal grid fc V x η = (IsMasterFeasible grid fc V x η ∧
      ∀ x' η', IsMasterFeasible grid fc V x' η' → daCost grid x + η ≤ daCost grid x' + η') := rfl
@[simp, grind =] lemma isMasterOptimal_iff {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (V : Set (N → ℝ)) (x : DayAheadSchedule G) (η : ℝ) :
    IsMasterOptimal grid fc V x η ↔ IsMasterFeasible grid fc V x η ∧
      ∀ x' η', IsMasterFeasible grid fc V x' η' → daCost grid x + η ≤ daCost grid x' + η' := Iff.rfl

/-- Optimal objective value of the finite vertex master reformulation over `V`. -/
@[expose] def masterValue {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ)) : ℝ :=
  sInf {z | ∃ x η, IsMasterFeasible grid fc V x η ∧ z = daCost grid x + η}
lemma masterValue_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ)) :
    masterValue grid fc V =
      sInf {z | ∃ x η, IsMasterFeasible grid fc V x η ∧ z = daCost grid x + η} := rfl
@[simp, grind =] lemma masterValue_apply {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (V : Set (N → ℝ)) :
    masterValue grid fc V =
      sInf {z | ∃ x η, IsMasterFeasible grid fc V x η ∧ z = daCost grid x + η} := rfl

/-- Feasibility predicate for a first-stage day-ahead schedule `x` in the two-stage ARO problem. -/
@[expose] def IsAroFeasible {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    Prop :=
  IsDaFeasible grid fc x ∧
    ∀ ξ ∈ uncertaintySet fc, ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y
lemma isAroFeasible_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    IsAroFeasible grid fc x = (IsDaFeasible grid fc x ∧
      ∀ ξ ∈ uncertaintySet fc, ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y) := rfl
@[simp, grind =] lemma isAroFeasible_iff {N L G K : Type*} [Fintype N] [Fintype L]
    [Fintype G] [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) :
    IsAroFeasible grid fc x ↔ IsDaFeasible grid fc x ∧
      ∀ ξ ∈ uncertaintySet fc, ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y := Iff.rfl

/-- Optimality predicate for a first-stage day-ahead schedule `x` in the two-stage ARO problem. -/
@[expose] def IsAroOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    Prop :=
  IsAroFeasible grid fc x ∧
    ∀ x', IsAroFeasible grid fc x' →
      daCost grid x + worstCaseRtValue grid fc x ≤ daCost grid x' + worstCaseRtValue grid fc x'
lemma isAroOptimal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    IsAroOptimal grid fc x = (IsAroFeasible grid fc x ∧ ∀ x', IsAroFeasible grid fc x' →
      daCost grid x + worstCaseRtValue grid fc x ≤
        daCost grid x' + worstCaseRtValue grid fc x') := rfl
@[grind =] lemma isAroOptimal_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) :
    IsAroOptimal grid fc x ↔ IsAroFeasible grid fc x ∧ ∀ x', IsAroFeasible grid fc x' →
      daCost grid x + worstCaseRtValue grid fc x ≤
        daCost grid x' + worstCaseRtValue grid fc x' := Iff.rfl

/-- Optimal objective value of the two-stage ARO problem. -/
@[expose] def aroValue {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K]
    [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) : ℝ :=
  sInf {z | ∃ x, IsAroFeasible grid fc x ∧ z = daCost grid x + worstCaseRtValue grid fc x}
lemma aroValue_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) : aroValue grid fc = sInf
      {z | ∃ x, IsAroFeasible grid fc x ∧ z = daCost grid x + worstCaseRtValue grid fc x} := rfl
@[simp, grind =] lemma aroValue_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K] (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    aroValue grid fc = sInf
      {z | ∃ x, IsAroFeasible grid fc x ∧ z = daCost grid x + worstCaseRtValue grid fc x} := rfl

/-- Any epigraph level `η` feasible in the vertex master reformulation over `V ⊇ ext(U)`
upper-bounds `worstCaseRtValue grid fc x`. -/
theorem worstCaseRtValue_le_of_isMasterFeasible {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {V : Set (N → ℝ)}
    {x : DayAheadSchedule G} {η : ℝ} (hV_ext : Set.extremePoints ℝ (uncertaintySet fc) ⊆ V)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hm : IsMasterFeasible grid fc V x η) : worstCaseRtValue grid fc x ≤ η := by
  obtain ⟨ξ, hξExt, hGreat⟩ :=
    exists_mem_extremePoints_uncertaintySet_isGreatest grid fc x h0 h1 hviol
  obtain ⟨y, hy, hyLe⟩ := hm.2 ξ (hV_ext hξExt)
  rw [worstCaseRtValue_apply, hGreat.csSup_eq]
  exact (rtValue_le_of_isRtFeasible hviol hy).trans hyLe

/-- Every day-ahead feasible schedule `x` is feasible in the vertex master reformulation over
`V ⊆ U` with epigraph level `η = worstCaseRtValue grid fc x`. -/
theorem isMasterFeasible_worstCaseRtValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {V : Set (N → ℝ)}
    {x : DayAheadSchedule G} (hV_sub : V ⊆ uncertaintySet fc)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hx : IsDaFeasible grid fc x) : IsMasterFeasible grid fc V x (worstCaseRtValue grid fc x) := by
  refine ⟨hx, fun ξ hξV ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_isRtOptimal_of_nonempty grid fc x ξ hviol
    (complete_recourse_nonempty grid fc x ξ)
  exact ⟨y, hy.1,
    (rtValue_eq_of_isRtOptimal hy).symm ▸ rtValue_le_worstCaseRtValue grid fc x hviol (hV_sub hξV)⟩

/-- Exact equivalence between two-stage ARO optimality and finite vertex master optimality. -/
theorem isAroOptimal_iff_isMasterOptimal {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (hV_sub : V ⊆ uncertaintySet fc) (hV_ext : Set.extremePoints ℝ (uncertaintySet fc) ⊆ V)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (x : DayAheadSchedule G) :
    IsAroOptimal grid fc x ↔ IsMasterOptimal grid fc V x (worstCaseRtValue grid fc x) := by
  rw [isAroOptimal_iff, isMasterOptimal_iff]
  constructor
  · rintro ⟨⟨hx, _⟩, hMin⟩
    refine ⟨isMasterFeasible_worstCaseRtValue hV_sub hviol hx, fun x' η' hm' ↦ ?_⟩
    have hLe := worstCaseRtValue_le_of_isMasterFeasible hV_ext h0 h1 hviol hm'
    have hOpt := hMin x' ⟨hm'.1, fun ξ _ ↦ complete_recourse_nonempty grid fc x' ξ⟩
    linarith
  · rintro ⟨hm, hMin⟩
    refine ⟨⟨hm.1, fun ξ _ ↦ complete_recourse_nonempty grid fc x ξ⟩, fun x' ⟨hx', _⟩ ↦ ?_⟩
    exact hMin x' (worstCaseRtValue grid fc x') (isMasterFeasible_worstCaseRtValue hV_sub hviol hx')

/-- Exact equality between the two-stage ARO optimal value and the finite vertex master optimal
value. -/
theorem aroValue_eq_masterValue {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (V : Set (N → ℝ))
    (hV_sub : V ⊆ uncertaintySet fc) (hV_ext : Set.extremePoints ℝ (uncertaintySet fc) ⊆ V)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l)) :
    aroValue grid fc = masterValue grid fc V := by
  rw [aroValue_apply, masterValue_apply]
  set S₁ : Set ℝ :=
    {z | ∃ x, IsAroFeasible grid fc x ∧ z = daCost grid x + worstCaseRtValue grid fc x}
  set S₂ : Set ℝ := {z | ∃ x η, IsMasterFeasible grid fc V x η ∧ z = daCost grid x + η}
  have hSub : S₁ ⊆ S₂ := by
    rintro z ⟨x, ⟨hx, _⟩, rfl⟩
    exact ⟨x, worstCaseRtValue grid fc x, isMasterFeasible_worstCaseRtValue hV_sub hviol hx, rfl⟩
  have hDom : ∀ z₂ ∈ S₂, ∃ z₁ ∈ S₁, z₁ ≤ z₂ := by
    rintro z₂ ⟨x, η, hm, rfl⟩
    refine ⟨daCost grid x + worstCaseRtValue grid fc x,
      ⟨x, ⟨hm.1, fun ξ _ ↦ complete_recourse_nonempty grid fc x ξ⟩, rfl⟩, ?_⟩
    linarith [worstCaseRtValue_le_of_isMasterFeasible hV_ext h0 h1 hviol hm]
  by_cases hNe₁ : S₁.Nonempty
  · have hNe₂ : S₂.Nonempty := hNe₁.mono hSub
    have ⟨_, x₀, hx₀, _⟩ := hNe₁
    obtain ⟨xOpt, hxOpt⟩ := exists_isDaOptimal_of_nonempty grid fc
      ⟨daScheduleEquiv G x₀, mem_daFeasibleVecSet_iff.mpr (by simpa using hx₀.1)⟩
    obtain ⟨ξ₀, hξ₀⟩ := uncertaintySet_nonempty fc h0 h1
    have hBdd₁_spec : ∀ z ∈ S₁, daCost grid xOpt ≤ z := by
      rintro _ ⟨x, hx, rfl⟩
      have hda : daCost grid xOpt ≤ daCost grid x := hxOpt.2 x hx.1
      have hwc : 0 ≤ worstCaseRtValue grid fc x :=
        (rtValue_nonneg grid fc x ξ₀ hviol).trans
          (rtValue_le_worstCaseRtValue grid fc x hviol hξ₀)
      linarith
    have hBdd₂ : BddBelow S₂ := ⟨daCost grid xOpt, fun z₂ hz₂ ↦ by
      obtain ⟨z₁, hz₁, hle⟩ := hDom z₂ hz₂; exact (hBdd₁_spec z₁ hz₁).trans hle⟩
    refine le_antisymm (le_csInf hNe₂ fun z₂ hz₂ ↦ ?_) (csInf_le_csInf hBdd₂ hNe₁ hSub)
    obtain ⟨z₁, hz₁, hle⟩ := hDom z₂ hz₂
    exact (csInf_le ⟨daCost grid xOpt, hBdd₁_spec⟩ hz₁).trans hle
  · rw [Set.not_nonempty_iff_eq_empty] at hNe₁
    have hEmpty₂ : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z₂ hz₂ ↦ by
      obtain ⟨z₁, hz₁, _⟩ := hDom z₂ hz₂; rw [hNe₁] at hz₁; exact hz₁
    rw [hNe₁, hEmpty₂]

/-- Zero-violation guarantee across the entire polyhedral uncertainty set `uncertaintySet fc`
whenever the vertex master reformulation is feasible with zero worst-case violation cost
`η = 0`. -/
theorem zero_violation_everywhere_of_master_zero {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {V : Set (N → ℝ)}
    {x : DayAheadSchedule G} (hV_ext : Set.extremePoints ℝ (uncertaintySet fc) ⊆ V)
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1)
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hm : IsMasterFeasible grid fc V x 0) :
    ∀ ξ ∈ uncertaintySet fc,
      rtValue grid fc x ξ = 0 ∧
        ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y ∧ rtPenalty grid y = 0 := by
  have hWorstLe := worstCaseRtValue_le_of_isMasterFeasible hV_ext h0 h1 hviol hm
  intro ξ hξ
  have hZero : rtValue grid fc x ξ = 0 := le_antisymm
    ((rtValue_le_worstCaseRtValue grid fc x hviol hξ).trans hWorstLe)
    (rtValue_nonneg grid fc x ξ hviol)
  obtain ⟨y, hy⟩ := exists_isRtOptimal_of_nonempty grid fc x ξ hviol
    (complete_recourse_nonempty grid fc x ξ)
  exact ⟨hZero, y, hy.1, (rtValue_eq_of_isRtOptimal hy).symm.trans hZero⟩

end Papers.arxiv_2603_16752
