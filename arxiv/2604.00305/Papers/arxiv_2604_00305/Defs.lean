module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InfiniteHorizonBellman
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Core Definitions for Set-Based Value Function Characterization of Stabilization Domains

This module collects the shared definitions and API lemmas for the formalization of Mohamed Serry,
S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural Approximation of
Stabilization Domains for Input-Constrained Discrete-Time Systems"* (`arXiv:2604.00305v2`), all
scoped inside `namespace Papers.arxiv_2604_00305`.

Rather than duplicating trajectory rollout or control-invariant set predicates, we build directly on
`Dynamics.autonomousRollout` (`PaperLib.Optimization.Control.InfiniteHorizonBellman`) and
`Dynamics.IsControlInvariantSet` / `Dynamics.IsPositiveInvariantSet`
(`PaperLib.Optimization.Control.InvariantSet`), together with `TopologicalSpace.NonemptyCompacts`
(`Mathlib.Topology.Sets.Compacts`, `Mathlib.Topology.MetricSpace.Closeds`) equipped with the
Hausdorff/Vietoris topology.

## Main declarations

* `setStepMap`, `admissibleSignals`, `concatSignal`, `reachableSet`, `reachableCompacts`:
  One-step set map $F(X) = f(X, U)$, admissible control sequences, signal concatenation, and
  $k$-step reachable sets $\mathcal{R}(X, k)$.
* `IsLocallyLpStabilizable`, `domainOfStabilization`, `compactsIntersectingDOS`:
  Local $\ell_p$-stabilizability (Assumption 1), the domain of stabilization
  $\mathcal{D}_{\mathcal{A}}$, and $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$.
* `IsAdmissibleStageCost`, `setStageCost`, `setValueV`, `setValueVReal`, `setValueW`,
  `sublevelVInfty`, `sublevelWOne`: Admissible stage costs (`\eqref{eq:AlphaBounds}`),
  set-based stage cost $\Psi$, value functions $\mathcal{V}, \mathcal{W}$, and sublevels
  $\mathbb{V}_\infty, \mathbb{W}_1$.
* `zubovXi`, `zubovBeta`: Zubov stage multipliers $\xi(X)$ and $\beta(X)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology ENNReal

/-! ### 1. One-Step Set Map, Admissible Input Signals, and Reachable Sets -/

/-- The one-step set map $F : \mathcal{K}(E) \to \mathcal{K}(E)$ defined by
$F(X) = f(X, U) = \bigcup_{(x, u) \in X \times U} \{f(x, u)\}$ for a continuous dynamics map
$f : E \to U_{\mathrm{sp}} \to E$ and a nonempty compact input set $U$. -/
def setStepMap {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) : NonemptyCompacts E :=
  (X ×ˢ U).map (Function.uncurry f) hf

/-- Unfolding lemma for `setStepMap`. -/
theorem setStepMap_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) :
    setStepMap f hf U X = (X ×ˢ U).map (Function.uncurry f) hf := by
  rfl

/-- The underlying set of `setStepMap f hf U X` is the image of $X \times U$ under uncurried $f$. -/
@[simp, grind =]
lemma coe_setStepMap {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) :
    (setStepMap f hf U X : Set E) = Function.uncurry f '' ((X : Set E) ×ˢ (U : Set U_sp)) := by
  rfl

/-- Membership in `setStepMap f hf U X` holds if and only if the point is of the form $f(x, u)$
for some $x \in X$ and $u \in U$. -/
@[simp, grind =]
lemma mem_setStepMap_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) {y : E} :
    y ∈ setStepMap f hf U X ↔ ∃ x ∈ X, ∃ u ∈ U, f x u = y := by
  change y ∈ (setStepMap f hf U X : Set E) ↔ _
  rw [coe_setStepMap]
  constructor
  · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    exact ⟨x, hx, u, hu, rfl⟩
  · rintro ⟨x, hx, u, hu, rfl⟩
    exact ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩

/-- The one-step set map $F(X) = f(X, U)$ is monotone with respect to set inclusion. -/
theorem setStepMap_mono {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {X Y : NonemptyCompacts E} (hXY : X ≤ Y) :
    setStepMap f hf U X ≤ setStepMap f hf U Y := by
  intro y hy
  rw [mem_setStepMap_iff] at hy ⊢
  rcases hy with ⟨x, hx, u, hu, rfl⟩
  exact ⟨x, hXY hx, u, hu, rfl⟩

/-- Membership in the one-step image of a singleton $\{x\}$. -/
theorem mem_setStepMap_singleton_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {x y : E} :
    y ∈ setStepMap f hf U {x} ↔ ∃ u ∈ U, f x u = y := by
  rw [mem_setStepMap_iff]
  simp

/-- The set $U^{\mathbb{Z}_+}$ of admissible input signals taking values in $U$ at all times. -/
def admissibleSignals {U_sp : Type*} (U : Set U_sp) : Set (ℕ → U_sp) :=
  {π | ∀ k, π k ∈ U}

/-- Unfolding lemma for `admissibleSignals`. -/
theorem admissibleSignals_def {U_sp : Type*} (U : Set U_sp) :
    admissibleSignals U = {π | ∀ k, π k ∈ U} := by
  rfl

/-- An input signal $\pi$ is admissible if and only if $\pi(k) \in U$ for every
$k \in \mathbb{N}$. -/
@[simp, grind =]
lemma mem_admissibleSignals_iff {U_sp : Type*} {U : Set U_sp} {π : ℕ → U_sp} :
    π ∈ admissibleSignals U ↔ ∀ k, π k ∈ U := by
  rfl

/-- Concatenation of two control signals $\pi_1$ and $\pi_2$ at switching horizon $K$:
$\pi(k) = \pi_1(k)$ for $k < K$, and $\pi(k) = \pi_2(k - K)$ for $k \ge K$. -/
def concatSignal {U_sp : Type*} (K : ℕ) (π₁ π₂ : ℕ → U_sp) : ℕ → U_sp :=
  fun k ↦ if k < K then π₁ k else π₂ (k - K)

/-- Unfolding lemma for `concatSignal`. -/
theorem concatSignal_def {U_sp : Type*} (K : ℕ) (π₁ π₂ : ℕ → U_sp) :
    concatSignal K π₁ π₂ = fun k ↦ if k < K then π₁ k else π₂ (k - K) := by
  rfl

/-- Before the switching horizon $K$, `concatSignal K π₁ π₂` agrees with $\pi_1$. -/
@[simp, grind =]
lemma concatSignal_lt {U_sp : Type*} {K k : ℕ} (hk : k < K) (π₁ π₂ : ℕ → U_sp) :
    concatSignal K π₁ π₂ k = π₁ k := by
  simp [concatSignal, hk]

/-- From the switching horizon $K$ onward, `concatSignal K π₁ π₂ (K + k)` equals $\pi_2(k)$. -/
@[simp, grind =]
lemma concatSignal_add {U_sp : Type*} (K k : ℕ) (π₁ π₂ : ℕ → U_sp) :
    concatSignal K π₁ π₂ (K + k) = π₂ k := by
  simp [concatSignal, Nat.not_lt.mpr (Nat.le_add_right K k)]

/-- The reachable set $\mathcal{R}(X, k)$ of a subset $X \subseteq E$ at time $k \in \mathbb{N}$
under the system dynamics $f$ and control constraint set $U$. -/
def reachableSet {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (X : Set E) (k : ℕ) :
    Set E :=
  {y | ∃ x ∈ X, ∃ π ∈ admissibleSignals U, y = Dynamics.autonomousRollout f x π k}

/-- Unfolding lemma for `reachableSet`. -/
theorem reachableSet_def {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (X : Set E) (k : ℕ) :
    reachableSet f U X k =
      {y | ∃ x ∈ X, ∃ π ∈ admissibleSignals U, y = Dynamics.autonomousRollout f x π k} := by
  rfl

/-- Membership characterization for `reachableSet`. -/
@[simp, grind =]
lemma mem_reachableSet_iff {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (X : Set E)
    (k : ℕ) {y : E} :
    y ∈ reachableSet f U X k ↔
      ∃ x ∈ X, ∃ π ∈ admissibleSignals U, y = Dynamics.autonomousRollout f x π k := by
  rfl

/-- The compact reachable set $\mathcal{R}(X, k) = F^k(X) \in \mathcal{K}(E)$ for
$X \in \mathcal{K}(E)$ and $k \in \mathbb{N}$. -/
def reachableCompacts {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) : NonemptyCompacts E :=
  (setStepMap f hf U)^[k] X

/-- Unfolding lemma for `reachableCompacts`. -/
theorem reachableCompacts_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) :
    reachableCompacts f hf U X k = (setStepMap f hf U)^[k] X := by
  rfl

/-- At time $0$, $\mathcal{R}(X, 0) = X$. -/
@[simp, grind =]
lemma reachableCompacts_zero {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) :
    reachableCompacts f hf U X 0 = X := by
  rfl

/-- Post-composition recursion for compact reachable sets:
$\mathcal{R}(X, k + 1) = F(\mathcal{R}(X, k))$. -/
theorem reachableCompacts_succ_eq_setStepMap {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) :
    reachableCompacts f hf U X (k + 1) = setStepMap f hf U (reachableCompacts f hf U X k) :=
  Function.iterate_succ_apply' (setStepMap f hf U) k X

/-- Pre-composition recursion for compact reachable sets:
$\mathcal{R}(X, k + 1) = \mathcal{R}(F(X), k)$. -/
theorem reachableCompacts_succ_eq_step {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) :
    reachableCompacts f hf U X (k + 1) = reachableCompacts f hf U (setStepMap f hf U X) k :=
  Function.iterate_succ_apply (setStepMap f hf U) k X

/-- Semigroup property for compact reachable sets:
$\mathcal{R}(X, m + k) = \mathcal{R}(\mathcal{R}(X, m), k)$. -/
theorem reachableCompacts_add {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (m k : ℕ) :
    reachableCompacts f hf U X (m + k) =
      reachableCompacts f hf U (reachableCompacts f hf U X m) k := by
  simp only [reachableCompacts_def, Nat.add_comm m k, Function.iterate_add_apply]

/-! ### 2. Local $\ell_p$-Stabilizability and Domain of Stabilization -/

/-- **Assumption 1** (`\label{Assumptions}`, local $\ell_p$-stabilizability): The target set
$\mathcal{A}$ is locally $\ell_p$-stabilizable with radius $r > 0$, overshoot multiplier
$M \ge 1$, exponent $p > 0$, and decay profile $\lambda : \mathbb{R} \to \mathbb{N} \to \mathbb{R}$.
-/
structure IsLocallyLpStabilizable {E U_sp : Type*} [PseudoMetricSpace E]
    (f : E → U_sp → E) (U : Set U_sp) (A : Set E)
    (r M p : ℝ) (lam : ℝ → ℕ → ℝ) : Prop where
  /-- The local stabilizability radius $r$ is strictly positive. -/
  r_pos : 0 < r
  /-- The overshoot factor $M$ satisfies $M \ge 1$. -/
  one_le_M : 1 ≤ M
  /-- The summability exponent $p$ is strictly positive. -/
  p_pos : 0 < p
  /-- For each $k \in \mathbb{N}$, $s \mapsto \lambda(s, k)$ is continuous on $[0, r]$. -/
  continuousOn_lam : ∀ k, ContinuousOn (fun s ↦ lam s k) (Set.Icc 0 r)
  /-- For each $k \in \mathbb{N}$, $s \mapsto \lambda(s, k)$ is nondecreasing on $[0, r]$. -/
  monotoneOn_lam : ∀ k, MonotoneOn (fun s ↦ lam s k) (Set.Icc 0 r)
  /-- At $s = 0$, $\lambda(0, k) = 0$ for all $k \in \mathbb{N}$. -/
  lam_zero : ∀ k, lam 0 k = 0
  /-- For each $s \in [0, r]$, $k \mapsto \lambda(s, k)$ is nonincreasing. -/
  antitone_lam : ∀ s ∈ Set.Icc 0 r, Antitone (lam s)
  /-- At $k = 0$, $\lambda(s, 0) \le s$ for all $s \in [0, r]$. -/
  lam_zero_le : ∀ s ∈ Set.Icc 0 r, lam s 0 ≤ s
  /-- The $p$-th power series $\sum_{k=0}^\infty \lambda(r, k)^p$ converges. -/
  summable_lam_rpow : Summable (fun k ↦ (lam r k) ^ p)
  /-- Every state $x$ with $\mathrm{dist}(x, \mathcal{A}) \le r$ admits an admissible signal
  $\pi \in U^{\mathbb{Z}_+}$ satisfying
  $\mathrm{dist}(\varphi_x^\pi(k), \mathcal{A}) \le M \lambda(\mathrm{dist}(x,
  \mathcal{A}), k)$ for all $k \in \mathbb{N}$. -/
  exists_stabilizing_signal :
    ∀ x : E, Metric.infDist x A ≤ r →
      ∃ π ∈ admissibleSignals U,
        ∀ k : ℕ, Metric.infDist (Dynamics.autonomousRollout f x π k) A ≤
          M * lam (Metric.infDist x A) k

/-- Under local $\ell_p$-stabilizability, $\lambda(s, k) \ge 0$ for all $s \in [0, r]$ and
$k \in \mathbb{N}$. -/
theorem IsLocallyLpStabilizable.lam_nonneg {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {s : ℝ} (hs : s ∈ Set.Icc 0 r) (k : ℕ) :
    0 ≤ lam s k := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, le_of_lt h.r_pos⟩
  rw [← h.lam_zero k]
  exact h.monotoneOn_lam k h0 hs hs.1

/-- The *domain of stabilization* (DOS) $\mathcal{D}_{\mathcal{A}}$ with respect to target set
$\mathcal{A}$, consisting of all initial states $x \in E$ that can be driven asymptotically to
$\mathcal{A}$ by an admissible control sequence $\pi \in U^{\mathbb{Z}_+}$. -/
def domainOfStabilization {E U_sp : Type*} [PseudoMetricSpace E]
    (f : E → U_sp → E) (U : Set U_sp) (A : Set E) : Set E :=
  {x | ∃ π ∈ admissibleSignals U,
    Filter.Tendsto (fun k ↦ Metric.infDist (Dynamics.autonomousRollout f x π k) A)
      Filter.atTop (nhds 0)}

/-- Unfolding lemma for `domainOfStabilization`. -/
theorem domainOfStabilization_def {E U_sp : Type*} [PseudoMetricSpace E]
    (f : E → U_sp → E) (U : Set U_sp) (A : Set E) :
    domainOfStabilization f U A =
      {x | ∃ π ∈ admissibleSignals U,
        Filter.Tendsto (fun k ↦ Metric.infDist (Dynamics.autonomousRollout f x π k) A)
          Filter.atTop (nhds 0)} := by
  rfl

/-- Membership characterization for `domainOfStabilization`. -/
@[simp, grind =]
lemma mem_domainOfStabilization_iff {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {x : E} :
    x ∈ domainOfStabilization f U A ↔
      ∃ π ∈ admissibleSignals U,
        Filter.Tendsto (fun k ↦ Metric.infDist (Dynamics.autonomousRollout f x π k) A)
          Filter.atTop (nhds 0) := by
  rfl

/-- The family $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}} =
\{X \in \mathcal{K}(E) \mid X \cap \mathcal{D}_{\mathcal{A}} \neq \emptyset\}$ of nonempty compact
sets intersecting the domain of stabilization (Section IV-A). -/
def compactsIntersectingDOS {E U_sp : Type*} [PseudoMetricSpace E]
    (f : E → U_sp → E) (U : Set U_sp) (A : Set E) : Set (NonemptyCompacts E) :=
  {X : NonemptyCompacts E | ((X : Set E) ∩ domainOfStabilization f U A).Nonempty}

/-- Unfolding lemma for `compactsIntersectingDOS`. -/
theorem compactsIntersectingDOS_def {E U_sp : Type*} [PseudoMetricSpace E]
    (f : E → U_sp → E) (U : Set U_sp) (A : Set E) :
    compactsIntersectingDOS f U A =
      {X : NonemptyCompacts E | ((X : Set E) ∩ domainOfStabilization f U A).Nonempty} := by
  rfl

/-- Membership characterization for `compactsIntersectingDOS`. -/
@[simp, grind =]
lemma mem_compactsIntersectingDOS_iff {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {X : NonemptyCompacts E} :
    X ∈ compactsIntersectingDOS f U A ↔
      ((X : Set E) ∩ domainOfStabilization f U A).Nonempty := by
  rfl

/-! ### 3. Admissible Stage Costs, Set-Based Value Functions, and Sublevels -/

/-- A continuous stage cost $\alpha : E \to \mathbb{R}$ satisfies the two-sided power bounds
`\eqref{eq:AlphaBounds}` with respect to target set $\mathcal{A} \subseteq E$, exponent
$\bar{p}$, and positive constants $\underline{\alpha}, \overline{\alpha} > 0$:
$\underline{\alpha}\,\mathrm{dist}(x, \mathcal{A})^{\bar{p}} \le \alpha(x) \le
\overline{\alpha}\,\mathrm{dist}(x, \mathcal{A})^{\bar{p}}$. -/
structure IsAdmissibleStageCost {E : Type*} [PseudoMetricSpace E]
    (A : Set E) (p_bar α_low α_high : ℝ) (α : E → ℝ) : Prop where
  /-- The stage cost $\alpha$ is continuous on $E$. -/
  continuous_α : Continuous α
  /-- The lower multiplier $\underline{\alpha}$ is strictly positive. -/
  α_low_pos : 0 < α_low
  /-- The upper multiplier $\overline{\alpha}$ is strictly positive. -/
  α_high_pos : 0 < α_high
  /-- Lower power bound $\underline{\alpha}\,\mathrm{dist}(x, \mathcal{A})^{\bar{p}} \le \alpha(x)$.
  -/
  lower_bound : ∀ x : E, α_low * (Metric.infDist x A) ^ p_bar ≤ α x
  /-- Upper power bound $\alpha(x) \le \overline{\alpha}\,\mathrm{dist}(x, \mathcal{A})^{\bar{p}}$.
  -/
  upper_bound : ∀ x : E, α x ≤ α_high * (Metric.infDist x A) ^ p_bar

/-- An admissible stage cost $\alpha$ is everywhere nonnegative. -/
theorem IsAdmissibleStageCost.nonneg {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (x : E) :
    0 ≤ α x :=
  (mul_nonneg (le_of_lt hα.α_low_pos) (Real.rpow_nonneg Metric.infDist_nonneg p_bar)).trans
    (hα.lower_bound x)

/-- An admissible stage cost with $\bar{p} > 0$ vanishes on $\mathcal{A}$. -/
theorem IsAdmissibleStageCost.eq_zero_of_mem {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) {x : E} (hx : x ∈ A) (hp : 0 < p_bar) :
    α x = 0 := by
  have hle := hα.upper_bound x
  rw [Metric.infDist_zero_of_mem hx, Real.zero_rpow (ne_of_gt hp), mul_zero] at hle
  exact le_antisymm hle (hα.nonneg x)

/-- An admissible stage cost is strictly positive outside the closure of a nonempty target set
$\mathcal{A}$. -/
theorem IsAdmissibleStageCost.pos_of_notMem_closure {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) {x : E} (hA : A.Nonempty)
    (hx : x ∉ closure A) :
    0 < α x := by
  have hdist : 0 < Metric.infDist x A := (Metric.infDist_pos_iff_notMem_closure hA).mp hx
  exact (mul_pos hα.α_low_pos (Real.rpow_pos_of_pos hdist p_bar)).trans_le (hα.lower_bound x)

/-- The set-based stage cost $\Psi : \mathcal{K}(E) \to \mathbb{R}$ defined by
$\Psi(X) = \inf_{y \in X} \alpha(y)$ (`\eqref{eq:Psi}`). -/
noncomputable def setStageCost {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) : ℝ :=
  sInf (α '' (X : Set E))

/-- Unfolding lemma for `setStageCost`. -/
theorem setStageCost_def {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    setStageCost α X = sInf (α '' (X : Set E)) := by
  rfl

/-- On a singleton $\{x\}$, $\Psi(\{x\}) = \alpha(x)$. -/
@[simp, grind =]
theorem setStageCost_singleton {E : Type*} [TopologicalSpace E] (α : E → ℝ) (x : E) :
    setStageCost α {x} = α x := by
  simp [setStageCost]

/-- If $\alpha$ is everywhere nonnegative, then $\Psi(X) \ge 0$ for all $X \in \mathcal{K}(E)$. -/
theorem setStageCost_nonneg {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (X : NonemptyCompacts E) :
    0 ≤ setStageCost α X :=
  Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; exact hα x)

/-- The extended-real set-based value function $\mathcal{V} : \mathcal{K}(E) \to [0, \infty]$
defined by $\mathcal{V}(X) = \sum_{k=0}^\infty \Psi(\mathcal{R}(X, k))$ (`\eqref{eq:Lyapunov1}`).
-/
noncomputable def setValueV {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (setStageCost α (reachableCompacts f hf U X k))

/-- Unfolding lemma for `setValueV`. -/
theorem setValueV_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueV f hf U α X =
      ∑' k : ℕ, ENNReal.ofReal (setStageCost α (reachableCompacts f hf U X k)) := by
  rfl

/-- The real-valued projection of the value function $\mathcal{V}(X)$ (taking value
$(\mathcal{V}(X)).\mathrm{toReal}$). -/
noncomputable def setValueVReal {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) : ℝ :=
  (setValueV f hf U α X).toReal

/-- Unfolding lemma for `setValueVReal`. -/
theorem setValueVReal_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueVReal f hf U α X = (setValueV f hf U α X).toReal := by
  rfl

/-- The Kruzhkov-transformed set-based value function $\mathcal{W} : \mathcal{K}(E) \to [0, 1]$
defined by $\mathcal{W}(X) = 1 - \exp(-\mathcal{V}(X))$ with the convention $\exp(-\infty) = 0$
(`\eqref{eq:Lyapunov2}`). -/
noncomputable def setValueW {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) : ℝ :=
  if setValueV f hf U α X = ⊤ then 1 else 1 - Real.exp (-(setValueV f hf U α X).toReal)

/-- Unfolding lemma for `setValueW`. -/
theorem setValueW_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueW f hf U α X =
      if setValueV f hf U α X = ⊤ then 1 else 1 - Real.exp (-(setValueV f hf U α X).toReal) := by
  rfl

/-- The singleton finiteness domain
$\mathbb{V}_\infty = \{x \in E \mid \mathcal{V}(\{x\}) < \infty\}$ (Theorem 2). -/
def sublevelVInfty {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) : Set E :=
  {x : E | setValueV f hf U α {x} < ⊤}

/-- The singleton sublevel domain $\mathbb{W}_1 = \{x \in E \mid \mathcal{W}(\{x\}) < 1\}$
(Theorem 2). -/
def sublevelWOne {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) : Set E :=
  {x : E | setValueW f hf U α {x} < 1}

/-- Unfolding lemma for `sublevelVInfty`. -/
theorem sublevelVInfty_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) :
    sublevelVInfty f hf U α = {x : E | setValueV f hf U α {x} < ⊤} := by
  rfl

/-- Unfolding lemma for `sublevelWOne`. -/
theorem sublevelWOne_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) :
    sublevelWOne f hf U α = {x : E | setValueW f hf U α {x} < 1} := by
  rfl

/-- Membership characterization for `sublevelVInfty`. -/
@[simp, grind =]
lemma mem_sublevelVInfty_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {x : E} :
    x ∈ sublevelVInfty f hf U α ↔ setValueV f hf U α {x} < ⊤ := by
  rfl

/-- Membership characterization for `sublevelWOne`. -/
@[simp, grind =]
lemma mem_sublevelWOne_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {x : E} :
    x ∈ sublevelWOne f hf U α ↔ setValueW f hf U α {x} < 1 := by
  rfl

/-- The first Zubov stage multiplier $\xi(X) = 1 - \exp(-\Psi(X))$ (`\eqref{eq:xi}`). -/
noncomputable def zubovXi {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) : ℝ :=
  1 - Real.exp (-setStageCost α X)

/-- Unfolding lemma for `zubovXi`. -/
theorem zubovXi_def {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    zubovXi α X = 1 - Real.exp (-setStageCost α X) := by
  rfl

/-- The second Zubov stage multiplier $\beta(X) = \exp(\Psi(X)) - 1$ (`\eqref{eq:beta}`). -/
noncomputable def zubovBeta {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) : ℝ :=
  Real.exp (setStageCost α X) - 1

/-- Unfolding lemma for `zubovBeta`. -/
theorem zubovBeta_def {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    zubovBeta α X = Real.exp (setStageCost α X) - 1 := by
  rfl

/-- Algebraic identity $1 - \xi(X) = \exp(-\Psi(X))$. -/
@[simp, grind =]
theorem one_sub_zubovXi {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    1 - zubovXi α X = Real.exp (-setStageCost α X) := by
  rw [zubovXi_def]
  ring

/-- Algebraic identity $1 + \beta(X) = \exp(\Psi(X))$. -/
@[simp, grind =]
theorem one_add_zubovBeta {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    1 + zubovBeta α X = Real.exp (setStageCost α X) := by
  rw [zubovBeta_def]
  ring

end Papers.arxiv_2604_00305
