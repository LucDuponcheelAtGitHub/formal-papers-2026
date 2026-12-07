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

public import Papers.arxiv_2604_00305.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-!
# Reachable Sets, Controlled Invariance, and Domain of Stabilization

This module formalizes Sections II and III of Mohamed Serry, S. Sivaranjani, and Jun Liu,
*"Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
Input-Constrained Discrete-Time Systems"* (`arXiv:2604.00305v2`), inside
`namespace Papers.arxiv_2604_00305`.

## Main results

* `continuous_setStepMap`, `continuous_setStepMap_hausdorffDist`: Continuity of the one-step set
  map $F(X) = f(X, U)$ on `NonemptyCompacts E` (Vietoris and Hausdorff metric).
* `concatSignal_mem_admissibleSignals`, `autonomousRollout_concatSignal_eq_left`,
  `autonomousRollout_concatSignal_add`: Signal concatenation and rollout cocycle laws.
* `reachableSet_add`, `reachableCompacts_semigroup`, `continuous_reachableCompacts`,
  `continuous_reachableCompacts_hausdorffDist`: Lemma 1.
* `exists_admissibleSignal_mem_of_isControlInvariantSet`: Infinite-horizon invariance from
  `Dynamics.IsControlInvariantSet`.
* `IsLocallyLpStabilizable.tendsto_lam_zero`, `IsLocallyLpStabilizable.summable_rpow_of_le`,
  `IsLocallyLpStabilizable.tendsto_tsum_rpow_zero`,
  `IsLocallyLpStabilizable.isControlInvariantSet`, `IsLocallyLpStabilizable.of_exponential`:
  Consequences and exponential sufficient criterion for Assumption 1.
* `domainOfStabilization_eq_setOf_tendsto_infDist`, `isOpen_domainOfStabilization`: Reachable-set
  infimum characterization and openness of $\mathcal{D}_{\mathcal{A}}$.

## Source correspondence

* Section II (`\label{sec:Preliminaries}`, lines 181–196) and Section III
  (`\label{sec:ProblemFormulation}`, lines 197–271):
  - Continuity of $F$ (line 211): `continuous_setStepMap`, `continuous_setStepMap_hausdorffDist`.
  - Lemma 1 (`\label{lem:SemiGroup}`, lines 223–228): `reachableCompacts_semigroup`,
    `continuous_reachableCompacts`, `continuous_reachableCompacts_hausdorffDist`.
  - Controlled invariant sets (lines 229–233):
    `exists_admissibleSignal_mem_of_isControlInvariantSet`.
  - Assumption 1 (`\label{Assumptions}`, lines 237–252): `IsLocallyLpStabilizable` lemmas.
  - Domain of stabilization $\mathcal{D}_{\mathcal{A}}$ (lines 257–270):
    `domainOfStabilization_eq_setOf_tendsto_infDist`, `isOpen_domainOfStabilization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology

/-! ### 1. Continuity of the One-Step Set Map $F$ (Vietoris and Hausdorff) -/

/-- For any $x \in X$, the one-step image of the singleton $\{x\}$ is contained in $F(X)$. -/
theorem setStepMap_singleton_le_of_mem {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {x : E} {X : NonemptyCompacts E} (hx : x ∈ X) :
    setStepMap f hf U {x} ≤ setStepMap f hf U X := by
  apply setStepMap_mono
  intro z hz
  rw [NonemptyCompacts.mem_singleton] at hz
  exact hz ▸ hx

/-- The one-step set map $F : \mathcal{K}(E) \to \mathcal{K}(E)$ is continuous with respect to the
Vietoris topology (and hence the Hausdorff metric). -/
theorem continuous_setStepMap {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) :
    Continuous (setStepMap f hf U) := by
  have hfn : setStepMap f hf U =
      NonemptyCompacts.map (Function.uncurry f) hf ∘ fun X ↦ X ×ˢ U :=
    funext (setStepMap_def f hf U)
  rw [hfn]
  exact hf.nonemptyCompacts_map.comp
    (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_const))

/-- When $E$ is a metric space, the one-step set map $F$ is continuous with respect to the
Hausdorff distance $\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}$ (`ArxiV.tex:211`). -/
theorem continuous_setStepMap_hausdorffDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E,
      Metric.hausdorffDist (Y : Set E) X < δ →
        Metric.hausdorffDist (setStepMap f hf U Y : Set E) (setStepMap f hf U X) < ε := by
  rcases Metric.continuousAt_iff.mp (continuous_setStepMap f hf U).continuousAt ε hε with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  rw [← NonemptyCompacts.dist_eq] at hY ⊢
  exact hδ hY

/-! ### 2. Trajectories and Signal Concatenation -/

/-- One-step shift property of trajectories:
$\varphi_x^\pi(k + 1) = \varphi_{f(x, \pi(0))}^{\pi(\cdot + 1)}(k)$. -/
theorem autonomousRollout_add_one {E U_sp : Type*} (f : E → U_sp → E) (x : E) (π : ℕ → U_sp)
    (k : ℕ) :
    Dynamics.autonomousRollout f x π (k + 1) =
      Dynamics.autonomousRollout f (f x (π 0)) (fun j ↦ π (j + 1)) k := by
  rw [Nat.add_comm k 1, Dynamics.autonomousRollout_add f x π 1 k]
  simp [Nat.add_comm 1]

/-- For a fixed input signal $\pi$ and time $k$, the state map $x \mapsto \varphi_x^\pi(k)$ is
continuous. -/
theorem continuous_autonomousRollout {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f)) (π : ℕ → U_sp) (k : ℕ) :
    Continuous (fun x ↦ Dynamics.autonomousRollout f x π k) := by
  induction k with
  | zero =>
    simp only [Dynamics.autonomousRollout_zero]
    exact continuous_id
  | succ k ih =>
    change Continuous
      (Function.uncurry f ∘ fun x ↦ (Dynamics.autonomousRollout f x π k, π k))
    exact hf.comp (ih.prodMk continuous_const)

/-- The concatenation of two admissible input signals is admissible. -/
theorem concatSignal_mem_admissibleSignals {U_sp : Type*} {U : Set U_sp} {K : ℕ}
    {π₁ π₂ : ℕ → U_sp} (h₁ : π₁ ∈ admissibleSignals U) (h₂ : π₂ ∈ admissibleSignals U) :
    concatSignal K π₁ π₂ ∈ admissibleSignals U := by
  rw [mem_admissibleSignals_iff] at h₁ h₂ ⊢
  intro k
  by_cases hk : k < K
  · rw [concatSignal_lt hk]
    exact h₁ k
  · simp [concatSignal_def, hk, h₂ (k - K)]

/-- Up to the switching time $K$, the trajectory under `concatSignal K π₁ π₂` coincides with the
trajectory under $\pi_1$. -/
theorem autonomousRollout_concatSignal_eq_left {E U_sp : Type*} (f : E → U_sp → E) (x : E)
    (K : ℕ) (π₁ π₂ : ℕ → U_sp) {k : ℕ} (hk : k ≤ K) :
    Dynamics.autonomousRollout f x (concatSignal K π₁ π₂) k =
      Dynamics.autonomousRollout f x π₁ k :=
  Dynamics.autonomousRollout_congr_control
    (fun _ hj ↦ concatSignal_lt (lt_of_lt_of_le hj hk) π₁ π₂)

/-- At time $K + k$, the trajectory under `concatSignal K π₁ π₂` equals the trajectory under
$\pi_2$ started from $\varphi_x^{\pi_1}(K)$ at time $k$. -/
theorem autonomousRollout_concatSignal_add {E U_sp : Type*} (f : E → U_sp → E) (x : E)
    (K k : ℕ) (π₁ π₂ : ℕ → U_sp) :
    Dynamics.autonomousRollout f x (concatSignal K π₁ π₂) (K + k) =
      Dynamics.autonomousRollout f (Dynamics.autonomousRollout f x π₁ K) π₂ k := by
  rw [Dynamics.autonomousRollout_add,
    autonomousRollout_concatSignal_eq_left f x K π₁ π₂ le_rfl]
  simp only [concatSignal_add]

/-! ### 3. Reachable Sets and Lemma 1 -/

/-- Reachable sets are monotone with respect to the initial set $X$. -/
theorem reachableSet_mono {E U_sp : Type*} {f : E → U_sp → E} {U : Set U_sp} {X Y : Set E}
    (hXY : X ⊆ Y) (k : ℕ) :
    reachableSet f U X k ⊆ reachableSet f U Y k := by
  intro y hy
  rw [mem_reachableSet_iff] at hy ⊢
  rcases hy with ⟨x, hx, π, hπ, rfl⟩
  exact ⟨x, hXY hx, π, hπ, rfl⟩

/-- Any trajectory state $\varphi_x^\pi(k)$ from $x \in X$ under an admissible signal $\pi$ lies
in $\mathcal{R}(X, k)$. -/
theorem autonomousRollout_mem_reachableSet {E U_sp : Type*} {f : E → U_sp → E} {U : Set U_sp}
    {x : E} {X : Set E} (hx : x ∈ X) {π : ℕ → U_sp} (hπ : π ∈ admissibleSignals U) (k : ℕ) :
    Dynamics.autonomousRollout f x π k ∈ reachableSet f U X k := by
  rw [mem_reachableSet_iff]
  exact ⟨x, hx, π, hπ, rfl⟩

/-- At time $k = 0$, the reachable set $\mathcal{R}(X, 0)$ equals $X$ whenever $U$ is nonempty. -/
theorem reachableSet_zero {E U_sp : Type*} (f : E → U_sp → E) {U : Set U_sp} (hU : U.Nonempty)
    (X : Set E) :
    reachableSet f U X 0 = X := by
  ext y
  simp only [mem_reachableSet_iff, mem_admissibleSignals_iff, Dynamics.autonomousRollout_zero]
  constructor
  · rintro ⟨x, hx, _, _, rfl⟩
    exact hx
  · intro hy
    rcases hU with ⟨u₀, hu₀⟩
    exact ⟨y, hy, fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩

/-- Recursive step for reachable sets: $\mathcal{R}(X, k + 1) = f(\mathcal{R}(X, k), U)$. -/
theorem reachableSet_succ_eq_image {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp)
    (X : Set E) (k : ℕ) :
    reachableSet f U X (k + 1) = Function.uncurry f '' (reachableSet f U X k ×ˢ U) := by
  ext y
  simp only [mem_reachableSet_iff, mem_admissibleSignals_iff, Set.mem_image, Set.mem_prod,
    Prod.exists, Function.uncurry_apply_pair]
  constructor
  · rintro ⟨x, hx, π, hπ, rfl⟩
    exact ⟨Dynamics.autonomousRollout f x π k, π k, ⟨⟨x, hx, π, hπ, rfl⟩, hπ k⟩, rfl⟩
  · rintro ⟨z, u, ⟨⟨x, hx, π, hπ, rfl⟩, hu⟩, rfl⟩
    refine ⟨x, hx, fun j ↦ if j = k then u else π j, ?_, ?_⟩
    · intro j
      by_cases hjk : j = k
      · simp [hjk, hu]
      · simp [hjk, hπ j]
    · simp only [Dynamics.autonomousRollout_succ, ↓reduceIte]
      congr 1
      refine Dynamics.autonomousRollout_congr_control (fun j hj ↦ ?_)
      simp [ne_of_lt hj]

/-- Pre-composition step for reachable sets:
$\mathcal{R}(X, k + 1) = \mathcal{R}(f(X, U), k)$. -/
theorem reachableSet_succ_eq_step {E U_sp : Type*} (f : E → U_sp → E) {U : Set U_sp}
    (hU : U.Nonempty) (X : Set E) (k : ℕ) :
    reachableSet f U X (k + 1) = reachableSet f U (Function.uncurry f '' (X ×ˢ U)) k := by
  induction k with
  | zero =>
    rw [reachableSet_succ_eq_image, reachableSet_zero f hU X,
      reachableSet_zero f hU (Function.uncurry f '' (X ×ˢ U))]
  | succ k ih =>
    rw [reachableSet_succ_eq_image f U X (k + 1), ih,
      ← reachableSet_succ_eq_image f U (Function.uncurry f '' (X ×ˢ U)) k]

/-- Semigroup property for set-theoretic reachable sets:
$\mathcal{R}(X, m + k) = \mathcal{R}(\mathcal{R}(X, m), k)$. -/
theorem reachableSet_add {E U_sp : Type*} (f : E → U_sp → E) {U : Set U_sp} (hU : U.Nonempty)
    (X : Set E) (m k : ℕ) :
    reachableSet f U X (m + k) = reachableSet f U (reachableSet f U X m) k := by
  induction k with
  | zero => rw [Nat.add_zero, reachableSet_zero f hU]
  | succ k ih =>
    rw [← Nat.add_assoc, reachableSet_succ_eq_image, ih, ← reachableSet_succ_eq_image]

/-- The underlying set of `reachableCompacts f hf U X k` coincides with the trajectory-based
reachable set `reachableSet f U X k`. -/
@[simp, grind =]
theorem coe_reachableCompacts {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) :
    (reachableCompacts f hf U X k : Set E) = reachableSet f (U : Set U_sp) (X : Set E) k := by
  induction k with
  | zero => rw [reachableCompacts_zero, reachableSet_zero f U.nonempty]
  | succ k ih =>
    rw [reachableCompacts_succ_eq_setStepMap, coe_setStepMap, ih, ← reachableSet_succ_eq_image]

/-- Membership in `reachableCompacts f hf U X k` is equivalent to reachability along an admissible
trajectory at step $k$. -/
@[simp, grind =]
lemma mem_reachableCompacts_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) {y : E} :
    y ∈ reachableCompacts f hf U X k ↔
      ∃ x ∈ X, ∃ π ∈ admissibleSignals (U : Set U_sp),
        y = Dynamics.autonomousRollout f x π k := by
  change y ∈ (reachableCompacts f hf U X k : Set E) ↔ _
  simp [coe_reachableCompacts, mem_reachableSet_iff]

/-- Compact reachable sets are monotone with respect to inclusion. -/
theorem reachableCompacts_mono {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {X Y : NonemptyCompacts E} (hXY : X ≤ Y) (k : ℕ) :
    reachableCompacts f hf U X k ≤ reachableCompacts f hf U Y k := by
  change (reachableCompacts f hf U X k : Set E) ⊆ (reachableCompacts f hf U Y k : Set E)
  rw [coe_reachableCompacts, coe_reachableCompacts]
  exact reachableSet_mono hXY k

/-- The reachable set of a compact set $X$ at step $k$ is the union of the reachable sets of
its singleton points $\{x\}$ for $x \in X$. -/
theorem reachableCompacts_iUnion_singleton {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) (k : ℕ) :
    (reachableCompacts f hf U X k : Set E) =
      ⋃ x ∈ (X : Set E), (reachableCompacts f hf U {x} k : Set E) := by
  ext y
  simp [coe_reachableCompacts, mem_reachableSet_iff]

/-- The $(k + 1)$-step reachable set from a singleton $\{x\}$ decomposes as the union over
$u \in U$ of the $k$-step reachable sets from $\{f(x, u)\}$. -/
theorem reachableCompacts_singleton_succ_iUnion {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (x : E) (k : ℕ) :
    (reachableCompacts f hf U {x} (k + 1) : Set E) =
      ⋃ u ∈ (U : Set U_sp), (reachableCompacts f hf U {f x u} k : Set E) := by
  rw [reachableCompacts_succ_eq_step, reachableCompacts_iUnion_singleton]
  ext y
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_setStepMap_singleton_iff]
  constructor
  · rintro ⟨z, ⟨u, hu, rfl⟩, hy⟩
    exact ⟨u, hu, hy⟩
  · rintro ⟨u, hu, hy⟩
    exact ⟨f x u, ⟨u, hu, rfl⟩, hy⟩

/-- **Lemma 1** (`\label{lem:SemiGroup}`, semigroup identities): For every
$X \in \mathcal{K}(E)$ and every $k \ge 1$,
$\mathcal{R}(X, k) = F(\mathcal{R}(X, k - 1)) = \mathcal{R}(F(X), k - 1) = F^k(X)$. -/
theorem reachableCompacts_semigroup {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (X : NonemptyCompacts E) {k : ℕ} (hk : 1 ≤ k) :
    reachableCompacts f hf U X k = setStepMap f hf U (reachableCompacts f hf U X (k - 1)) ∧
      setStepMap f hf U (reachableCompacts f hf U X (k - 1)) =
        reachableCompacts f hf U (setStepMap f hf U X) (k - 1) ∧
      reachableCompacts f hf U (setStepMap f hf U X) (k - 1) = (setStepMap f hf U)^[k] X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  refine ⟨reachableCompacts_succ_eq_setStepMap f hf U X m, ?_, ?_⟩
  · rw [← reachableCompacts_succ_eq_setStepMap, reachableCompacts_succ_eq_step]
  · rw [← reachableCompacts_succ_eq_step, reachableCompacts_def]

/-- **Lemma 1** (`\label{lem:SemiGroup}`, Vietoris continuity): For fixed $k \in \mathbb{N}$, the
reachable set map $X \mapsto \mathcal{R}(X, k)$ on $\mathcal{K}(E)$ is continuous. -/
theorem continuous_reachableCompacts {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (k : ℕ) :
    Continuous (fun X : NonemptyCompacts E ↦ reachableCompacts f hf U X k) := by
  have hfn : (fun X : NonemptyCompacts E ↦ reachableCompacts f hf U X k) =
      (setStepMap f hf U)^[k] :=
    funext (fun X ↦ reachableCompacts_def f hf U X k)
  rw [hfn]
  exact (continuous_setStepMap f hf U).iterate k

/-- **Lemma 1** (`\label{lem:SemiGroup}`, Hausdorff metric continuity): When $E$ is a metric
space, $X \mapsto \mathcal{R}(X, k)$ is continuous with respect to $\mathbf{d}_{\mathrm{H}}$. -/
theorem continuous_reachableCompacts_hausdorffDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (k : ℕ) (X : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E,
      Metric.hausdorffDist (Y : Set E) X < δ →
        Metric.hausdorffDist
          (reachableCompacts f hf U Y k : Set E) (reachableCompacts f hf U X k) < ε := by
  rcases Metric.continuousAt_iff.mp
      (continuous_reachableCompacts f hf U k).continuousAt ε hε with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  rw [← NonemptyCompacts.dist_eq] at hY ⊢
  exact hδ hY

/-! ### 4. Controlled Invariant Sets, Assumption 1, and Domain of Stabilization -/

/-- From any initial state $x \in \mathcal{A}$ in a controlled invariant set $\mathcal{A}$
(`Dynamics.IsControlInvariantSet`) with nonempty input constraint set $U$, there exists an
admissible input signal keeping the trajectory in $\mathcal{A}$ for all $k \in \mathbb{N}$. -/
theorem exists_admissibleSignal_mem_of_isControlInvariantSet {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E}
    (hA : Dynamics.IsControlInvariantSet f Set.univ U A)
    (hU : U.Nonempty) {x : E} (hx : x ∈ A) :
    ∃ π ∈ admissibleSignals U, ∀ k, Dynamics.autonomousRollout f x π k ∈ A := by
  classical
  let g : E → U_sp := fun y ↦ if hy : y ∈ A then (hA.exists_step_mem hy).choose else hU.some
  have hgU : ∀ y, g y ∈ U := by
    intro y
    dsimp [g]
    split_ifs with hy
    · exact (hA.exists_step_mem hy).choose_spec.1
    · exact hU.some_mem
  have hgA : ∀ y ∈ A, f y (g y) ∈ A := by
    intro y hy
    simp [g, hy, (hA.exists_step_mem hy).choose_spec.2]
  let step : E → E := fun y ↦ f y (g y)
  let π : ℕ → U_sp := fun k ↦ g (step^[k] x)
  have hstep : ∀ k, Dynamics.autonomousRollout f x π k = step^[k] x ∧ step^[k] x ∈ A := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Dynamics.autonomousRollout_succ, ih.1]
      exact ⟨rfl, hgA (step^[k] x) ih.2⟩
  refine ⟨π, ?_, fun k ↦ (hstep k).1 ▸ (hstep k).2⟩
  rw [mem_admissibleSignals_iff]
  exact fun k ↦ hgU (step^[k] x)

/-- Under local $\ell_p$-stabilizability, for every $s \in [0, r]$, $\lambda(s, k) \to 0$ as
$k \to \infty$. -/
theorem IsLocallyLpStabilizable.tendsto_lam_zero {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {s : ℝ} (hs : s ∈ Set.Icc 0 r) :
    Filter.Tendsto (fun k ↦ lam s k) Filter.atTop (nhds 0) := by
  have hr_mem : r ∈ Set.Icc 0 r := ⟨le_of_lt h.r_pos, le_rfl⟩
  have hp_ne : p ≠ 0 := ne_of_gt h.p_pos
  have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr h.p_pos
  have h_rpow_zero : Filter.Tendsto (fun k ↦ (lam r k) ^ p) Filter.atTop (nhds 0) :=
    h.summable_lam_rpow.tendsto_atTop_zero
  have h_cont : ContinuousAt (fun t : ℝ ↦ t ^ p⁻¹) 0 :=
    continuousAt_id.rpow_const (Or.inr (le_of_lt hpinv_pos))
  have hr_zero : Filter.Tendsto (fun k ↦ lam r k) Filter.atTop (nhds 0) := by
    have hcomp := h_cont.tendsto.comp h_rpow_zero
    rw [Real.zero_rpow (ne_of_gt hpinv_pos)] at hcomp
    refine hcomp.congr (fun k ↦ ?_)
    dsimp
    rw [← Real.rpow_mul (h.lam_nonneg hr_mem k), mul_inv_cancel₀ hp_ne, Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_zero
    (fun k ↦ h.lam_nonneg hs k) (fun k ↦ h.monotoneOn_lam k hs hr_mem hs.2)

/-- Under local $\ell_p$-stabilizability, $\sum_{k=0}^\infty \lambda(s, k)^{\bar{p}} < \infty$
for every $\bar{p} \ge p$ and every $s \in [0, r]$. -/
theorem IsLocallyLpStabilizable.summable_rpow_of_le {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {p_bar : ℝ} (hp : p ≤ p_bar)
    {s : ℝ} (hs : s ∈ Set.Icc 0 r) :
    Summable (fun k ↦ (lam s k) ^ p_bar) := by
  have hr_mem : r ∈ Set.Icc 0 r := ⟨le_of_lt h.r_pos, le_rfl⟩
  have h_ev : ∀ᶠ k in Filter.atTop, lam s k ≤ 1 :=
    (h.tendsto_lam_zero hs).eventually (ge_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (h.lam_nonneg hs (k + N)) p_bar) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr h.summable_lam_rpow)
  rcases eq_or_lt_of_le (h.lam_nonneg hs (k + N)) with hzero | hpos
  · rw [← hzero, Real.zero_rpow (ne_of_gt (lt_of_lt_of_le h.p_pos hp))]
    exact Real.rpow_nonneg (h.lam_nonneg hr_mem (k + N)) p
  · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hN (k + N) (Nat.le_add_left N k)) hp).trans
      (Real.rpow_le_rpow (h.lam_nonneg hs (k + N))
        (h.monotoneOn_lam (k + N) hs hr_mem hs.2) (le_of_lt h.p_pos))

/-- The series $\sum_{k=0}^\infty \lambda(s, k)^{\bar{p}}$ is monotone in $s \in [0, r]$ for
any $\bar{p} \ge p$. -/
theorem IsLocallyLpStabilizable.tsum_rpow_le {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {p_bar : ℝ} (hp : p ≤ p_bar)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ r) :
    (∑' k, (lam s₁ k) ^ p_bar) ≤ ∑' k, (lam s₂ k) ^ p_bar := by
  have hs₁_mem : s₁ ∈ Set.Icc 0 r := ⟨hs₁, hs₁₂.trans hs₂⟩
  have hs₂_mem : s₂ ∈ Set.Icc 0 r := ⟨hs₁.trans hs₁₂, hs₂⟩
  have hp_bar_pos : 0 < p_bar := lt_of_lt_of_le h.p_pos hp
  refine (h.summable_rpow_of_le hp hs₁_mem).tsum_le_tsum (fun k ↦ ?_)
    (h.summable_rpow_of_le hp hs₂_mem)
  exact Real.rpow_le_rpow (h.lam_nonneg hs₁_mem k)
    (h.monotoneOn_lam k hs₁_mem hs₂_mem hs₁₂) (le_of_lt hp_bar_pos)

/-- As $s \to 0^+$ in $[0, r]$, the infinite series $\sum_{k=0}^\infty \lambda(s, k)^{\bar{p}}$
converges to $0$. -/
theorem IsLocallyLpStabilizable.tendsto_tsum_rpow_zero {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {p_bar : ℝ} (hp : p ≤ p_bar) :
    Filter.Tendsto (fun s ↦ ∑' k, (lam s k) ^ p_bar) (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
  have hr_mem : r ∈ Set.Icc 0 r := ⟨le_of_lt h.r_pos, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, le_of_lt h.r_pos⟩
  have hp_bar_pos : 0 < p_bar := lt_of_lt_of_le h.p_pos hp
  have hr_sum : Summable (fun k ↦ (lam r k) ^ p_bar) := h.summable_rpow_of_le hp hr_mem
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases (Metric.tendsto_atTop.mp hr_sum.hasSum.tendsto_sum_nat) (ε / 2) hε2 with ⟨N, hN⟩
  have hN_bound := hN N le_rfl
  have hr_tail_nonneg : 0 ≤ ∑' k, (lam r (k + N)) ^ p_bar :=
    tsum_nonneg (fun k ↦ Real.rpow_nonneg (h.lam_nonneg hr_mem (k + N)) p_bar)
  have hr_tail_lt : (∑' k, (lam r (k + N)) ^ p_bar) < ε / 2 := by
    have hsplit := hr_sum.sum_add_tsum_nat_add N
    rw [Real.dist_eq] at hN_bound
    have hdiff : (∑' k, (lam r k) ^ p_bar) - (∑ k ∈ Finset.range N, (lam r k) ^ p_bar) =
        ∑' k, (lam r (k + N)) ^ p_bar := by linarith
    have habs : |∑ k ∈ Finset.range N, (lam r k) ^ p_bar - ∑' k, (lam r k) ^ p_bar| =
        ∑' k, (lam r (k + N)) ^ p_bar := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg hr_tail_nonneg]
    linarith
  let F : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range N, (lam s k) ^ p_bar
  have hF_tendsto : Filter.Tendsto F (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
    have h_sum_lim : ∀ n : ℕ, Filter.Tendsto
        (fun s ↦ ∑ k ∈ Finset.range n, (lam s k) ^ p_bar)
        (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
      intro n
      induction n with
      | zero => simp [tendsto_const_nhds]
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        have hm_lim : Filter.Tendsto (fun s ↦ lam s m) (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
          simpa [h.lam_zero m] using (h.continuousOn_lam m 0 h0_mem).tendsto
        have hm_rpow : Filter.Tendsto (fun s ↦ (lam s m) ^ p_bar)
            (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
          simpa [Real.zero_rpow (ne_of_gt hp_bar_pos)] using
            hm_lim.rpow_const (Or.inr (le_of_lt hp_bar_pos))
        simpa using ih.add hm_rpow
    exact h_sum_lim N
  have hF_ev : ∀ᶠ s in nhdsWithin 0 (Set.Icc 0 r), dist (F s) 0 < ε / 2 :=
    (Metric.tendsto_nhds.mp hF_tendsto) (ε / 2) hε2
  filter_upwards [hF_ev, self_mem_nhdsWithin] with s hs_F hs_mem
  have hs_sum : Summable (fun k ↦ (lam s k) ^ p_bar) := h.summable_rpow_of_le hp hs_mem
  have hs_nonneg : 0 ≤ ∑' k, (lam s k) ^ p_bar :=
    tsum_nonneg (fun k ↦ Real.rpow_nonneg (h.lam_nonneg hs_mem k) p_bar)
  have hs_tail_le : (∑' k, (lam s (k + N)) ^ p_bar) ≤ ∑' k, (lam r (k + N)) ^ p_bar := by
    refine ((summable_nat_add_iff N).mpr hs_sum).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hr_sum)
    exact Real.rpow_le_rpow (h.lam_nonneg hs_mem (k + N))
      (h.monotoneOn_lam (k + N) hs_mem hr_mem hs_mem.2) (le_of_lt hp_bar_pos)
  have hFs_lt : F s < ε / 2 := by
    rw [Real.dist_eq, sub_zero] at hs_F
    exact (le_abs_self (F s)).trans_lt hs_F
  have hsum_split : (∑' k, (lam s k) ^ p_bar) = F s + ∑' k, (lam s (k + N)) ^ p_bar :=
    (hs_sum.sum_add_tsum_nat_add N).symm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nonneg, hsum_split]
  linarith

/-- Any nonempty closed set $\mathcal{A}$ satisfying Assumption 1 (`IsLocallyLpStabilizable`) is a
controlled invariant set (`Dynamics.IsControlInvariantSet`). -/
theorem IsLocallyLpStabilizable.isControlInvariantSet {E U_sp : Type*} [MetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) (hA_closed : IsClosed A) (hA_ne : A.Nonempty) :
    Dynamics.IsControlInvariantSet f Set.univ U A := by
  refine ⟨Set.subset_univ A, fun x hx ↦ ?_⟩
  have hdist0 : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem hx
  rcases h.exists_stabilizing_signal x (hdist0.symm ▸ le_of_lt h.r_pos) with ⟨π, hπ, hbound⟩
  rw [mem_admissibleSignals_iff] at hπ
  have h1 := hbound 1
  rw [Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero, hdist0, h.lam_zero 1,
    mul_zero] at h1
  have hdist1 : Metric.infDist (f x (π 0)) A = 0 :=
    le_antisymm h1 Metric.infDist_nonneg
  exact ⟨π 0, hπ 0, (hA_closed.mem_iff_infDist_zero hA_ne).mpr hdist1⟩

/-- Under Assumption 1, every state $x$ within distance $r$ of $\mathcal{A}$ belongs to the
domain of stabilization $\mathcal{D}_{\mathcal{A}}$. -/
theorem mem_domainOfStabilization_of_infDist_le {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) {x : E} (hx : Metric.infDist x A ≤ r) :
    x ∈ domainOfStabilization f U A := by
  rcases h.exists_stabilizing_signal x hx with ⟨π, hπ, hbound⟩
  rw [mem_domainOfStabilization_iff]
  refine ⟨π, hπ, ?_⟩
  have h_lam_tendsto : Filter.Tendsto (fun k ↦ M * lam (Metric.infDist x A) k)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (h.tendsto_lam_zero ⟨Metric.infDist_nonneg, hx⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lam_tendsto
    (fun _ ↦ Metric.infDist_nonneg) hbound

/-- Under Assumption 1, the target set $\mathcal{A}$ is contained in $\mathcal{D}_{\mathcal{A}}$. -/
theorem subset_domainOfStabilization {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) :
    A ⊆ domainOfStabilization f U A := by
  intro x hx
  refine mem_domainOfStabilization_of_infDist_le h ?_
  rw [Metric.infDist_zero_of_mem hx]
  exact le_of_lt h.r_pos

/-- Under Assumption 1, if an admissible signal $\pi_1$ drives $x$ into the $r$-neighborhood of
$\mathcal{A}$ at some finite step $K$, then $x \in \mathcal{D}_{\mathcal{A}}$. -/
theorem mem_domainOfStabilization_of_autonomousRollout_infDist_le {E U_sp : Type*}
    [PseudoMetricSpace E] {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p : ℝ}
    {lam : ℝ → ℕ → ℝ} (h : IsLocallyLpStabilizable f U A r M p lam) {x : E} {π₁ : ℕ → U_sp}
    (hπ₁ : π₁ ∈ admissibleSignals U) {K : ℕ}
    (hK : Metric.infDist (Dynamics.autonomousRollout f x π₁ K) A ≤ r) :
    x ∈ domainOfStabilization f U A := by
  have hK' := mem_domainOfStabilization_of_infDist_le h hK
  rw [mem_domainOfStabilization_iff] at hK' ⊢
  rcases hK' with ⟨π₂, hπ₂, h_tendsto₂⟩
  refine ⟨concatSignal K π₁ π₂, concatSignal_mem_admissibleSignals hπ₁ hπ₂, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  refine h_tendsto₂.congr (fun k ↦ ?_)
  rw [Nat.add_comm k K, autonomousRollout_concatSignal_add]

/-- Equivalent reachable-set characterization of the domain of stabilization (Section III,
`ArxiV.tex:267-269`):
$\mathcal{D}_{\mathcal{A}} = \{x \in E \mid \lim_{k \to \infty}
\inf_{y \in \mathcal{R}(\{x\}, k)} \mathrm{dist}(y, \mathcal{A}) = 0\}$. -/
theorem domainOfStabilization_eq_setOf_tendsto_infDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (A : Set E) {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam) :
    domainOfStabilization f (U : Set U_sp) A =
      {x : E | Filter.Tendsto
        (fun k ↦ sInf ((fun y ↦ Metric.infDist y A) '' (reachableCompacts f hf U {x} k : Set E)))
        Filter.atTop (nhds 0)} := by
  ext x
  simp only [mem_domainOfStabilization_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hπ, h_tendsto⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto
      (fun k ↦ Real.sInf_nonneg (by
        rintro _ ⟨y, _, rfl⟩
        exact Metric.infDist_nonneg))
      (fun k ↦ csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Metric.infDist_nonneg⟩
        (Set.mem_image_of_mem (fun y ↦ Metric.infDist y A) (by
          rw [coe_reachableCompacts]
          exact autonomousRollout_mem_reachableSet (Set.mem_singleton x) hπ k)))
  · intro h_tendsto
    have h_ev : ∀ᶠ k in Filter.atTop,
        sInf ((fun y ↦ Metric.infDist y A) '' (reachableCompacts f hf U {x} k : Set E)) < r :=
      h_tendsto.eventually (gt_mem_nhds h.r_pos)
    rcases h_ev.exists with ⟨K, hK⟩
    have h_ne : ((fun y ↦ Metric.infDist y A) ''
        (reachableCompacts f hf U {x} K : Set E)).Nonempty :=
      (reachableCompacts f hf U {x} K).nonempty.image _
    rcases exists_lt_of_csInf_lt h_ne hK with ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩
    rw [SetLike.mem_coe, mem_reachableCompacts_iff] at hy
    rcases hy with ⟨x', hx', π₁, hπ₁, rfl⟩
    rw [NonemptyCompacts.mem_singleton] at hx'
    subst hx'
    rw [← mem_domainOfStabilization_iff]
    exact mem_domainOfStabilization_of_autonomousRollout_infDist_le h hπ₁ (le_of_lt hy_lt)

/-- The domain of stabilization $\mathcal{D}_{\mathcal{A}}$ is an open subset of $E$
(Section III, `ArxiV.tex:265`). -/
theorem isOpen_domainOfStabilization {E U_sp : Type*} [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (h : IsLocallyLpStabilizable f U A r M p lam) :
    IsOpen (domainOfStabilization f U A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [mem_domainOfStabilization_iff] at hx
  rcases hx with ⟨π₁, hπ₁, h_tendsto⟩
  have h_ev : ∀ᶠ k in Filter.atTop,
      Metric.infDist (Dynamics.autonomousRollout f x π₁ k) A < r :=
    h_tendsto.eventually (gt_mem_nhds h.r_pos)
  rcases h_ev.exists with ⟨K, hK⟩
  have h_cont : Continuous (fun z : E ↦ Metric.infDist (Dynamics.autonomousRollout f z π₁ K) A) :=
    (Metric.continuous_infDist_pt A).comp (continuous_autonomousRollout hf π₁ K)
  have h_open : IsOpen {z : E | Metric.infDist (Dynamics.autonomousRollout f z π₁ K) A < r} :=
    isOpen_Iio.preimage h_cont
  refine Filter.mem_of_superset (h_open.mem_nhds hK) (fun z hz ↦ ?_)
  exact mem_domainOfStabilization_of_autonomousRollout_infDist_le h hπ₁ (le_of_lt hz)

/-- Local exponential stabilizability with decay rate $\gamma \in [0, 1)$, radius $r > 0$,
overshoot $M \ge 1$, and exponent $p > 0$ satisfies Assumption 1 (`IsLocallyLpStabilizable`)
with decay profile $\lambda(s, k) = s \gamma^k$ (`ArxiV.tex:235`). -/
theorem IsLocallyLpStabilizable.of_exponential {E U_sp : Type*} [PseudoMetricSpace E]
    {f : E → U_sp → E} {U : Set U_sp} {A : Set E} {r M p γ : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hp : 0 < p) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h_exp : ∀ x : E, Metric.infDist x A ≤ r →
      ∃ π ∈ admissibleSignals U,
        ∀ k : ℕ, Metric.infDist (Dynamics.autonomousRollout f x π k) A ≤
          M * (Metric.infDist x A * γ ^ k)) :
    IsLocallyLpStabilizable f U A r M p (fun s k ↦ s * γ ^ k) where
  r_pos := hr
  one_le_M := hM
  p_pos := hp
  continuousOn_lam k := (continuous_id.mul continuous_const).continuousOn
  monotoneOn_lam k _ _ _ _ h₁₂ := mul_le_mul_of_nonneg_right h₁₂ (pow_nonneg hγ₀ k)
  lam_zero k := zero_mul (γ ^ k)
  antitone_lam s hs _ _ h₁₂ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ₀ (le_of_lt hγ₁) h₁₂) hs.1
  lam_zero_le s _ := by simp
  summable_lam_rpow := by
    have hgeom : Summable (fun k : ℕ ↦ r ^ p * (γ ^ p) ^ k) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg hγ₀ p)
        (Real.rpow_lt_one hγ₀ hγ₁ hp)).mul_left (r ^ p)
    refine hgeom.congr (fun k ↦ ?_)
    rw [Real.mul_rpow (le_of_lt hr) (pow_nonneg hγ₀ k), ← Real.rpow_natCast,
      ← Real.rpow_mul hγ₀, mul_comm p (k : ℝ), Real.rpow_mul hγ₀, Real.rpow_natCast]
  exists_stabilizing_signal := h_exp

end Papers.arxiv_2604_00305
