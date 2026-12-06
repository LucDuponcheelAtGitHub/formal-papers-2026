/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import PaperLib.Dynamics.Flow.LotkaVolterra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions: Delayed Generalized Lotka–Volterra System and Instability Thresholds

Foundational definitions and structural lemmas for Carlo Cattani's delayed generalized
Lotka–Volterra (DGLV) model of threshold instability and structural recognition
(`arXiv:2606.20685`):

1. **General $n$-species delayed generalized Lotka–Volterra system**:
   - Interaction delays $\delta_{ij} \ge 0$, maximum delay $\delta_{\max} = \sup_{i,j} \delta_{ij}$,
     continuous history space $\mathcal{C} = C([-\delta_{\max}, 0], \iota \to \mathbb{R})$, and
     the non-negative and strictly positive cones $\mathcal{C}_+, \mathcal{C}_{++}$.
   - Delayed Lotka–Volterra vector field
     $F(\phi)_i = \phi(0)_i (r_i + \sum_j a_{ij} \phi(-\delta_{ij})_j)$, local and global
     retarded solutions, and admissible/interior/boundary equilibria.
2. **Five-variable civilizational interaction scheme**:
   - State vector $x(\tau) = (C(\tau), H(\tau), P(\tau), R(\tau), L(\tau))$ on `Fin 5 → ℝ`,
     the $5 \times 5$ interaction matrix $A$, and equivalence with the general DGLV system.
3. **Threshold functional $\Omega$ and delayed recognition**:
   - Structural instability functional $\Omega(x) = \alpha C + \beta H + \gamma P - \eta R - \mu L$,
     partitioning $\mathbb{R}_+^5$ into $\mathcal{S}_\Theta$, $\partial\mathcal{S}_\Theta$, and
     $\mathcal{U}_\Theta$, structural threshold crossing at $\tau^\ast$, component-delayed and
     functionals $\Omega_\delta(\tau), \Omega_\Delta(\tau)$, latent instability, discrete
     sub-threshold accumulation, Intermediate Value Theorem crossing existence, and latent
     instability intervals after a first threshold crossing.

## Main declarations

* `Papers.arxiv_2606_20685.IsInteractionDelay`, `Papers.arxiv_2606_20685.maxDelay`,
  `Papers.arxiv_2606_20685.HistorySpace`, `Papers.arxiv_2606_20685.NonnegHistory`,
  `Papers.arxiv_2606_20685.PosHistory`, `Papers.arxiv_2606_20685.delayedLVField`,
  `Papers.arxiv_2606_20685.IsLocalDelayedLVSol`, `Papers.arxiv_2606_20685.IsGlobalDelayedLVSol`.
* `Papers.arxiv_2606_20685.IsDelayedLVEquilibrium`,
  `Papers.arxiv_2606_20685.IsAdmissibleEquilibrium`,
  `Papers.arxiv_2606_20685.IsInteriorEquilibrium`,
  `Papers.arxiv_2606_20685.IsBoundaryEquilibrium`.
* `Papers.arxiv_2606_20685.civState`, `Papers.arxiv_2606_20685.civilizationalMatrix`,
  `Papers.arxiv_2606_20685.civilizationalDelayedField`,
  `Papers.arxiv_2606_20685.civilizationalDelayedField_eq_delayedLVField`.
* `Papers.arxiv_2606_20685.instabilityFunctional`, `Papers.arxiv_2606_20685.stableRegion`,
  `Papers.arxiv_2606_20685.thresholdSurface`, `Papers.arxiv_2606_20685.unstableRegion`,
  `Papers.arxiv_2606_20685.mem_nonnegOrthant_trichotomy`,
  `Papers.arxiv_2606_20685.IsThresholdCrossing`,
  `Papers.arxiv_2606_20685.recognizedFunctionalUniform`,
  `Papers.arxiv_2606_20685.recognizedFunctionalComponent`,
  `Papers.arxiv_2606_20685.IsLatentInstabilityUniform`,
  `Papers.arxiv_2606_20685.IsLatentInstabilityComponent`,
  `Papers.arxiv_2606_20685.exists_first_thresholdCrossing_of_continuous`,
  `Papers.arxiv_2606_20685.isLatentInstabilityUniform_of_firstCrossing`.

## Source correspondence

* Source: `4_delayed.tex` (`arXiv:2606.20685`):
  - Section 1 & Section 2 (`\label{sec:delayed-recognition}`, `\eqref{eq:general-delayed-lv}`,
    `\eqref{eq:five-variable-vector}`, `\eqref{eq:local-subthreshold}`,
    `\eqref{eq:global-threshold}`, `\eqref{eq:five-variable-delayed-system}`,
    Definition at L182–186).
  - Section 3 (`\label{sec:threshold-functional}`, `\eqref{eq:stable-set}`,
    `\eqref{eq:threshold-surface}`,
    `\eqref{eq:unstable-set}`, `\eqref{eq:omega-recognized}`, `\eqref{eq:omega-component-delays}`).
  - Section 4 (`\label{sec:equilibria-positivity}`, phase spaces $\mathcal{C}, \mathcal{C}_+,
    \mathcal{C}_{++}$ at L858–890, Definition at L1051–1060).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib Set Topology

namespace Papers.arxiv_2606_20685

/-! ### 1. General Delayed Generalized Lotka–Volterra System -/

section DelayedLVBasic

/-- Nonnegativity condition defining **interaction delays** $\delta_{ij} \ge 0$. -/
def IsInteractionDelay {ι : Type*} (δ : ι → ι → ℝ) : Prop :=
  ∀ i j : ι, 0 ≤ δ i j

/-- Definitional unfolding of `IsInteractionDelay`. -/
theorem isInteractionDelay_def {ι : Type*} (δ : ι → ι → ℝ) :
    IsInteractionDelay δ = ∀ i j : ι, 0 ≤ δ i j := rfl

/-- Equational characterization of `IsInteractionDelay`. -/
@[simp, grind =]
theorem isInteractionDelay_iff {ι : Type*} {δ : ι → ι → ℝ} :
    IsInteractionDelay δ ↔ ∀ i j : ι, 0 ≤ δ i j := Iff.rfl

/-- Maximum interaction delay $\delta_{\max} = \sup_{i,j} \delta_{ij}$ (zero when $\iota$ is empty).
-/
noncomputable def maxDelay {ι : Type*} (δ : ι → ι → ℝ) : ℝ :=
  sSup (Set.range fun p : ι × ι ↦ δ p.1 p.2)

/-- Definitional unfolding of `maxDelay`. -/
theorem maxDelay_def {ι : Type*} (δ : ι → ι → ℝ) :
    maxDelay δ = sSup (Set.range fun p : ι × ι ↦ δ p.1 p.2) := rfl

/-- Every pairwise interaction delay is bounded above by `maxDelay δ` when `ι` is finite. -/
theorem le_maxDelay {ι : Type*} [Finite ι] (δ : ι → ι → ℝ) (i j : ι) :
    δ i j ≤ maxDelay δ :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩

/-- When `ι` is finite and all interaction delays are nonnegative, `maxDelay δ ≥ 0`. -/
theorem maxDelay_nonneg {ι : Type*} [Finite ι] {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) :
    0 ≤ maxDelay δ := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · have hr : (Set.range fun p : ι × ι ↦ δ p.1 p.2) = ∅ := Set.range_eq_empty _
    simp [maxDelay_def, hr]
  · exact (hδ i₀ i₀).trans (le_maxDelay δ i₀ i₀)

/-- For nonnegative interaction delays on a finite index set, every $-\delta_{ij}$ lies in
$[-\delta_{\max}, 0]$. -/
theorem neg_delay_mem_Icc {ι : Type*} [Finite ι] {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (i j : ι) : -δ i j ∈ Icc (-maxDelay δ) 0 :=
  ⟨neg_le_neg (le_maxDelay δ i j), neg_nonpos.mpr (hδ i j)⟩

/-- Natural phase space $\mathcal{C} = C([-\delta_{\max}, 0], \iota \to \mathbb{R})$ of continuous
initial histories equipped with the supremum norm. -/
abbrev HistorySpace {ι : Type*} (δ : ι → ι → ℝ) : Type _ :=
  C(Icc (-maxDelay δ) 0, ι → ℝ)

/-- Cone $\mathcal{C}_+$ of continuous non-negative initial histories. -/
def NonnegHistory {ι : Type*} (δ : ι → ι → ℝ) : Set (HistorySpace δ) :=
  {φ | ∀ s : Icc (-maxDelay δ) 0, ∀ i : ι, 0 ≤ φ s i}

/-- Membership characterization of `NonnegHistory`. -/
@[simp, grind =]
theorem mem_nonnegHistory_iff {ι : Type*} {δ : ι → ι → ℝ} {φ : HistorySpace δ} :
    φ ∈ NonnegHistory δ ↔ ∀ s : Icc (-maxDelay δ) 0, ∀ i : ι, 0 ≤ φ s i := Iff.rfl

/-- Cone $\mathcal{C}_{++}$ of continuous strictly positive initial histories. -/
def PosHistory {ι : Type*} (δ : ι → ι → ℝ) : Set (HistorySpace δ) :=
  {φ | ∀ s : Icc (-maxDelay δ) 0, ∀ i : ι, 0 < φ s i}

/-- Membership characterization of `PosHistory`. -/
@[simp, grind =]
theorem mem_posHistory_iff {ι : Type*} {δ : ι → ι → ℝ} {φ : HistorySpace δ} :
    φ ∈ PosHistory δ ↔ ∀ s : Icc (-maxDelay δ) 0, ∀ i : ι, 0 < φ s i := Iff.rfl

/-- Every strictly positive history is non-negative: $\mathcal{C}_{++} \subseteq \mathcal{C}_+$. -/
theorem posHistory_subset_nonnegHistory {ι : Type*} (δ : ι → ι → ℝ) :
    PosHistory δ ⊆ NonnegHistory δ :=
  fun _ hφ s i ↦ (hφ s i).le

/-- Canonical extension of a history $\varphi \in C([-\delta_{\max}, 0], \iota \to \mathbb{R})$ to
$\mathbb{R} \to (\iota \to \mathbb{R})$ by clamping outside $[-\delta_{\max}, 0]$ when
$\delta_{\max} \ge 0$. -/
noncomputable def extendHistory {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) (t : ℝ) : ι → ℝ :=
  φ (projIcc (-maxDelay δ) 0 (neg_nonpos.mpr (maxDelay_nonneg hδ)) t)

/-- On $[-\delta_{\max}, 0]$, `extendHistory` agrees pointwise with $\varphi$. -/
@[simp, grind =]
theorem extendHistory_of_mem {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) {t : ℝ} (ht : t ∈ Icc (-maxDelay δ) 0) :
    extendHistory hδ φ t = φ ⟨t, ht⟩ := by
  simp [extendHistory, projIcc_of_mem (neg_nonpos.mpr (maxDelay_nonneg hδ)) ht]

/-- Pointwise evaluation of `extendHistory`. -/
theorem extendHistory_apply {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) (t : ℝ) :
    extendHistory hδ φ t =
      φ (projIcc (-maxDelay δ) 0 (neg_nonpos.mpr (maxDelay_nonneg hδ)) t) := rfl

/-- `extendHistory` commutes with pointwise addition of histories. -/
@[simp, grind =]
theorem extendHistory_add {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (φ ψ : HistorySpace δ) (t : ℝ) :
    extendHistory hδ (φ + ψ) t = extendHistory hδ φ t + extendHistory hδ ψ t := rfl

/-- Extending a constant history yields the constant curve. -/
@[simp, grind =]
theorem extendHistory_const {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (c : ι → ℝ) (t : ℝ) :
    extendHistory hδ (ContinuousMap.const _ c) t = c := rfl

/-- `extendHistory` is globally continuous on $\mathbb{R}$. -/
theorem continuous_extendHistory {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) :
    Continuous (extendHistory hδ φ) :=
  φ.continuous.comp continuous_projIcc

/-- The **delayed generalized Lotka–Volterra functional vector field**
$F(\phi)_i = \phi(0)_i \left(r_i + \sum_j a_{ij} \phi(-\delta_{ij})_j\right)$ on history paths
$\phi : \mathbb{R} \to (\iota \to \mathbb{R})$. -/
def delayedLVField {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (ϕ : ℝ → ι → ℝ) : ι → ℝ :=
  fun i ↦ ϕ 0 i * (r i + ∑ j : ι, A i j * ϕ (-δ i j) j)

/-- Definitional unfolding of `delayedLVField`. -/
theorem delayedLVField_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (ϕ : ℝ → ι → ℝ) :
    delayedLVField r A δ ϕ = fun i ↦ ϕ 0 i * (r i + ∑ j : ι, A i j * ϕ (-δ i j) j) := rfl

/-- Coordinatewise evaluation of `delayedLVField`. -/
@[simp, grind =]
theorem delayedLVField_apply {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (ϕ : ℝ → ι → ℝ) (i : ι) :
    delayedLVField r A δ ϕ i = ϕ 0 i * (r i + ∑ j : ι, A i j * ϕ (-δ i j) j) := rfl

/-- Evaluation of `delayedLVField` on a history segment $x_\tau$ gives the right-hand side
$x_i(\tau)\left(r_i + \sum_j a_{ij} x_j(\tau - \delta_{ij})\right)$. -/
theorem delayedLVField_historySegment {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (x : ℝ → ι → ℝ) (τ : ℝ) (i : ι) :
    delayedLVField r A δ (ODE.historySegment x τ) i =
      x τ i * (r i + ∑ j : ι, A i j * x (τ - δ i j) j) := by
  simp [delayedLVField_apply, ODE.historySegment_apply, sub_eq_add_neg]

/-- When all delays vanish ($\delta = 0$), `delayedLVField` reduces to `Dynamics.lotkaVolterraField`
evaluated at $\phi(0)$. -/
@[simp]
theorem delayedLVField_zero_delay {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (ϕ : ℝ → ι → ℝ) :
    delayedLVField r A 0 ϕ = Dynamics.lotkaVolterraField r A (ϕ 0) := by
  ext i
  simp [delayedLVField_apply, Dynamics.lotkaVolterraField_apply, Matrix.mulVec, dotProduct]

/-- A curve $x : \mathbb{R} \to (\iota \to \mathbb{R})$ is a **local solution** of the delayed
generalized Lotka–Volterra system on $[-\delta_{\max}, T_{\max})$ ($T_{\max} > 0$) with initial
history $\varphi \in \mathcal{C}$ if $x(s) = \varphi(s)$ for $s \in [-\delta_{\max}, 0]$,
$x$ is continuous on $[-\delta_{\max}, T_{\max})$, and $\dot{x}(\tau) = F(x_\tau)$ for all
$\tau \in [0, T_{\max})$ (with right-hand derivative within $[0, T_{\max})$ at $\tau = 0$). -/
def IsLocalDelayedLVSol {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (φ : HistorySpace δ) (Tmax : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  0 < Tmax ∧
    (∀ s : Icc (-maxDelay δ) 0, x s.1 = φ s) ∧
    ContinuousOn x (Ico (-maxDelay δ) Tmax) ∧
    ∀ τ ∈ Ico (0 : ℝ) Tmax,
      HasDerivWithinAt x (delayedLVField r A δ (ODE.historySegment x τ)) (Ico 0 Tmax) τ

/-- Definitional unfolding of `IsLocalDelayedLVSol`. -/
theorem isLocalDelayedLVSol_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (φ : HistorySpace δ) (Tmax : ℝ) (x : ℝ → ι → ℝ) :
    IsLocalDelayedLVSol r A δ φ Tmax x =
      (0 < Tmax ∧
        (∀ s : Icc (-maxDelay δ) 0, x s.1 = φ s) ∧
        ContinuousOn x (Ico (-maxDelay δ) Tmax) ∧
        ∀ τ ∈ Ico (0 : ℝ) Tmax,
          HasDerivWithinAt x (delayedLVField r A δ (ODE.historySegment x τ)) (Ico 0 Tmax) τ) := rfl

/-- At any strictly interior time $\tau \in (0, T_{\max})$, a local delayed LV solution has a
two-sided derivative equal to `delayedLVField r A δ (ODE.historySegment x τ)`. -/
theorem IsLocalDelayedLVSol.hasDerivAt {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {δ : ι → ι → ℝ} {φ : HistorySpace δ} {Tmax : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsLocalDelayedLVSol r A δ φ Tmax x) {τ : ℝ} (hτ : τ ∈ Ioo 0 Tmax) :
    HasDerivAt x (delayedLVField r A δ (ODE.historySegment x τ)) τ :=
  (hx.2.2.2 τ ⟨hτ.1.le, hτ.2⟩).hasDerivAt (Ico_mem_nhds hτ.1 hτ.2)

/-- A curve $x : \mathbb{R} \to (\iota \to \mathbb{R})$ is a **global solution** of the delayed
generalized Lotka–Volterra system from initial history $\varphi \in \mathcal{C}$ if
$x = \varphi$ on $[-\delta_{\max}, 0]$ and `ODE.IsGlobalRetardedSol` holds on $[0, \infty)$. -/
def IsGlobalDelayedLVSol {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) (x : ℝ → ι → ℝ) : Prop :=
  ODE.IsGlobalRetardedSol (maxDelay δ) (delayedLVField r A δ) (extendHistory hδ φ) x

/-- Definitional unfolding of `IsGlobalDelayedLVSol`. -/
theorem isGlobalDelayedLVSol_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) (x : ℝ → ι → ℝ) :
    IsGlobalDelayedLVSol r A δ hδ φ x =
      ODE.IsGlobalRetardedSol (maxDelay δ) (delayedLVField r A δ) (extendHistory hδ φ) x := rfl

/-- Any global solution restricts to a local solution on $[-\delta_{\max}, T_{\max})$ for every
$T_{\max} > 0$. -/
theorem IsGlobalDelayedLVSol.isLocalDelayedLVSol {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ} {φ : HistorySpace δ}
    {x : ℝ → ι → ℝ} (hx : IsGlobalDelayedLVSol r A δ hδ φ x) {Tmax : ℝ} (hT : 0 < Tmax) :
    IsLocalDelayedLVSol r A δ φ Tmax x := by
  refine ⟨hT, fun s ↦ ?_, hx.continuousOn.mono Ico_subset_Ici_self, fun τ hτ ↦ ?_⟩
  · exact (hx.eqOn s.2).trans (extendHistory_of_mem hδ φ s.2)
  · exact (hx.hasDerivWithinAt τ hτ.1).mono Ico_subset_Ici_self

/-- An equilibrium $x^\ast : \iota \to \mathbb{R}$ of the delayed generalized Lotka–Volterra system
is a constant steady state satisfying $x_i^\ast (r_i + \sum_j a_{ij} x_j^\ast) = 0$ for all $i$.
-/
def IsDelayedLVEquilibrium {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (xStar : ι → ℝ) : Prop :=
  Dynamics.IsLotkaVolterraEquilibrium r A xStar

/-- Equational characterization of `IsDelayedLVEquilibrium`. -/
@[simp, grind =]
theorem isDelayedLVEquilibrium_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {xStar : ι → ℝ} :
    IsDelayedLVEquilibrium r A xStar ↔
      ∀ i : ι, xStar i * (r i + ∑ j : ι, A i j * xStar j) = 0 := by
  simp only [IsDelayedLVEquilibrium, Dynamics.isLotkaVolterraEquilibrium_iff,
    Dynamics.lotkaVolterraField_eq_zero_iff, Matrix.mulVec, dotProduct, mul_eq_zero]

/-- An equilibrium $x^\ast$ is **admissible** if $x_i^\ast \ge 0$ for all $i$. -/
def IsAdmissibleEquilibrium {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (xStar : ι → ℝ) : Prop :=
  IsDelayedLVEquilibrium r A xStar ∧ ∀ i : ι, 0 ≤ xStar i

/-- Equational characterization of `IsAdmissibleEquilibrium`. -/
@[simp, grind =]
theorem isAdmissibleEquilibrium_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {xStar : ι → ℝ} :
    IsAdmissibleEquilibrium r A xStar ↔
      IsDelayedLVEquilibrium r A xStar ∧ ∀ i : ι, 0 ≤ xStar i := Iff.rfl

/-- An equilibrium $x^\ast$ is an **interior** (or **positive**) equilibrium if $x_i^\ast > 0$ for
all $i$. -/
def IsInteriorEquilibrium {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (xStar : ι → ℝ) : Prop :=
  IsDelayedLVEquilibrium r A xStar ∧ ∀ i : ι, 0 < xStar i

/-- Equational characterization of `IsInteriorEquilibrium`. -/
@[simp, grind =]
theorem isInteriorEquilibrium_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {xStar : ι → ℝ} :
    IsInteriorEquilibrium r A xStar ↔
      IsDelayedLVEquilibrium r A xStar ∧ ∀ i : ι, 0 < xStar i := Iff.rfl

/-- Every interior equilibrium is admissible. -/
theorem IsInteriorEquilibrium.isAdmissible {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar) :
    IsAdmissibleEquilibrium r A xStar :=
  ⟨hx.1, fun i ↦ (hx.2 i).le⟩

/-- An equilibrium $x^\ast$ is a **boundary equilibrium** if it is admissible and at least one
component vanishes. -/
def IsBoundaryEquilibrium {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (xStar : ι → ℝ) : Prop :=
  IsAdmissibleEquilibrium r A xStar ∧ ∃ i : ι, xStar i = 0

/-- Equational characterization of `IsBoundaryEquilibrium`. -/
@[simp, grind =]
theorem isBoundaryEquilibrium_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {xStar : ι → ℝ} :
    IsBoundaryEquilibrium r A xStar ↔
      IsAdmissibleEquilibrium r A xStar ∧ ∃ i : ι, xStar i = 0 := Iff.rfl

end DelayedLVBasic

/-! ### 2. Five-Variable Civilizational Interaction Scheme -/

section CivilizationalModel

/-- Construct a five-variable civilizational state vector $(C, H, P, R, L) \in \mathbb{R}^5$. -/
def civState (C H P R L : ℝ) : Fin 5 → ℝ := ![C, H, P, R, L]

/-- Evaluation of `civState` on components $0, 1, 2, 3, 4$. -/
@[simp]
theorem civState_zero (C H P R L : ℝ) : civState C H P R L 0 = C := rfl

@[simp]
theorem civState_one (C H P R L : ℝ) : civState C H P R L 1 = H := rfl

@[simp]
theorem civState_two (C H P R L : ℝ) : civState C H P R L 2 = P := rfl

@[simp]
theorem civState_three (C H P R L : ℝ) : civState C H P R L 3 = R := rfl

@[simp]
theorem civState_four (C H P R L : ℝ) : civState C H P R L 4 = L := rfl

/-- The $5 \times 5$ interaction matrix $A$ of the delayed civilizational model
with off-diagonal interaction magnitudes and diagonal self-regulation entries $a_{ii}$. -/
def civilizationalMatrix (aCC aCH aCP aCR aHC aHH aHR aHL aPC aPH aPP aPR
    aRC aRH aRP aRR aRL aLC aLH aLP aLR aLL : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 0 => aCC
    | 0, 1 => aCH
    | 0, 2 => aCP
    | 0, 3 => -aCR
    | 0, 4 => 0
    | 1, 0 => aHC
    | 1, 1 => aHH
    | 1, 2 => 0
    | 1, 3 => -aHR
    | 1, 4 => -aHL
    | 2, 0 => aPC
    | 2, 1 => aPH
    | 2, 2 => aPP
    | 2, 3 => -aPR
    | 2, 4 => 0
    | 3, 0 => -aRC
    | 3, 1 => -aRH
    | 3, 2 => -aRP
    | 3, 3 => aRR
    | 3, 4 => aRL
    | 4, 0 => -aLC
    | 4, 1 => -aLH
    | 4, 2 => -aLP
    | 4, 3 => aLR
    | 4, 4 => aLL
    | _, _ => 0

/-- Explicit five-equation delayed civilizational vector field on history paths
$\phi : \mathbb{R} \to (\mathrm{Fin}\,5 \to \mathbb{R})$. -/
def civilizationalDelayedField (r : Fin 5 → ℝ)
    (aCC aCH aCP aCR aHC aHH aHR aHL aPC aPH aPP aPR aRC aRH aRP aRR aRL aLC aLH aLP aLR aLL : ℝ)
    (δ : Fin 5 → Fin 5 → ℝ) (ϕ : ℝ → Fin 5 → ℝ) : Fin 5 → ℝ :=
  civState
    (ϕ 0 0 * (r 0 + aCC * ϕ (-δ 0 0) 0 + aCH * ϕ (-δ 0 1) 1 +
      aCP * ϕ (-δ 0 2) 2 - aCR * ϕ (-δ 0 3) 3))
    (ϕ 0 1 * (r 1 + aHC * ϕ (-δ 1 0) 0 + aHH * ϕ (-δ 1 1) 1 -
      aHR * ϕ (-δ 1 3) 3 - aHL * ϕ (-δ 1 4) 4))
    (ϕ 0 2 * (r 2 + aPC * ϕ (-δ 2 0) 0 + aPH * ϕ (-δ 2 1) 1 +
      aPP * ϕ (-δ 2 2) 2 - aPR * ϕ (-δ 2 3) 3))
    (ϕ 0 3 * (r 3 - aRC * ϕ (-δ 3 0) 0 - aRH * ϕ (-δ 3 1) 1 -
      aRP * ϕ (-δ 3 2) 2 + aRR * ϕ (-δ 3 3) 3 + aRL * ϕ (-δ 3 4) 4))
    (ϕ 0 4 * (r 4 - aLC * ϕ (-δ 4 0) 0 - aLH * ϕ (-δ 4 1) 1 -
      aLP * ϕ (-δ 4 2) 2 + aLR * ϕ (-δ 4 3) 3 + aLL * ϕ (-δ 4 4) 4))

/-- The five-equation delayed civilizational vector field coincides identically with
`delayedLVField` applied to `civilizationalMatrix`. -/
theorem civilizationalDelayedField_eq_delayedLVField (r : Fin 5 → ℝ)
    (aCC aCH aCP aCR aHC aHH aHR aHL aPC aPH aPP aPR aRC aRH aRP aRR aRL aLC aLH aLP aLR aLL : ℝ)
    (δ : Fin 5 → Fin 5 → ℝ) (ϕ : ℝ → Fin 5 → ℝ) :
    civilizationalDelayedField r aCC aCH aCP aCR aHC aHH aHR aHL aPC aPH aPP aPR
      aRC aRH aRP aRR aRL aLC aLH aLP aLR aLL δ ϕ =
      delayedLVField r (civilizationalMatrix aCC aCH aCP aCR aHC aHH aHR aHL aPC aPH aPP aPR
        aRC aRH aRP aRR aRL aLC aLH aLP aLR aLL) δ ϕ := by
  ext i
  fin_cases i <;>
    (simp only [civilizationalDelayedField, delayedLVField_apply, civilizationalMatrix,
      civState, Matrix.of_apply, Fin.sum_univ_five, Fin.isValue]
     dsimp
     simp only [zero_mul, add_zero, sub_eq_add_neg, neg_mul, add_assoc])

end CivilizationalModel

/-! ### 3. Structural Instability Functional, Threshold Crossing, and Delayed Recognition -/

section ThresholdFunctional

/-- The **structural instability functional**
$\Omega(x) = \alpha C + \beta H + \gamma P - \eta R - \mu L$ on five-variable state vectors
$x = (C, H, P, R, L) \in \mathbb{R}^5$. -/
def instabilityFunctional (α β γ η μ : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  α * x 0 + β * x 1 + γ * x 2 - η * x 3 - μ * x 4

/-- Definitional unfolding of `instabilityFunctional`. -/
theorem instabilityFunctional_def (α β γ η μ : ℝ) (x : Fin 5 → ℝ) :
    instabilityFunctional α β γ η μ x = α * x 0 + β * x 1 + γ * x 2 - η * x 3 - μ * x 4 := rfl

/-- Evaluation of `instabilityFunctional` on `civState C H P R L`. -/
@[simp]
theorem instabilityFunctional_civState (α β γ η μ C H P R L : ℝ) :
    instabilityFunctional α β γ η μ (civState C H P R L) =
      α * C + β * H + γ * P - η * R - μ * L := rfl

/-- `instabilityFunctional` is globally continuous on $\mathbb{R}^5$. -/
theorem continuous_instabilityFunctional (α β γ η μ : ℝ) :
    Continuous (instabilityFunctional α β γ η μ) := by
  unfold instabilityFunctional
  fun_prop

/-- `instabilityFunctional` is $\mathbb{R}$-linear, hence satisfies
$\Omega(x^\ast + u) = \Omega(x^\ast) + \Omega(u)$. -/
theorem instabilityFunctional_add (α β γ η μ : ℝ) (x y : Fin 5 → ℝ) :
    instabilityFunctional α β γ η μ (x + y) =
      instabilityFunctional α β γ η μ x + instabilityFunctional α β γ η μ y := by
  simp only [instabilityFunctional, Pi.add_apply]
  ring

/-- Scalar homogeneity $\Omega(c \cdot u) = c\,\Omega(u)$. -/
theorem instabilityFunctional_smul (α β γ η μ c : ℝ) (x : Fin 5 → ℝ) :
    instabilityFunctional α β γ η μ (c • x) = c * instabilityFunctional α β γ η μ x := by
  simp only [instabilityFunctional, Pi.smul_apply, smul_eq_mul]
  ring

/-- The **stable region** $\mathcal{S}_\Theta = \{x \in \mathbb{R}_+^5 : \Omega(x) < \Theta\}$. -/
def stableRegion (α β γ η μ Θ : ℝ) : Set (Fin 5 → ℝ) :=
  {x | (∀ i : Fin 5, 0 ≤ x i) ∧ instabilityFunctional α β γ η μ x < Θ}

/-- The **threshold surface**
$\partial\mathcal{S}_\Theta = \{x \in \mathbb{R}_+^5 : \Omega(x) = \Theta\}$. -/
def thresholdSurface (α β γ η μ Θ : ℝ) : Set (Fin 5 → ℝ) :=
  {x | (∀ i : Fin 5, 0 ≤ x i) ∧ instabilityFunctional α β γ η μ x = Θ}

/-- The **unstable region** $\mathcal{U}_\Theta = \{x \in \mathbb{R}_+^5 : \Omega(x) > \Theta\}$. -/
def unstableRegion (α β γ η μ Θ : ℝ) : Set (Fin 5 → ℝ) :=
  {x | (∀ i : Fin 5, 0 ≤ x i) ∧ Θ < instabilityFunctional α β γ η μ x}

/-- Half-space trichotomy of $\mathbb{R}_+^5$ into stable, threshold, and unstable regions. -/
theorem mem_nonnegOrthant_trichotomy (α β γ η μ Θ : ℝ) {x : Fin 5 → ℝ}
    (hx : ∀ i : Fin 5, 0 ≤ x i) :
    x ∈ stableRegion α β γ η μ Θ ∨
      x ∈ thresholdSurface α β γ η μ Θ ∨
      x ∈ unstableRegion α β γ η μ Θ := by
  rcases lt_trichotomy (instabilityFunctional α β γ η μ x) Θ with hlt | heq | hgt
  · exact Or.inl ⟨hx, hlt⟩
  · exact Or.inr (Or.inl ⟨hx, heq⟩)
  · exact Or.inr (Or.inr ⟨hx, hgt⟩)

/-- A **structural threshold crossing** occurs at time $\tau^\ast$ if $\Omega(\tau^\ast) \ge \Theta$
and there exists $\varepsilon > 0$ such that $\Omega(\tau) < \Theta$ for all
$\tau \in (\tau^\ast - \varepsilon, \tau^\ast)$. -/
def IsThresholdCrossing (ω : ℝ → ℝ) (Θ τStar : ℝ) : Prop :=
  Θ ≤ ω τStar ∧ ∃ ε > 0, ∀ τ ∈ Ioo (τStar - ε) τStar, ω τ < Θ

/-- Equational characterization of `IsThresholdCrossing`. -/
@[simp, grind =]
theorem isThresholdCrossing_iff {ω : ℝ → ℝ} {Θ τStar : ℝ} :
    IsThresholdCrossing ω Θ τStar ↔
      Θ ≤ ω τStar ∧ ∃ ε > 0, ∀ τ ∈ Ioo (τStar - ε) τStar, ω τ < Θ := Iff.rfl

/-- **Existence of a first structural threshold crossing**: if $\omega : \mathbb{R} \to \mathbb{R}$
is continuous on $[\tau_0, \tau_1]$ ($\tau_0 < \tau_1$) with
$\omega(\tau_0) < \Theta \le \omega(\tau_1)$, then
$\tau^\ast = \inf \{\tau \in [\tau_0, \tau_1] : \Theta \le \omega(\tau)\}$ lies in
$(\tau_0, \tau_1]$, satisfies $\omega(\tau) < \Theta$ for all $\tau \in [\tau_0, \tau^\ast)$, and
is a structural threshold crossing at $\tau^\ast$. -/
theorem exists_first_thresholdCrossing_of_continuous {ω : ℝ → ℝ} {Θ τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hω : ContinuousOn ω (Icc τ₀ τ₁)) (h0 : ω τ₀ < Θ) (h1 : Θ ≤ ω τ₁) :
    ∃ τStar ∈ Ioc τ₀ τ₁, (∀ τ ∈ Ico τ₀ τStar, ω τ < Θ) ∧ IsThresholdCrossing ω Θ τStar := by
  let S : Set ℝ := {τ ∈ Icc τ₀ τ₁ | Θ ≤ ω τ}
  have hS_ne : S.Nonempty := ⟨τ₁, ⟨hτ.le, le_rfl⟩, h1⟩
  have hS_bdd : BddBelow S := ⟨τ₀, fun _ h ↦ h.1.1⟩
  have hS_closed : IsClosed S :=
    hω.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τStar : ℝ := sInf S
  have hτStar_mem : τStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτStar_ne : τStar ≠ τ₀ := by
    intro hEq
    rw [hEq] at hτStar_mem
    linarith [hτStar_mem.2]
  have hτStar_Ioc : τStar ∈ Ioc τ₀ τ₁ :=
    ⟨lt_of_le_of_ne hτStar_mem.1.1 hτStar_ne.symm, hτStar_mem.1.2⟩
  have hlt_before : ∀ τ ∈ Ico τ₀ τStar, ω τ < Θ := by
    intro τ hτ_mem
    by_contra hge
    push Not at hge
    have hτ_in_S : τ ∈ S := ⟨⟨hτ_mem.1, hτ_mem.2.le.trans hτStar_Ioc.2⟩, hge⟩
    exact not_le_of_gt hτ_mem.2 (csInf_le hS_bdd hτ_in_S)
  refine ⟨τStar, hτStar_Ioc, hlt_before, hτStar_mem.2, τStar - τ₀, sub_pos.mpr hτStar_Ioc.1, ?_⟩
  intro τ hτ_ioo
  exact hlt_before τ ⟨by linarith [hτ_ioo.1], hτ_ioo.2⟩

/-- **Uniform-lag recognized instability functional**
$\Omega_\Delta(\tau) = \Omega(x(\tau - \Delta))$. -/
def recognizedFunctionalUniform (α β γ η μ Δ : ℝ) (x : ℝ → Fin 5 → ℝ) (τ : ℝ) : ℝ :=
  instabilityFunctional α β γ η μ (x (τ - Δ))

/-- **Component-delayed recognized instability functional**
$\Omega_\delta(\tau) = \alpha C(\tau - \delta_C) + \beta H(\tau - \delta_H) +
\gamma P(\tau - \delta_P) - \eta R(\tau - \delta_R) - \mu L(\tau - \delta_L)$. -/
def recognizedFunctionalComponent (α β γ η μ : ℝ) (δVec : Fin 5 → ℝ)
    (x : ℝ → Fin 5 → ℝ) (τ : ℝ) : ℝ :=
  α * x (τ - δVec 0) 0 + β * x (τ - δVec 1) 1 + γ * x (τ - δVec 2) 2 -
    η * x (τ - δVec 3) 3 - μ * x (τ - δVec 4) 4

/-- When all component recognition delays equal $\Delta$, `recognizedFunctionalComponent` equals
`recognizedFunctionalUniform`. -/
@[simp]
theorem recognizedFunctionalComponent_const (α β γ η μ Δ : ℝ) (x : ℝ → Fin 5 → ℝ) (τ : ℝ) :
    recognizedFunctionalComponent α β γ η μ (fun _ ↦ Δ) x τ =
      recognizedFunctionalUniform α β γ η μ Δ x τ := rfl

/-- **Latent instability (uniform recognition delay)**: at time $\tau$, the structural functional
has crossed $\Theta$ ($\Omega(x(\tau)) \ge \Theta$) while the recognized functional remains
sub-threshold ($\Omega_\Delta(\tau) < \Theta$). -/
def IsLatentInstabilityUniform (α β γ η μ Θ Δ : ℝ) (x : ℝ → Fin 5 → ℝ) (τ : ℝ) : Prop :=
  Θ ≤ instabilityFunctional α β γ η μ (x τ) ∧
    recognizedFunctionalUniform α β γ η μ Δ x τ < Θ

/-- **Latent instability (component-specific recognition delays)**: at time $\tau$,
$\Omega(x(\tau)) \ge \Theta$ while $\Omega_\delta(\tau) < \Theta$. -/
def IsLatentInstabilityComponent (α β γ η μ Θ : ℝ) (δVec : Fin 5 → ℝ)
    (x : ℝ → Fin 5 → ℝ) (τ : ℝ) : Prop :=
  Θ ≤ instabilityFunctional α β γ η μ (x τ) ∧
    recognizedFunctionalComponent α β γ η μ δVec x τ < Θ

/-- **Latent instability window after a first threshold crossing**: if $\Omega(x(s)) < \Theta$ for
all $s < \tau^\ast$ and $\Omega(x(\tau)) \ge \Theta$ for
$\tau \in [\tau^\ast, \tau^\ast + \Delta)$ ($\Delta > 0$), then the system is in latent
instability throughout $[\tau^\ast, \tau^\ast + \Delta)$. -/
theorem isLatentInstabilityUniform_of_firstCrossing {α β γ η μ Θ Δ : ℝ}
    {x : ℝ → Fin 5 → ℝ} {τStar τ : ℝ}
    (hbefore : ∀ s < τStar, instabilityFunctional α β γ η μ (x s) < Θ)
    (hafter : Θ ≤ instabilityFunctional α β γ η μ (x τ)) (hτ_lt : τ < τStar + Δ) :
    IsLatentInstabilityUniform α β γ η μ Θ Δ x τ :=
  ⟨hafter, hbefore (τ - Δ) (by linarith)⟩

/-- **Locally sub-threshold interpretive steps can accumulate beyond the global threshold**:
in any nontrivial normed space, a chain of $n$ steps each satisfying $d(S_{k+1}, S_k) < \theta$ can
nevertheless satisfy $d(S_n, S_0) \ge \theta$. -/
theorem exists_subthreshold_chain_exceeding_global {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {θ : ℝ} (hθ : 0 < θ) :
    ∃ (n : ℕ) (S : ℕ → E),
      (∀ k < n, dist (S (k + 1)) (S k) < θ) ∧ θ ≤ dist (S n) (S 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (θ / (2 * ‖v‖)) • v
  have hu_norm : ‖u‖ = θ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hv_pos.ne']
  refine ⟨2, fun k ↦ (k : ℝ) • u, ?_, ?_⟩
  · intro k _
    dsimp only
    rw [dist_eq_norm, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_left, hu_norm]
    linarith
  · dsimp only
    rw [dist_eq_norm, Nat.cast_ofNat, Nat.cast_zero, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu_norm]
    linarith

end ThresholdFunctional

/-! ### 4. Shared Dissipativity and Equilibrium Stability Predicates -/

section DissipativityAndStabilityDefs

/-- **Diagonal dissipativity**: there exist constants $b_i > 0$
and $m_i > 0$ such that for all non-negative admissible history profiles
$\phi : \mathbb{R} \to (\iota \to \mathbb{R})$,
$r_i + \sum_j a_{ij}\phi_j(-\delta_{ij}) \le b_i - m_i \phi_i(-\delta_{ii})$. -/
def IsDiagonallyDissipative {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (b m : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < b i ∧ 0 < m i) ∧
    ∀ (ϕ : ℝ → ι → ℝ), (∀ s : ℝ, ∀ j : ι, 0 ≤ ϕ s j) →
      ∀ i : ι, r i + ∑ j : ι, A i j * ϕ (-δ i j) j ≤ b i - m i * ϕ (-δ i i) i

/-- Definitional unfolding of `IsDiagonallyDissipative`. -/
theorem isDiagonallyDissipative_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (b m : ι → ℝ) :
    IsDiagonallyDissipative r A δ b m =
      ((∀ i : ι, 0 < b i ∧ 0 < m i) ∧
        ∀ (ϕ : ℝ → ι → ℝ), (∀ s : ℝ, ∀ j : ι, 0 ≤ ϕ s j) →
          ∀ i : ι, r i + ∑ j : ι, A i j * ϕ (-δ i j) j ≤ b i - m i * ϕ (-δ i i) i) := rfl

/-- Equational characterization of `IsDiagonallyDissipative`. -/
@[simp, grind =]
theorem isDiagonallyDissipative_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {δ : ι → ι → ℝ} {b m : ι → ℝ} :
    IsDiagonallyDissipative r A δ b m ↔
      (∀ i : ι, 0 < b i ∧ 0 < m i) ∧
        ∀ (ϕ : ℝ → ι → ℝ), (∀ s : ℝ, ∀ j : ι, 0 ≤ ϕ s j) →
          ∀ i : ι, r i + ∑ j : ι, A i j * ϕ (-δ i j) j ≤ b i - m i * ϕ (-δ i i) i := Iff.rfl

/-- Local Lyapunov stability of an equilibrium $x^\ast$ for the delayed generalized Lotka–Volterra
system: every sufficiently small history perturbation admits a global solution and every local
solution stays within $\varepsilon$ of $x^\ast$. -/
def IsEquilibriumLyapunovStable {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ φ : HistorySpace δ,
    ‖φ - ContinuousMap.const _ xStar‖ < η →
      (∃ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
        ∀ (Tmax : ℝ) (x : ℝ → ι → ℝ), IsLocalDelayedLVSol r A δ φ Tmax x →
          ∀ τ ∈ Ico (0 : ℝ) Tmax, ‖x τ - xStar‖ < ε

/-- Definitional unfolding of `IsEquilibriumLyapunovStable`. -/
theorem isEquilibriumLyapunovStable_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    IsEquilibriumLyapunovStable r A δ hδ xStar =
      (∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ φ : HistorySpace δ,
        ‖φ - ContinuousMap.const _ xStar‖ < η →
          (∃ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
            ∀ (Tmax : ℝ) (x : ℝ → ι → ℝ), IsLocalDelayedLVSol r A δ φ Tmax x →
              ∀ τ ∈ Ico (0 : ℝ) Tmax, ‖x τ - xStar‖ < ε) := rfl

/-- Local asymptotic stability of an equilibrium $x^\ast$ for the delayed generalized
Lotka–Volterra system: Lyapunov stability together with convergence to $x^\ast$ for all
initial histories in a neighborhood of $x^\ast$. -/
def IsEquilibriumAsymptoticallyStable {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) : Prop :=
  IsEquilibriumLyapunovStable r A δ hδ xStar ∧
    ∃ η₀ > (0 : ℝ), ∀ φ : HistorySpace δ, ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
      ∀ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x → Tendsto x atTop (𝓝 xStar)

/-- Definitional unfolding of `IsEquilibriumAsymptoticallyStable`. -/
theorem isEquilibriumAsymptoticallyStable_def {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    IsEquilibriumAsymptoticallyStable r A δ hδ xStar =
      (IsEquilibriumLyapunovStable r A δ hδ xStar ∧
        ∃ η₀ > (0 : ℝ), ∀ φ : HistorySpace δ, ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
          ∀ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x → Tendsto x atTop (𝓝 xStar)) := rfl

/-- Local exponential stability of an equilibrium $x^\ast$ for the delayed generalized
Lotka–Volterra system. -/
def IsEquilibriumExpStable {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) : Prop :=
  ∃ η₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ φ : HistorySpace δ,
    ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
      (∃ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
        ∀ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x →
          ∀ τ ≥ (0 : ℝ), ‖x τ - xStar‖ ≤ C * ‖φ - ContinuousMap.const _ xStar‖ * Real.exp (-γ * τ)

/-- Definitional unfolding of `IsEquilibriumExpStable`. -/
theorem isEquilibriumExpStable_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    IsEquilibriumExpStable r A δ hδ xStar =
      (∃ η₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ φ : HistorySpace δ,
        ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
          (∃ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
            ∀ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x →
              ∀ τ ≥ (0 : ℝ),
                ‖x τ - xStar‖ ≤ C * ‖φ - ContinuousMap.const _ xStar‖ * Real.exp (-γ * τ)) := rfl

end DissipativityAndStabilityDefs

end Papers.arxiv_2606_20685
