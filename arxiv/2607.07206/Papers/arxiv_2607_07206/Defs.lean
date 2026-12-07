module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.MoebiusAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Causal Optimizer Interaction Calculus

This module formalizes the foundational objects and equations introduced in Section 3 and
Section 7.2 of Zavier Li, *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation
and Identifiable Interventions* (`arXiv:2607.07206v2`):

1. Finite-horizon causal optimizer trajectories, expected Hilbert-space responses, scalar
   continuous-linear-functional observables, causal step laws over extended histories, and
   pathwise/unifilar transition--response realizations with predictive equivalence.
2. Pure interventional effects on lower-finite posets via Möbius inversion, Boolean lattice
   effects and indicator vertices, and finite effect-support prediction maps.
3. Incidence design matrices, Hilbert-space and Kronecker observation operators, and weighted
   design information matrices.
4. Restricted geometric response classes with path-variation budgets, trajectory residual
   complexity, and trajectory geometric explanation rates.

## Main declarations

* `Papers.arxiv_2607_07206.causalTrajectory`: finite-step state rollout under a fixed
  innovation sequence.
* `Papers.arxiv_2607_07206.expectedCausalResponse`: expected trajectory observable in a real
  Banach/Hilbert space.
* `Papers.arxiv_2607_07206.scalarObservable`: scalar response induced by a continuous linear
  functional.
* `Papers.arxiv_2607_07206.CausalStepLaw`: causal observation and output step laws depending
  only on current extended history, declared input, and exposed innovation.
* `Papers.arxiv_2607_07206.PathwiseRealization`: unifilar transition--response realization of
  a finite-horizon input--innovation--output process.
* `Papers.arxiv_2607_07206.interventionalEffect` / `reconstructResponse`: pure interventional
  effects and incidence reconstruction on a lower-finite poset.
* `Papers.arxiv_2607_07206.incidenceMatrix`, `incidenceObsLin`, `incidenceObsEuclidean`,
  `incidenceKronecker`: design incidence matrix and vector-valued observation operators.
* `Papers.arxiv_2607_07206.pathVariation`, `restrictedResponseClass`,
  `trajectoryResidualComplexity`, `trajectoryExplanationRate`: trajectory variation budget and
  response-class residual metrics.

## Source correspondence

* `sections/03_causal_language.tex`, `\label{eq:causal-response}`: `causalTrajectory`,
  `expectedCausalResponse`, `scalarObservable`, `CausalStepLaw`, `PathwiseRealization`.
* `sections/03_causal_language.tex`, `\label{eq:mobius-response}`: `interventionalEffect`,
  `reconstructResponse`, `booleanEffect`, `booleanVertex`, `supportedPrediction`.
* `sections/03_causal_language.tex`, `\label{eq:observation-information}`: `incidenceMatrix`,
  `incidenceObsLin`, `incidenceObsEuclidean`, `incidenceKronecker`, `designInformationMatrix`.
* `sections/03_causal_language.tex`, `\label{eq:restricted-response-class}` and
  `sections/07_geometric_response_classes.tex`, `\label{eq:trajectory-residual-complexity}`:
  `pathVariation`, `restrictedResponseClass`, `trajectoryResidualComplexity`,
  `trajectoryExplanationRate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open MeasureTheory Finset Matrix
open scoped Kronecker

/-! ### 1. Causal trajectories, expected responses, and pathwise realizations -/

/-- Finite-step trajectory rollout $x_{k+1}^a = \Phi_k^a(x_k^a, \mathcal{O}_f(x_k^a), \xi_k)$
starting from initial state `x₀` under innovation sequence `ξ`. -/
def causalTrajectory {P X O Ξ : Type*} :
    ∀ {N : ℕ}, X → (X → O) → (P → Fin N → X → O → Ξ → X) → P → (Fin N → Ξ) → Fin (N + 1) → X
  | 0, x₀, _, _, _, _ => fun _ ↦ x₀
  | N + 1, x₀, obs, Φ, a, ξ =>
      let prev := causalTrajectory x₀ obs (fun b k ↦ Φ b k.castSucc) a (fun k ↦ ξ k.castSucc)
      Fin.snoc prev
        (Φ a (Fin.last N) (prev (Fin.last N)) (obs (prev (Fin.last N))) (ξ (Fin.last N)))

@[simp]
theorem causalTrajectory_zero_step {P X O Ξ : Type*} (x₀ : X) (obs : X → O)
    (Φ : P → Fin 0 → X → O → Ξ → X) (a : P) (ξ : Fin 0 → Ξ) (i : Fin 1) :
    causalTrajectory x₀ obs Φ a ξ i = x₀ := by
  rfl

theorem causalTrajectory_castSucc {P X O Ξ : Type*} {N : ℕ} (x₀ : X) (obs : X → O)
    (Φ : P → Fin (N + 1) → X → O → Ξ → X) (a : P) (ξ : Fin (N + 1) → Ξ) (k : Fin (N + 1)) :
    causalTrajectory x₀ obs Φ a ξ k.castSucc =
      causalTrajectory x₀ obs (fun b j ↦ Φ b j.castSucc) a (fun j ↦ ξ j.castSucc) k := by
  conv_lhs => unfold causalTrajectory
  exact Fin.snoc_castSucc (α := fun _ : Fin (N + 2) ↦ X) _ _ k

@[simp]
theorem causalTrajectory_init {P X O Ξ : Type*} {N : ℕ} (x₀ : X) (obs : X → O)
    (Φ : P → Fin N → X → O → Ξ → X) (a : P) (ξ : Fin N → Ξ) :
    causalTrajectory x₀ obs Φ a ξ 0 = x₀ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [← Fin.castSucc_zero, causalTrajectory_castSucc]
    exact ih (fun b k ↦ Φ b k.castSucc) (fun k ↦ ξ k.castSucc)

@[simp]
theorem causalTrajectory_step {P X O Ξ : Type*} {N : ℕ} (x₀ : X) (obs : X → O)
    (Φ : P → Fin N → X → O → Ξ → X) (a : P) (ξ : Fin N → Ξ) (k : Fin N) :
    causalTrajectory x₀ obs Φ a ξ k.succ =
      Φ a k (causalTrajectory x₀ obs Φ a ξ k.castSucc)
        (obs (causalTrajectory x₀ obs Φ a ξ k.castSucc)) (ξ k) := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    cases k using Fin.lastCases with
    | last =>
      rw [causalTrajectory_castSucc, Fin.succ_last]
      conv_lhs => unfold causalTrajectory
      exact Fin.snoc_last (α := fun _ : Fin (N + 2) ↦ X) _ _
    | cast j =>
      rw [Fin.succ_castSucc, causalTrajectory_castSucc, causalTrajectory_castSucc]
      exact ih (fun b i ↦ Φ b i.castSucc) (fun i ↦ ξ i.castSucc) j

/-- Expected finite-horizon response $F(a) = \mathbb{E}[\mathcal{R}(x_{0:N}^a)] \in \mathbb{H}$
under a fixed exogenous innovation coupling on $(\Omega, \mu)$. -/
noncomputable def expectedCausalResponse {P X O Ξ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (μ : Measure Ω) (x₀ : X) (obs : X → O) (Φ : P → Fin N → X → O → Ξ → X)
    (readout : (Fin (N + 1) → X) → H) (ξ : Fin N → Ω → Ξ) (a : P) : H :=
  ∫ ω, readout (causalTrajectory x₀ obs Φ a (fun k ↦ ξ k ω)) ∂μ

theorem expectedCausalResponse_def {P X O Ξ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (μ : Measure Ω) (x₀ : X) (obs : X → O) (Φ : P → Fin N → X → O → Ξ → X)
    (readout : (Fin (N + 1) → X) → H) (ξ : Fin N → Ω → Ξ) :
    expectedCausalResponse μ x₀ obs Φ readout ξ =
      fun a ↦ ∫ ω, readout (causalTrajectory x₀ obs Φ a (fun k ↦ ξ k ω)) ∂μ := by
  rfl

@[simp]
theorem expectedCausalResponse_apply {P X O Ξ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (μ : Measure Ω) (x₀ : X) (obs : X → O) (Φ : P → Fin N → X → O → Ξ → X)
    (readout : (Fin (N + 1) → X) → H) (ξ : Fin N → Ω → Ξ) (a : P) :
    expectedCausalResponse μ x₀ obs Φ readout ξ a =
      ∫ ω, readout (causalTrajectory x₀ obs Φ a (fun k ↦ ξ k ω)) ∂μ := by
  rfl

/-- Scalar observable $F_\varphi(a) = \varphi(F(a))$ induced by a continuous linear functional
$\varphi \in \mathbb{H}^*$. -/
def scalarObservable {P H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H →L[ℝ] ℝ) (F : P → H) (a : P) : ℝ :=
  φ (F a)

theorem scalarObservable_def {P H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H →L[ℝ] ℝ) (F : P → H) :
    scalarObservable φ F = fun a ↦ φ (F a) := by
  rfl

@[simp]
theorem scalarObservable_apply {P H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H →L[ℝ] ℝ) (F : P → H) (a : P) :
    scalarObservable φ F a = φ (F a) := by
  rfl

/-- Single-step extended-history record combining declared input, oracle observation, exposed
innovation, and step output. -/
structure HistoryStep (Inp Obs Inn Out : Type*) where
  /-- Declared step input. -/
  input : Inp
  /-- Oracle observation recorded at the step. -/
  observation : Obs
  /-- Exogenous innovation exposed at the step. -/
  innovation : Inn
  /-- Step response emitted at the step. -/
  output : Out

/-- Extended history at discrete step `k`, consisting of initial pre-experiment history data in
`H₀` together with `k` recorded step tuples. -/
abbrev ExtendedHistory (H₀ Inp Obs Inn Out : Type*) (k : ℕ) : Type _ :=
  H₀ × (Fin k → HistoryStep Inp Obs Inn Out)

/-- A finite-horizon causal step law over extended histories: at each step $k < N$, both the
recorded observation and the emitted response depend solely on the current extended history, the
declared input, and the exposed innovation, with no dependence on future inputs or innovations. -/
structure CausalStepLaw (H₀ Inp Obs Inn Out : Type*) (N : ℕ) where
  /-- Causal observation rule at step `k`. -/
  observe : ∀ k : Fin N, ExtendedHistory H₀ Inp Obs Inn Out k.1 → Inp → Inn → Obs
  /-- Causal step-response rule at step `k`. -/
  respond : ∀ k : Fin N, ExtendedHistory H₀ Inp Obs Inn Out k.1 → Inp → Inn → Out

/-- Single-step extension of an extended history under `L`, appending the declared input,
causal observation, exposed innovation, and causal output. -/
def CausalStepLaw.extendHistory {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (k : Fin N)
    (h : ExtendedHistory H₀ Inp Obs Inn Out k.1) (u : Inp) (ξ : Inn) :
    ExtendedHistory H₀ Inp Obs Inn Out (k.1 + 1) :=
  (h.1, Fin.snoc h.2 ⟨u, L.observe k h u ξ, ξ, L.respond k h u ξ⟩)

theorem CausalStepLaw.extendHistory_def {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (k : Fin N)
    (h : ExtendedHistory H₀ Inp Obs Inn Out k.1) (u : Inp) (ξ : Inn) :
    L.extendHistory k h u ξ =
      (h.1, Fin.snoc h.2 ⟨u, L.observe k h u ξ, ξ, L.respond k h u ξ⟩) := by
  rfl

@[simp]
theorem CausalStepLaw.extendHistory_fst {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (k : Fin N)
    (h : ExtendedHistory H₀ Inp Obs Inn Out k.1) (u : Inp) (ξ : Inn) :
    (L.extendHistory k h u ξ).1 = h.1 := by
  rfl

@[simp]
theorem CausalStepLaw.extendHistory_snd {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (k : Fin N)
    (h : ExtendedHistory H₀ Inp Obs Inn Out k.1) (u : Inp) (ξ : Inn) :
    (L.extendHistory k h u ξ).2 =
      Fin.snoc h.2 ⟨u, L.observe k h u ξ, ξ, L.respond k h u ξ⟩ := by
  rfl

/-- Reachable extended history generated after `k` steps (`hk : k ≤ N`) from initial history `h₀`
and input--innovation prefix `w : Fin k → Inp × Inn`. -/
def CausalStepLaw.rolloutHistory {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) :
    ∀ (k : ℕ) (_ : k ≤ N), H₀ → (Fin k → Inp × Inn) → ExtendedHistory H₀ Inp Obs Inn Out k
  | 0, _, h₀, _ => (h₀, Fin.elim0)
  | k + 1, hk, h₀, w =>
      let prev := L.rolloutHistory k (Nat.le_of_succ_le hk) h₀ (fun j ↦ w j.castSucc)
      let lastPair := w (Fin.last k)
      L.extendHistory ⟨k, hk⟩ prev lastPair.1 lastPair.2

@[simp]
theorem CausalStepLaw.rolloutHistory_zero {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (h0 : 0 ≤ N) (h₀ : H₀)
    (w : Fin 0 → Inp × Inn) :
    L.rolloutHistory 0 h0 h₀ w = (h₀, Fin.elim0) := by
  rfl

theorem CausalStepLaw.rolloutHistory_succ {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) (k : ℕ) (hk : k + 1 ≤ N) (h₀ : H₀)
    (w : Fin (k + 1) → Inp × Inn) :
    L.rolloutHistory (k + 1) hk h₀ w =
      L.extendHistory ⟨k, hk⟩
        (L.rolloutHistory k (Nat.le_of_succ_le hk) h₀ (fun j ↦ w j.castSucc))
        (w (Fin.last k)).1 (w (Fin.last k)).2 := by
  rfl

/-- Unifilar pathwise transition--response realization over horizon `N` with initial-history
domain `H₀`, declared input `Inp`, exposed innovation `Inn`, and step output `Out`. -/
structure PathwiseRealization (H₀ Inp Inn Out : Type*) (N : ℕ) where
  /-- Time-indexed state carrier at each step $0 \le k \le N$. -/
  Carrier : Fin (N + 1) → Type*
  /-- Initial state map from initial history `H₀`. -/
  init : H₀ → Carrier 0
  /-- Unifilar state update depending only on current state, declared input, and innovation. -/
  step : ∀ k : Fin N, Carrier k.castSucc → Inp → Inn → Carrier k.succ
  /-- Step response map depending only on current state, declared input, and innovation. -/
  response : ∀ k : Fin N, Carrier k.castSucc → Inp → Inn → Out

/-- State reached by a `PathwiseRealization` at step `k` (`hk : k ≤ N`) from `h₀` under
input--innovation prefix `w : Fin k → Inp × Inn`. -/
def PathwiseRealization.stateAt {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) :
    ∀ (k : ℕ) (hk : k ≤ N), H₀ → (Fin k → Inp × Inn) → R.Carrier ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, h₀, _ => R.init h₀
  | k + 1, hk, h₀, w =>
      let prev := R.stateAt k (Nat.le_of_succ_le hk) h₀ (fun j ↦ w j.castSucc)
      let p := w (Fin.last k)
      R.step ⟨k, hk⟩ prev p.1 p.2

@[simp]
theorem PathwiseRealization.stateAt_zero {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (h0 : 0 ≤ N) (h₀ : H₀)
    (w : Fin 0 → Inp × Inn) :
    R.stateAt 0 h0 h₀ w = R.init h₀ := by
  rfl

theorem PathwiseRealization.stateAt_succ {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (k : ℕ) (hk : k + 1 ≤ N) (h₀ : H₀)
    (w : Fin (k + 1) → Inp × Inn) :
    R.stateAt (k + 1) hk h₀ w =
      R.step ⟨k, hk⟩ (R.stateAt k (Nat.le_of_succ_le hk) h₀ (fun j ↦ w j.castSucc))
        (w (Fin.last k)).1 (w (Fin.last k)).2 := by
  rfl

/-- Future state rollout from an arbitrary state `s : R.Carrier ⟨k, ...⟩` along `m` future
input--innovation pairs (`hkm : k + m ≤ N`). -/
def PathwiseRealization.rolloutFrom {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) :
    ∀ {k m : ℕ} (hkm : k + m ≤ N),
      R.Carrier ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ →
      (Fin m → Inp × Inn) →
      R.Carrier ⟨k + m, Nat.lt_succ_of_le hkm⟩
  | _, 0, _, s, _ => s
  | k, m + 1, hkm, s, fut =>
      let prev := R.rolloutFrom (k := k) (m := m) (by omega) s (fun j ↦ fut j.castSucc)
      let p := fut (Fin.last m)
      R.step ⟨k + m, by omega⟩ prev p.1 p.2

@[simp]
theorem PathwiseRealization.rolloutFrom_zero {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) {k : ℕ} (hk : k + 0 ≤ N)
    (s : R.Carrier ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k 0) hk)⟩)
    (fut : Fin 0 → Inp × Inn) :
    R.rolloutFrom hk s fut = s := by
  rfl

theorem PathwiseRealization.rolloutFrom_succ {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) {k m : ℕ} (hkm : k + (m + 1) ≤ N)
    (s : R.Carrier ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k (m + 1)) hkm)⟩)
    (fut : Fin (m + 1) → Inp × Inn) :
    R.rolloutFrom hkm s fut =
      R.step ⟨k + m, by omega⟩
        (R.rolloutFrom (k := k) (m := m) (by omega) s (fun j ↦ fut j.castSucc))
        (fut (Fin.last m)).1 (fut (Fin.last m)).2 := by
  rfl

/-- Future step response sequence emitted from state `s` at time `k` under a continuation
`fut : Fin (N - k) → Inp × Inn` (`hk : k ≤ N`). -/
def PathwiseRealization.futureOutputs {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) {k : ℕ} (hk : k ≤ N)
    (s : R.Carrier ⟨k, Nat.lt_succ_of_le hk⟩) (fut : Fin (N - k) → Inp × Inn) :
    Fin (N - k) → Out :=
  fun j ↦
    let st := R.rolloutFrom (k := k) (m := j.1) (by omega) s (fun i ↦ fut ⟨i.1, by omega⟩)
    R.response ⟨k + j.1, by omega⟩ st (fut j).1 (fut j).2

@[simp]
theorem PathwiseRealization.futureOutputs_apply {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) {k : ℕ} (hk : k ≤ N)
    (s : R.Carrier ⟨k, Nat.lt_succ_of_le hk⟩) (fut : Fin (N - k) → Inp × Inn)
    (j : Fin (N - k)) :
    R.futureOutputs hk s fut j =
      R.response ⟨k + j.1, by omega⟩
        (R.rolloutFrom (k := k) (m := j.1) (by omega) s (fun i ↦ fut ⟨i.1, by omega⟩))
        (fut j).1 (fut j).2 := by
  rfl

/-- A state `s : R.Carrier idx` is reachable if it arises from some initial history `h₀` and
input--innovation prefix of length `idx`. -/
def PathwiseRealization.IsReachableState {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (idx : Fin (N + 1)) (s : R.Carrier idx) : Prop :=
  ∃ (h₀ : H₀) (w : Fin idx.1 → Inp × Inn), R.stateAt idx.1 (Nat.le_of_lt_succ idx.2) h₀ w = s

@[simp]
theorem PathwiseRealization.isReachableState_iff {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (idx : Fin (N + 1)) (s : R.Carrier idx) :
    R.IsReachableState idx s ↔
      ∃ (h₀ : H₀) (w : Fin idx.1 → Inp × Inn),
        R.stateAt idx.1 (Nat.le_of_lt_succ idx.2) h₀ w = s := by
  rfl

/-- A `PathwiseRealization` is reachable when every state at every time index is reachable. -/
def PathwiseRealization.IsReachable {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) : Prop :=
  ∀ idx : Fin (N + 1), ∀ s : R.Carrier idx, R.IsReachableState idx s

@[simp]
theorem PathwiseRealization.isReachable_iff {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) :
    R.IsReachable ↔ ∀ idx : Fin (N + 1), ∀ s : R.Carrier idx, R.IsReachableState idx s := by
  rfl

/-- Two states at time `idx` are pathwise predictively equivalent when every common future
sequence of declared inputs and innovations produces identical future response sequences. -/
def PathwiseRealization.StatesPredictivelyEquiv {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (idx : Fin (N + 1))
    (s s' : R.Carrier idx) : Prop :=
  ∀ fut : Fin (N - idx.1) → Inp × Inn,
    R.futureOutputs (Nat.le_of_lt_succ idx.2) s fut =
      R.futureOutputs (Nat.le_of_lt_succ idx.2) s' fut

@[simp]
theorem PathwiseRealization.statesPredictivelyEquiv_iff {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) (idx : Fin (N + 1))
    (s s' : R.Carrier idx) :
    R.StatesPredictivelyEquiv idx s s' ↔
      ∀ fut : Fin (N - idx.1) → Inp × Inn,
        R.futureOutputs (Nat.le_of_lt_succ idx.2) s fut =
          R.futureOutputs (Nat.le_of_lt_succ idx.2) s' fut := by
  rfl

/-- A `PathwiseRealization` is behaviorally minimal when no two distinct reachable states at the
same time are pathwise predictively equivalent. -/
def PathwiseRealization.IsBehaviorallyMinimal {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) : Prop :=
  ∀ idx : Fin (N + 1), ∀ s s' : R.Carrier idx,
    R.IsReachableState idx s → R.IsReachableState idx s' →
    R.StatesPredictivelyEquiv idx s s' → s = s'

@[simp]
theorem PathwiseRealization.isBehaviorallyMinimal_iff {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R : PathwiseRealization H₀ Inp Inn Out N) :
    R.IsBehaviorallyMinimal ↔
      ∀ idx : Fin (N + 1), ∀ s s' : R.Carrier idx,
        R.IsReachableState idx s → R.IsReachableState idx s' →
        R.StatesPredictivelyEquiv idx s s' → s = s' := by
  rfl

/-- Structure-preserving homomorphism between two `PathwiseRealization`s over the same protocol
signature, intertwining initialization, unifilar transitions, and step responses. -/
structure RealizationHom {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N) where
  /-- Time-indexed state map. -/
  map : ∀ idx : Fin (N + 1), R₁.Carrier idx → R₂.Carrier idx
  /-- Compatibility with initial state map. -/
  map_init : ∀ h₀ : H₀, map 0 (R₁.init h₀) = R₂.init h₀
  /-- Compatibility with unifilar step transitions. -/
  map_step : ∀ (k : Fin N) (s : R₁.Carrier k.castSucc) (u : Inp) (ξ : Inn),
    map k.succ (R₁.step k s u ξ) = R₂.step k (map k.castSucc s) u ξ
  /-- Preservation of step responses. -/
  map_response : ∀ (k : Fin N) (s : R₁.Carrier k.castSucc) (u : Inp) (ξ : Inn),
    R₂.response k (map k.castSucc s) u ξ = R₁.response k s u ξ

/-- Isomorphism of `PathwiseRealization`s as transition--response systems. -/
structure RealizationEquiv {H₀ Inp Inn Out : Type*} {N : ℕ}
    (R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N) where
  /-- Time-indexed state equivalence. -/
  equiv : ∀ idx : Fin (N + 1), R₁.Carrier idx ≃ R₂.Carrier idx
  /-- Compatibility with initial state map. -/
  equiv_init : ∀ h₀ : H₀, equiv 0 (R₁.init h₀) = R₂.init h₀
  /-- Compatibility with unifilar step transitions. -/
  equiv_step : ∀ (k : Fin N) (s : R₁.Carrier k.castSucc) (u : Inp) (ξ : Inn),
    equiv k.succ (R₁.step k s u ξ) = R₂.step k (equiv k.castSucc s) u ξ
  /-- Preservation of step responses. -/
  equiv_response : ∀ (k : Fin N) (s : R₁.Carrier k.castSucc) (u : Inp) (ξ : Inn),
    R₂.response k (equiv k.castSucc s) u ξ = R₁.response k s u ξ

/-! ### 2. Pure interventional effects on lower-finite posets -/

/-- Pure interventional effect $\zeta_t = \sum_{s \preceq t} \mu_{\mathcal{P}}(s, t) F(s)$ on a
lower-finite poset $(\mathcal{P}, \preceq)$. -/
noncomputable def interventionalEffect {P H : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]
    [AddCommGroup H] (F : P → H) (t : P) : H :=
  let _ : LocallyFiniteOrder P := PaperLib.Order.locallyFiniteOrderOfBot P
  let _ : DecidableEq P := Classical.decEq P
  Order.moebiusLowerTransform F t

theorem interventionalEffect_def {P H : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]
    [AddCommGroup H] (F : P → H) :
    interventionalEffect F =
      let _ : LocallyFiniteOrder P := PaperLib.Order.locallyFiniteOrderOfBot P
      let _ : DecidableEq P := Classical.decEq P
      Order.moebiusLowerTransform F := by
  rfl

theorem interventionalEffect_eq_sum_mu {P H : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]
    [LocallyFiniteOrder P] [DecidableEq P] [AddCommGroup H] (F : P → H) (t : P) :
    interventionalEffect F t = ∑ s ∈ Finset.Iic t, IncidenceAlgebra.mu ℤ s t • F s := by
  unfold interventionalEffect
  have hLFO : PaperLib.Order.locallyFiniteOrderOfBot P = ‹LocallyFiniteOrder P› :=
    Subsingleton.elim _ _
  have hDec : Classical.decEq P = ‹DecidableEq P› := Subsingleton.elim _ _
  dsimp only []
  rw [hLFO, hDec, Order.moebiusLowerTransform_apply]

/-- Incidence reconstruction $\sum_{t \preceq a} \zeta_t$ from interventional effects $\zeta$ on a
lower-finite poset $(\mathcal{P}, \preceq)$. -/
def reconstructResponse {P H : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [AddCommMonoid H] (ζ : P → H) (a : P) : H :=
  Order.zetaLowerTransform ζ a

theorem reconstructResponse_def {P H : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [AddCommMonoid H] (ζ : P → H) :
    reconstructResponse ζ = Order.zetaLowerTransform ζ := by
  rfl

@[simp]
theorem reconstructResponse_apply {P H : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [AddCommMonoid H] (ζ : P → H) (a : P) :
    reconstructResponse ζ a = ∑ t ∈ Finset.Iic a, ζ t := by
  unfold reconstructResponse
  exact Order.zetaLowerTransform_apply ζ a

/-- Explicit Boolean lattice pure interventional effect
$\zeta_T = \sum_{B \subseteq T} (-1)^{|T| - |B|} F(B)$. -/
def booleanEffect {ι H : Type*} [AddCommGroup H] (F : Finset ι → H) (T : Finset ι) : H :=
  ∑ B ∈ T.powerset, ((-1 : ℤ) ^ (T.card - B.card)) • F B

theorem booleanEffect_def {ι H : Type*} [AddCommGroup H] (F : Finset ι → H) :
    booleanEffect F = fun T ↦ ∑ B ∈ T.powerset, ((-1 : ℤ) ^ (T.card - B.card)) • F B := by
  rfl

@[simp]
theorem booleanEffect_apply {ι H : Type*} [AddCommGroup H] (F : Finset ι → H) (T : Finset ι) :
    booleanEffect F T = ∑ B ∈ T.powerset, ((-1 : ℤ) ^ (T.card - B.card)) • F B := by
  rfl

/-- Boolean indicator coordinate vector $\mathbf{1}_A \in (\mathrm{Fin}\,m \to \mathbb{R})$ with
entry $1$ on $A$ and $0$ outside $A$. -/
def booleanVertex {m : ℕ} (A : Finset (Fin m)) : Fin m → ℝ :=
  fun i ↦ if i ∈ A then 1 else 0

theorem booleanVertex_def {m : ℕ} (A : Finset (Fin m)) :
    booleanVertex A = fun i ↦ if i ∈ A then 1 else 0 := by
  rfl

@[simp]
theorem booleanVertex_apply {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    booleanVertex A i = if i ∈ A then 1 else 0 := by
  rfl

/-- Support predicate stating that all pure interventional effects vanish outside `K`. -/
def IsEffectSupportedOn {P H : Type*} [Zero H] (K : Set P) (ζ : P → H) : Prop :=
  ∀ t : P, t ∉ K → ζ t = 0

theorem isEffectSupportedOn_def {P H : Type*} [Zero H] (K : Set P) (ζ : P → H) :
    IsEffectSupportedOn K ζ = (∀ t : P, t ∉ K → ζ t = 0) := by
  rfl

@[simp]
theorem isEffectSupportedOn_iff {P H : Type*} [Zero H] {K : Set P} {ζ : P → H} :
    IsEffectSupportedOn K ζ ↔ ∀ t : P, t ∉ K → ζ t = 0 := by
  rfl

/-- Predicted response $F_{\mathcal{K}}(b) = \sum_{t \in \mathcal{K} : t \preceq b} \zeta_t$ at an
arbitrary configuration $b \in \mathcal{P}$ from finite-support effects
$\zeta : \mathcal{K} \to H$. -/
noncomputable def supportedPrediction {P H : Type*} [LE P] [AddCommMonoid H]
    (K : Finset P) (ζ : K → H) (b : P) : H :=
  ∑ t : K, @ite H ((t : P) ≤ b) (Classical.propDecidable _) (ζ t) 0

theorem supportedPrediction_def {P H : Type*} [LE P] [AddCommMonoid H]
    (K : Finset P) (ζ : K → H) :
    supportedPrediction K ζ =
      fun b ↦ ∑ t : K, @ite H ((t : P) ≤ b) (Classical.propDecidable _) (ζ t) 0 := by
  rfl

theorem supportedPrediction_apply_decidable {P H : Type*} [LE P]
    [DecidableRel (· ≤ · : P → P → Prop)] [AddCommMonoid H]
    (K : Finset P) (ζ : K → H) (b : P) :
    supportedPrediction K ζ b = ∑ t : K, if (t : P) ≤ b then ζ t else 0 := by
  unfold supportedPrediction
  congr 1; ext t; split_ifs <;> rfl

/-! ### 3. Incidence design matrices, observation operators, and information -/

/-- Incidence design matrix $X_{\mathcal{D},\mathcal{K}}(i, t) = \mathbf{1}\{t \preceq a_i\}$ for
queried configurations $a : D \to P$ and finite effect support $K \subseteq P$. -/
noncomputable def incidenceMatrix {P D : Type*} [LE P] (a : D → P) (K : Finset P) :
    Matrix D K ℝ :=
  Matrix.of fun (i : D) (t : K) ↦ @ite ℝ ((t : P) ≤ a i) (Classical.propDecidable _) 1 0

theorem incidenceMatrix_def {P D : Type*} [LE P] (a : D → P) (K : Finset P) :
    incidenceMatrix a K =
      Matrix.of fun (i : D) (t : K) ↦
        @ite ℝ ((t : P) ≤ a i) (Classical.propDecidable _) 1 0 := by
  rfl

@[simp]
theorem incidenceMatrix_apply_of_le {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (i : D) (t : K) (h : (t : P) ≤ a i) :
    incidenceMatrix a K i t = 1 := by
  simp [incidenceMatrix, h]

@[simp]
theorem incidenceMatrix_apply_of_not_le {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (i : D) (t : K) (h : ¬ (t : P) ≤ a i) :
    incidenceMatrix a K i t = 0 := by
  simp [incidenceMatrix, h]

theorem incidenceMatrix_apply_decidable {P D : Type*} [LE P]
    [DecidableRel (· ≤ · : P → P → Prop)] (a : D → P) (K : Finset P) (i : D) (t : K) :
    incidenceMatrix a K i t = if (t : P) ≤ a i then 1 else 0 := by
  by_cases h : (t : P) ≤ a i
  · simp [h]
  · simp [h]

/-- Vector-valued incidence observation map $(X_{\mathcal{D},\mathcal{K}} \otimes I_H) :
(\mathcal{K} \to H) \to_{\mathbb{R}} (\mathcal{D} \to H)$ acting coordinatewise on $H$. -/
noncomputable def incidenceObsLin {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (H : Type*) [AddCommGroup H] [Module ℝ H] : (K → H) →ₗ[ℝ] (D → H) where
  toFun ζ i := ∑ t : K, incidenceMatrix a K i t • ζ t
  map_add' ζ₁ ζ₂ := by
    ext i
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c ζ := by
    ext i
    simp [Finset.smul_sum, smul_comm (incidenceMatrix a K i _) c]

@[simp]
theorem incidenceObsLin_apply {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (H : Type*) [AddCommGroup H] [Module ℝ H] (ζ : K → H) (i : D) :
    incidenceObsLin a K H ζ i = ∑ t : K, incidenceMatrix a K i t • ζ t := by
  rfl

/-- Evaluating `incidenceObsLin` at design index `i` coincides with `supportedPrediction` at
`a i`. -/
theorem incidenceObsLin_eq_supportedPrediction {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (H : Type*) [AddCommGroup H] [Module ℝ H] (ζ : K → H) (i : D) :
    incidenceObsLin a K H ζ i = supportedPrediction K ζ (a i) := by
  rw [incidenceObsLin_apply]
  unfold supportedPrediction
  congr 1; ext t
  by_cases h : (t : P) ≤ a i
  · simp [h]
  · simp [h]

/-- Hilbert-space observation operator $(X \otimes I_H) : L^2(\kappa; H) \to_{\mathbb{R}}
L^2(\iota; H)$ induced by a real matrix $X : \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{R}$. -/
def matrixTensorIdLin {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ)
    (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H] :
    PiLp 2 (fun _ : κ ↦ H) →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ H) where
  toFun ζ := WithLp.toLp 2 fun i ↦ ∑ t : κ, X i t • ζ.ofLp t
  map_add' ζ₁ ζ₂ := by
    ext i
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c ζ := by
    ext i
    simp [Finset.smul_sum, smul_comm (X i _) c]

@[simp]
theorem matrixTensorIdLin_apply {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ)
    (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ζ : PiLp 2 (fun _ : κ ↦ H)) (i : ι) :
    (matrixTensorIdLin X H ζ).ofLp i = ∑ t : κ, X i t • ζ.ofLp t := by
  rfl

/-- Hilbert-space incidence observation operator $(X_{\mathcal{D},\mathcal{K}} \otimes I_H)$ on
`PiLp 2`. -/
noncomputable def incidenceObsEuclidean {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H] :
    PiLp 2 (fun _ : K ↦ H) →ₗ[ℝ] PiLp 2 (fun _ : D ↦ H) :=
  matrixTensorIdLin (incidenceMatrix a K) H

@[simp]
theorem incidenceObsEuclidean_apply {P D : Type*} [LE P] (a : D → P) (K : Finset P)
    (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ζ : PiLp 2 (fun _ : K ↦ H)) (i : D) :
    (incidenceObsEuclidean a K H ζ).ofLp i = ∑ t : K, incidenceMatrix a K i t • ζ.ofLp t := by
  rfl

/-- Coordinate Kronecker observation matrix $\mathcal{A}_{\mathcal{D}} =
X_{\mathcal{D},\mathcal{K}} \otimes I_d$ for $\mathbb{H} \cong \mathbb{R}^d$. -/
noncomputable def incidenceKronecker {P D : Type*} [LE P] (a : D → P) (K : Finset P) (d : ℕ) :
    Matrix (D × Fin d) (K × Fin d) ℝ :=
  incidenceMatrix a K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem incidenceKronecker_def {P D : Type*} [LE P] (a : D → P) (K : Finset P) (d : ℕ) :
    incidenceKronecker a K d = incidenceMatrix a K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

@[simp]
theorem incidenceKronecker_apply {P D : Type*} [LE P] (a : D → P) (K : Finset P) (d : ℕ)
    (id₁ : D × Fin d) (tk₂ : K × Fin d) :
    incidenceKronecker a K d id₁ tk₂ =
      incidenceMatrix a K id₁.1 tk₂.1 * (1 : Matrix (Fin d) (Fin d) ℝ) id₁.2 tk₂.2 := by
  rfl

/-- Fisher/GLS design information matrix $\mathcal{I} = A^\top V^{-1} A$. -/
noncomputable def designInformationMatrix {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n p ℝ) (V : Matrix n n ℝ) : Matrix p p ℝ :=
  Aᵀ * V⁻¹ * A

theorem designInformationMatrix_def {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n p ℝ) (V : Matrix n n ℝ) :
    designInformationMatrix A V = Aᵀ * V⁻¹ * A := by
  rfl

/-! ### 4. Geometric response classes and trajectory residual complexity -/

/-- Discrete path variation
$\mathrm{Var}(Q_{0:N-1}) = \sum_{k=0}^{N-2} \|Q_{k+1} - Q_k\|_{\mathbb{Q}}$
along an $N$-step sequence of effective maps. -/
def pathVariation {QSpace : Type*} [SeminormedAddCommGroup QSpace] {N : ℕ}
    (Q : Fin N → QSpace) : ℝ :=
  ∑ k : Fin (N - 1), ‖Q ⟨k.1 + 1, by omega⟩ - Q ⟨k.1, by omega⟩‖

theorem pathVariation_def {QSpace : Type*} [SeminormedAddCommGroup QSpace] {N : ℕ}
    (Q : Fin N → QSpace) :
    pathVariation Q = ∑ k : Fin (N - 1), ‖Q ⟨k.1 + 1, by omega⟩ - Q ⟨k.1, by omega⟩‖ := by
  rfl

@[simp]
theorem pathVariation_zero_steps {QSpace : Type*} [SeminormedAddCommGroup QSpace]
    (Q : Fin 0 → QSpace) : pathVariation Q = 0 := by
  simp [pathVariation]

@[simp]
theorem pathVariation_one_step {QSpace : Type*} [SeminormedAddCommGroup QSpace]
    (Q : Fin 1 → QSpace) : pathVariation Q = 0 := by
  simp [pathVariation]

theorem pathVariation_nonneg {QSpace : Type*} [SeminormedAddCommGroup QSpace] {N : ℕ}
    (Q : Fin N → QSpace) : 0 ≤ pathVariation Q :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Restricted geometric response class
$\mathcal{M}_{\mathcal{F}, B} =
\{(-Q_k \alpha_k)_{k=0}^{N-1} : Q_k \in \mathcal{P}_{\mathcal{F}}(\theta_k),\
\mathrm{Var}(Q_{0:N-1}) \le B\}$ in the stacked response space `PiLp 2`. -/
def restrictedResponseClass {QSpace HSpace : Type*} [SeminormedAddCommGroup QSpace]
    [SeminormedAddCommGroup HSpace] {N : ℕ}
    (fiber : Fin N → Set QSpace) (act : Fin N → QSpace → HSpace) (B : ℝ) :
    Set (PiLp 2 (fun _ : Fin N ↦ HSpace)) :=
  {u | ∃ Q : Fin N → QSpace,
    (∀ k, Q k ∈ fiber k) ∧ pathVariation Q ≤ B ∧ ∀ k, u.ofLp k = - act k (Q k)}

theorem restrictedResponseClass_def {QSpace HSpace : Type*} [SeminormedAddCommGroup QSpace]
    [SeminormedAddCommGroup HSpace] {N : ℕ}
    (fiber : Fin N → Set QSpace) (act : Fin N → QSpace → HSpace) (B : ℝ) :
    restrictedResponseClass fiber act B =
      {u | ∃ Q : Fin N → QSpace,
        (∀ k, Q k ∈ fiber k) ∧ pathVariation Q ≤ B ∧ ∀ k, u.ofLp k = - act k (Q k)} := by
  rfl

@[simp]
theorem mem_restrictedResponseClass_iff {QSpace HSpace : Type*} [SeminormedAddCommGroup QSpace]
    [SeminormedAddCommGroup HSpace] {N : ℕ}
    {fiber : Fin N → Set QSpace} {act : Fin N → QSpace → HSpace} {B : ℝ}
    {u : PiLp 2 (fun _ : Fin N ↦ HSpace)} :
    u ∈ restrictedResponseClass fiber act B ↔
      ∃ Q : Fin N → QSpace,
        (∀ k, Q k ∈ fiber k) ∧ pathVariation Q ≤ B ∧ ∀ k, u.ofLp k = - act k (Q k) := by
  rfl

/-- Trajectory residual complexity
$\mathrm{TRC}_{\mathcal{M}}(u) = \inf_{m \in \mathcal{M}} \|u - m\|$
relative to a response class $\mathcal{M}$. -/
noncomputable def trajectoryResidualComplexity {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) : ℝ :=
  sInf ((fun m ↦ ‖u - m‖) '' M)

theorem trajectoryResidualComplexity_def {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) :
    trajectoryResidualComplexity M u = sInf ((fun m ↦ ‖u - m‖) '' M) := by
  rfl

/-- Trajectory geometric explanation rate
$\mathrm{TGER}_{\mathcal{M}}(u) = 1 - \mathrm{TRC}_{\mathcal{M}}(u) / \|u\|$. -/
noncomputable def trajectoryExplanationRate {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) : ℝ :=
  1 - trajectoryResidualComplexity M u / ‖u‖

theorem trajectoryExplanationRate_def {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) :
    trajectoryExplanationRate M u = 1 - trajectoryResidualComplexity M u / ‖u‖ := by
  rfl

end Papers.arxiv_2607_07206
