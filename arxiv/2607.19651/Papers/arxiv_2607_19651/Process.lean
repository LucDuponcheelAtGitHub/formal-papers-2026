module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.Defs
public import PaperLib.Probability.MarkovProcess.CountableJumpExcursion

import Mathlib.Basic.Countable.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Jump Processes, State Carriers, and Symmetries

This module constructs the canonical countable state-space wrappers `UnbiasedState` and
`BiasedState`, instantiates the continuous-time `MarkJumpProcess` models without and with
communication bias (Eq. (3), Eq. (7)), defines the greedy
and near-greedy step events (`\xi_n^u`, `\tilde{\xi}_n^{\alpha,u}`) and `zeta` parameters,
proves basic ladder/consensus set inclusions and macroscopic identities, and establishes
actor/opinion permutation equivariance for hitting-time distributions.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset ProbabilityTheory

/-! ### Countable state carriers and subsets -/

/-- State type for the unbiased social pressure space `\mathcal{S}` (Eq. (2)). -/
@[ext]
structure UnbiasedState (N M : ℕ) [NeZero N] [NeZero M] where
  /-- Underlying `N × M` social pressure matrix. -/
  val : Matrix (Fin N) (Fin M) ℝ
  /-- Membership in `\mathcal{S}`. -/
  mem : val ∈ unbiasedStateSpace N M

instance instMeasurableSpaceUnbiasedState (N M : ℕ) [NeZero N] [NeZero M] :
    MeasurableSpace (UnbiasedState N M) := ⊤

instance instDiscreteMeasurableSpaceUnbiasedState (N M : ℕ) [NeZero N] [NeZero M] :
    DiscreteMeasurableSpace (UnbiasedState N M) := ⟨fun _ ↦ trivial⟩

instance instCountableUnbiasedState (N M : ℕ) [NeZero N] [NeZero M] :
    Countable (UnbiasedState N M) := by
  classical
  let decode : (Fin N → Fin M → ℤ × ℤ) → Matrix (Fin N) (Fin M) ℝ :=
    fun z a o ↦ ((z a o).1 : ℝ) + (1 / ((M : ℝ) - 1)) * ((z a o).2 : ℝ)
  let f : UnbiasedState N M → Fin N → Fin M → ℤ × ℤ := fun u a o ↦
    let h := (mem_unbiasedStateSpace_iff.mp u.mem).1 a o
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hval : ∀ u : UnbiasedState N M, u.val = decode (f u) := fun u ↦ by
    ext a o
    exact Classical.choose_spec (Classical.choose_spec
      ((mem_unbiasedStateSpace_iff.mp u.mem).1 a o))
  refine Function.Injective.countable (f := f) fun u v huv ↦ ?_
  ext1
  rw [hval u, hval v, huv]

/-- Zero matrix as an element of `UnbiasedState N M`. -/
def unbiasedZero (N M : ℕ) [NeZero N] [NeZero M] : UnbiasedState N M :=
  ⟨0, zero_mem_unbiasedStateSpace N M⟩

@[simp, grind =]
theorem val_unbiasedZero (N M : ℕ) [NeZero N] [NeZero M] :
    (unbiasedZero N M).val = 0 := by
  unfold unbiasedZero; rfl

/-- Lift a subset of `Matrix (Fin N) (Fin M) ℝ` to `Set (UnbiasedState N M)`. -/
def unbiasedSet {N M : ℕ} [NeZero N] [NeZero M] (S : Set (Matrix (Fin N) (Fin M) ℝ)) :
    Set (UnbiasedState N M) :=
  {u | u.val ∈ S}

theorem unbiasedSet_def {N M : ℕ} [NeZero N] [NeZero M] (S : Set (Matrix (Fin N) (Fin M) ℝ)) :
    unbiasedSet (N := N) (M := M) S = {u | u.val ∈ S} := by
  unfold unbiasedSet; rfl

@[simp, grind =]
theorem mem_unbiasedSet_iff {N M : ℕ} [NeZero N] [NeZero M]
    {S : Set (Matrix (Fin N) (Fin M) ℝ)} {u : UnbiasedState N M} :
    u ∈ unbiasedSet S ↔ u.val ∈ S := by
  unfold unbiasedSet; rfl

/-- State type for the repaired communication-biased space `\mathcal{S}^\alpha`. -/
@[ext]
structure BiasedState (N M : ℕ) (α : ℝ) where
  /-- Underlying `N × M` social pressure matrix. -/
  val : Matrix (Fin N) (Fin M) ℝ
  /-- Membership in `\mathcal{S}^\alpha`. -/
  mem : val ∈ biasedStateSpace N M α

instance instMeasurableSpaceBiasedState (N M : ℕ) (α : ℝ) :
    MeasurableSpace (BiasedState N M α) := ⊤

instance instDiscreteMeasurableSpaceBiasedState (N M : ℕ) (α : ℝ) :
    DiscreteMeasurableSpace (BiasedState N M α) := ⟨fun _ ↦ trivial⟩

instance instCountableBiasedState (N M : ℕ) (α : ℝ) :
    Countable (BiasedState N M α) := by
  classical
  let decode : (Fin N → Fin M → ℕ) → Matrix (Fin N) (Fin M) ℝ :=
    fun c a p ↦ biasedRow α (c a) p
  let f : BiasedState N M α → Fin N → Fin M → ℕ := fun u ↦
    Classical.choose (mem_biasedStateSpace_iff.mp u.mem)
  have hval : ∀ u : BiasedState N M α, u.val = decode (f u) := fun u ↦ by
    ext a p
    exact (Classical.choose_spec (mem_biasedStateSpace_iff.mp u.mem)).2.2 a p
  refine Function.Injective.countable (f := f) fun u v huv ↦ ?_
  ext1
  rw [hval u, hval v, huv]

/-- Lift a subset of `Matrix (Fin N) (Fin M) ℝ` to `Set (BiasedState N M α)`. -/
def biasedSet {N M : ℕ} {α : ℝ} (S : Set (Matrix (Fin N) (Fin M) ℝ)) :
    Set (BiasedState N M α) :=
  {u | u.val ∈ S}

theorem biasedSet_def {N M : ℕ} {α : ℝ} (S : Set (Matrix (Fin N) (Fin M) ℝ)) :
    biasedSet (N := N) (M := M) (α := α) S = {u | u.val ∈ S} := by
  unfold biasedSet; rfl

@[simp, grind =]
theorem mem_biasedSet_iff {N M : ℕ} {α : ℝ}
    {S : Set (Matrix (Fin N) (Fin M) ℝ)} {u : BiasedState N M α} :
    u ∈ biasedSet S ↔ u.val ∈ S := by
  unfold biasedSet; rfl

/-! ### Continuous-time Markov jump processes -/

/-- Step transition of the unbiased model on `UnbiasedState N M`. -/
noncomputable def unbiasedStep {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (i : Fin N × Fin M) (u : UnbiasedState N M) : UnbiasedState N M :=
  ⟨piOp i.1 i.2 u.val, piOp_mem_unbiasedStateSpace hM u.mem i.1 i.2⟩

theorem unbiasedStep_def {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    unbiasedStep (N := N) (M := M) hM =
      fun i u ↦ ⟨piOp i.1 i.2 u.val, piOp_mem_unbiasedStateSpace hM u.mem i.1 i.2⟩ := by
  unfold unbiasedStep; rfl

@[simp, grind =]
theorem val_unbiasedStep {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (i : Fin N × Fin M) (u : UnbiasedState N M) :
    (unbiasedStep hM i u).val = piOp i.1 i.2 u.val := by rfl

/-- Continuous-time Markov jump process `(U_t^{\beta,u})_{t \ge 0}` without communication bias
(Eq. (3)). -/
noncomputable def unbiasedProcess (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) :
    MarkJumpProcess (UnbiasedState N M) (Fin N × Fin M) where
  step := unbiasedStep hM
  rate u i := Real.exp (β * u.val i.1 i.2)
  rate_pos _ _ := Real.exp_pos _

@[simp, grind =]
theorem unbiasedProcess_step {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (i : Fin N × Fin M) (u : UnbiasedState N M) :
    (unbiasedProcess N M hM β).step i u = unbiasedStep hM i u := by rfl

@[simp, grind =]
theorem unbiasedProcess_rate {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (i : Fin N × Fin M) :
    (unbiasedProcess N M hM β).rate u i = Real.exp (β * u.val i.1 i.2) := by rfl

theorem unbiasedProcess_totalRate {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) :
    (unbiasedProcess N M hM β).totalRate u =
      ∑ o : Fin M, ∑ a : Fin N, Real.exp (β * u.val a o) := by
  rw [(unbiasedProcess N M hM β).totalRate_apply u, Fintype.sum_prod_type_right]
  simp only [unbiasedProcess_rate]

theorem unbiasedProcess_generator {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (f : UnbiasedState N M → ℝ) (u : UnbiasedState N M) :
    (unbiasedProcess N M hM β).generator f u =
      ∑ o : Fin M, ∑ a : Fin N,
        Real.exp (β * u.val a o) * (f (unbiasedStep hM (a, o) u) - f u) := by
  rw [(unbiasedProcess N M hM β).generator_apply f u, Fintype.sum_prod_type_right]
  simp only [unbiasedProcess_rate, unbiasedProcess_step]

/-- Step transition of the communication-biased model on `BiasedState N M α`. -/
noncomputable def biasedStep {N M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (i : Fin N × Fin M) (u : BiasedState N M α) : BiasedState N M α :=
  ⟨biasOp α i.1 i.2 u.val, biasOp_mem_biasedStateSpace hM α i.1 i.2 u.mem⟩

theorem biasedStep_def {N M : ℕ} (hM : 2 ≤ M) (α : ℝ) :
    biasedStep (N := N) (M := M) hM α =
      fun i u ↦ ⟨biasOp α i.1 i.2 u.val, biasOp_mem_biasedStateSpace hM α i.1 i.2 u.mem⟩ := by
  unfold biasedStep; rfl

@[simp, grind =]
theorem val_biasedStep {N M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (i : Fin N × Fin M) (u : BiasedState N M α) :
    (biasedStep hM α i u).val = biasOp α i.1 i.2 u.val := by rfl

/-- Continuous-time Markov jump process `(U_t^{\alpha,\beta,u})_{t \ge 0}` with communication bias
(Eq. (7)). -/
noncomputable def biasedProcess (N M : ℕ) (hM : 2 ≤ M) (α β : ℝ) :
    MarkJumpProcess (BiasedState N M α) (Fin N × Fin M) where
  step := biasedStep hM α
  rate u i := Real.exp (β * u.val i.1 i.2)
  rate_pos _ _ := Real.exp_pos _

@[simp, grind =]
theorem biasedProcess_step {N M : ℕ} (hM : 2 ≤ M) (α β : ℝ)
    (i : Fin N × Fin M) (u : BiasedState N M α) :
    (biasedProcess N M hM α β).step i u = biasedStep hM α i u := by rfl

@[simp, grind =]
theorem biasedProcess_rate {N M : ℕ} (hM : 2 ≤ M) (α β : ℝ)
    (u : BiasedState N M α) (i : Fin N × Fin M) :
    (biasedProcess N M hM α β).rate u i = Real.exp (β * u.val i.1 i.2) := by rfl

theorem biasedProcess_totalRate {N M : ℕ} (hM : 2 ≤ M) (α β : ℝ) (u : BiasedState N M α) :
    (biasedProcess N M hM α β).totalRate u =
      ∑ o : Fin M, ∑ a : Fin N, Real.exp (β * u.val a o) := by
  rw [(biasedProcess N M hM α β).totalRate_apply u, Fintype.sum_prod_type_right]
  simp only [biasedProcess_rate]

theorem biasedProcess_generator {N M : ℕ} (hM : 2 ≤ M) (α β : ℝ)
    (f : BiasedState N M α → ℝ) (u : BiasedState N M α) :
    (biasedProcess N M hM α β).generator f u =
      ∑ o : Fin M, ∑ a : Fin N,
        Real.exp (β * u.val a o) * (f (biasedStep hM α (a, o) u) - f u) := by
  rw [(biasedProcess N M hM α β).generator_apply f u, Fintype.sum_prod_type_right]
  simp only [biasedProcess_rate, biasedProcess_step]

/-! ### Greedy events, near-greedy events, and `zeta` parameters -/

/-- Predicate asserting `(a, o)` achieves the maximum entry of social pressure matrix `u`. -/
def IsGreedyPair {N M : ℕ} [NeZero N] [NeZero M]
    (u : Matrix (Fin N) (Fin M) ℝ) (i : Fin N × Fin M) : Prop :=
  u i.1 i.2 = maxEntry u

theorem isGreedyPair_def {N M : ℕ} [NeZero N] [NeZero M] :
    IsGreedyPair (N := N) (M := M) = fun u i ↦ u i.1 i.2 = maxEntry u := by
  unfold IsGreedyPair; rfl

@[simp, grind =]
theorem isGreedyPair_iff {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} {i : Fin N × Fin M} :
    IsGreedyPair u i ↔ u i.1 i.2 = maxEntry u := by
  unfold IsGreedyPair; rfl

theorem isGreedyPair_iff_forall_le {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} {i : Fin N × Fin M} :
    IsGreedyPair u i ↔ ∀ a o, u a o ≤ u i.1 i.2 := by
  rw [isGreedyPair_iff]
  refine ⟨fun h a o ↦ (le_maxEntry u a o).trans_eq h.symm, fun h ↦ ?_⟩
  exact le_antisymm (le_maxEntry u i.1 i.2) (maxEntry_le_iff.mpr h)

/-- Near-greedy pair predicate `u(a,o) > maxEntry u - gamma / 2` used in Appendix C. -/
def IsNearGreedyPair {N M : ℕ} [NeZero N] [NeZero M] (α : ℝ)
    (u : Matrix (Fin N) (Fin M) ℝ) (i : Fin N × Fin M) : Prop :=
  maxEntry u - gammaParam M α / 2 < u i.1 i.2

theorem isNearGreedyPair_def {N M : ℕ} [NeZero N] [NeZero M] (α : ℝ) :
    IsNearGreedyPair (N := N) (M := M) α =
      fun u i ↦ maxEntry u - gammaParam M α / 2 < u i.1 i.2 := by
  unfold IsNearGreedyPair; rfl

@[simp, grind =]
theorem isNearGreedyPair_iff {N M : ℕ} [NeZero N] [NeZero M] {α : ℝ}
    {u : Matrix (Fin N) (Fin M) ℝ} {i : Fin N × Fin M} :
    IsNearGreedyPair α u i ↔ maxEntry u - gammaParam M α / 2 < u i.1 i.2 := by
  unfold IsNearGreedyPair; rfl

theorem isNearGreedyPair_of_isGreedyPair {N M : ℕ} [NeZero N] [NeZero M] {α : ℝ}
    (hγ : 0 < gammaParam M α) {u : Matrix (Fin N) (Fin M) ℝ} {i : Fin N × Fin M}
    (h : IsGreedyPair u i) : IsNearGreedyPair α u i := by
  rw [isNearGreedyPair_iff, isGreedyPair_iff.mp h]
  linarith

/-- Zero-indexed greedy step event `\xi_{j+1}^u`: the `(j+1)`-th expression chooses a maximal
social-pressure pair from `U_{T_j}^{\beta,u}`. -/
def greedyEvent {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (j : ℕ) : Set (JumpClockSpace (Fin N × Fin M)) :=
  {ω | IsGreedyPair ((unbiasedProcess N M hM β).stateAtStep u ω j).val
    ((unbiasedProcess N M hM β).markAtStep u ω j)}

theorem greedyEvent_def {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) (j : ℕ) :
    greedyEvent hM β u j =
      {ω | IsGreedyPair ((unbiasedProcess N M hM β).stateAtStep u ω j).val
        ((unbiasedProcess N M hM β).markAtStep u ω j)} := by rfl

@[simp, grind =]
theorem mem_greedyEvent_iff {N M : ℕ} [NeZero N] [NeZero M] {hM : 2 ≤ M} {β : ℝ}
    {u : UnbiasedState N M} {j : ℕ} {ω : JumpClockSpace (Fin N × Fin M)} :
    ω ∈ greedyEvent hM β u j ↔
      IsGreedyPair ((unbiasedProcess N M hM β).stateAtStep u ω j).val
        ((unbiasedProcess N M hM β).markAtStep u ω j) := by
  unfold greedyEvent; rfl

/-- Zero-indexed near-greedy step event `\tilde{\xi}_{j+1}^{\alpha,u}` from Appendix C. -/
def nearGreedyEvent {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (α β : ℝ)
    (u : BiasedState N M α) (j : ℕ) : Set (JumpClockSpace (Fin N × Fin M)) :=
  {ω | IsNearGreedyPair α ((biasedProcess N M hM α β).stateAtStep u ω j).val
    ((biasedProcess N M hM α β).markAtStep u ω j)}

theorem nearGreedyEvent_def {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (α β : ℝ)
    (u : BiasedState N M α) (j : ℕ) :
    nearGreedyEvent hM α β u j =
      {ω | IsNearGreedyPair α ((biasedProcess N M hM α β).stateAtStep u ω j).val
        ((biasedProcess N M hM α β).markAtStep u ω j)} := by rfl

@[simp, grind =]
theorem mem_nearGreedyEvent_iff {N M : ℕ} [NeZero N] [NeZero M] {hM : 2 ≤ M} {α β : ℝ}
    {u : BiasedState N M α} {j : ℕ} {ω : JumpClockSpace (Fin N × Fin M)} :
    ω ∈ nearGreedyEvent hM α β u j ↔
      IsNearGreedyPair α ((biasedProcess N M hM α β).stateAtStep u ω j).val
        ((biasedProcess N M hM α β).markAtStep u ω j) := by
  unfold nearGreedyEvent; rfl

/-- Greedy step probability lower bound `\zeta_\beta` (Proposition 8). -/
noncomputable def zetaBeta (N M : ℕ) (β : ℝ) : ℝ :=
  Real.exp (β / ((M : ℝ) - 1)) / (Real.exp (β / ((M : ℝ) - 1)) + (M : ℝ) * (N : ℝ))

theorem zetaBeta_def (N M : ℕ) (β : ℝ) :
    zetaBeta N M β =
      Real.exp (β / ((M : ℝ) - 1)) / (Real.exp (β / ((M : ℝ) - 1)) + (M : ℝ) * (N : ℝ)) := by
  unfold zetaBeta; rfl

theorem zetaBeta_pos (N M : ℕ) (β : ℝ) : 0 < zetaBeta N M β := by
  unfold zetaBeta
  have h1 : 0 < Real.exp (β / ((M : ℝ) - 1)) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
  exact div_pos h1 (by linarith)

theorem zetaBeta_le_one (N M : ℕ) (β : ℝ) : zetaBeta N M β ≤ 1 := by
  unfold zetaBeta
  have h1 : 0 < Real.exp (β / ((M : ℝ) - 1)) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- Near-greedy step probability lower bound `\zeta_{\alpha,\beta}`
(Proposition 24). -/
noncomputable def zetaAlphaBeta (N M : ℕ) (α β : ℝ) : ℝ :=
  Real.exp ((β / 2) * gammaParam M α) /
    (Real.exp ((β / 2) * gammaParam M α) + (M : ℝ) * (N : ℝ))

theorem zetaAlphaBeta_def (N M : ℕ) (α β : ℝ) :
    zetaAlphaBeta N M α β =
      Real.exp ((β / 2) * gammaParam M α) /
        (Real.exp ((β / 2) * gammaParam M α) + (M : ℝ) * (N : ℝ)) := by
  unfold zetaAlphaBeta; rfl

theorem zetaAlphaBeta_pos (N M : ℕ) (α β : ℝ) : 0 < zetaAlphaBeta N M α β := by
  unfold zetaAlphaBeta
  have h1 : 0 < Real.exp ((β / 2) * gammaParam M α) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
  exact div_pos h1 (by linarith)

theorem zetaAlphaBeta_le_one (N M : ℕ) (α β : ℝ) : zetaAlphaBeta N M α β ≤ 1 := by
  unfold zetaAlphaBeta
  have h1 : 0 < Real.exp ((β / 2) * gammaParam M α) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem gammaParam_pos_of_lt {M : ℕ} {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) :
    0 < gammaParam M α := by
  rw [gammaParam_def]; linarith

theorem gammaParam_le_of_nonneg {M : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    gammaParam M α ≤ 1 / ((M : ℝ) - 1) := by
  rw [gammaParam_def]; linarith

/-! ### Macroscopic observables, structural inclusions, and canonical ladders -/

theorem actorTrust_unbiased {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ unbiasedStateSpace N M) (a : Fin N) :
    actorTrust a u = 0 := by
  rw [actorTrust_apply]
  exact (mem_unbiasedStateSpace_iff.mp hu).2.2 a

theorem publicOpinion_sum_unbiased {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ unbiasedStateSpace N M) :
    ∑ o : Fin M, publicOpinion o u = 0 := by
  simp_rw [publicOpinion_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ ↦ (mem_unbiasedStateSpace_iff.mp hu).2.2 a

theorem biasedStateSpace_zero_notin {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα : α ≠ 0) :
    (0 : Matrix (Fin N) (Fin M) ℝ) ∉ biasedStateSpace N M α := by
  intro h0
  rcases mem_biasedStateSpace_iff.mp h0 with ⟨c, hinj, ⟨a₀, ha₀⟩, hrow⟩
  have hMne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  let a₁ : Fin N := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have ha₁_ne : a₁ ≠ a₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [a₁] at hval
    split_ifs at hval with h00 <;> omega
  have hsum_ne : ∑ p : Fin M, c a₁ p ≠ 0 := by
    intro hsum0
    exact ha₁_ne (hinj (hsum0.trans ha₀.symm))
  have hpos : (0 : ℝ) < ((∑ p : Fin M, c a₁ p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hsum_ne
  have hzero_sum : ∑ p : Fin M, biasedRow α (c a₁) p = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have := hrow a₁ p
    simp only [Matrix.zero_apply] at this
    exact this.symm
  rw [sum_biasedRow hM α (c a₁)] at hzero_sum
  have hmul : (((∑ q : Fin M, c a₁ q : ℕ) : ℝ) * ((M : ℝ) - 1)) * α = 0 := hzero_sum
  rcases mul_eq_zero.mp hmul with h1 | h2
  · rcases mul_eq_zero.mp h1 with h11 | h12
    · linarith
    · exact hMne h12
  · exact hα h2

theorem ladderSet_subset_hatLadderSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    ladderSet N M o ⊆ hatLadderSet N M o := by
  intro u hu
  rcases mem_ladderSet_iff.mp hu with ⟨huS, ⟨f, hf⟩, hother⟩
  refine mem_hatLadderSet_iff.mpr ⟨huS, fun a ↦ ⟨f a, hf a⟩, ?_, ⟨f.symm 0, ?_⟩, hother⟩
  · intro a b hab
    dsimp only at hab
    rw [hf a, hf b] at hab
    exact f.injective (Fin.ext (Nat.cast_injective hab))
  · simp [hf (f.symm 0)]

theorem hatLadderSet_subset_consensusSet {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) (o : Fin M) :
    hatLadderSet N M o ⊆ consensusSet N M o := by
  intro u hu
  rcases mem_hatLadderSet_iff.mp hu with ⟨huS, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
  have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hu_ne : u ≠ 0 := by
    intro h0
    let a₁ : Fin N := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have ha₁_ne : a₁ ≠ a₀ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [a₁] at hval
      split_ifs at hval <;> omega
    have hu1 : u a₁ o = 0 := by rw [h0]; rfl
    exact ha₁_ne (hinj (hu1.trans ha₀.symm))
  refine mem_consensusSet_iff.mpr ⟨huS, hu_ne, fun a ↦ ?_, fun a p hpo ↦ ?_⟩
  · obtain ⟨k, hka⟩ := hk a
    rw [hka]; positivity
  · rw [hother a p hpo]
    obtain ⟨k, hka⟩ := hk a
    rw [hka]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hMsub.le

theorem ladderSet_subset_consensusSet {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) (o : Fin M) :
    ladderSet N M o ⊆ consensusSet N M o :=
  (ladderSet_subset_hatLadderSet N M o).trans (hatLadderSet_subset_consensusSet hN hM o)

theorem consensusSet_disjoint_otherConsensusSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Disjoint (consensusSet N M o) (otherConsensusSet N M o) := by
  rw [Set.disjoint_left]
  intro u huo huother
  rcases mem_consensusSet_iff.mp huo with ⟨huS, hu_ne, _, hu_neg⟩
  rcases mem_otherConsensusSet_iff.mp huother with ⟨p, hpo, hup⟩
  rcases mem_consensusSet_iff.mp hup with ⟨_, _, _, hp_neg⟩
  apply hu_ne
  ext a q
  have hrow_nonpos : ∀ r : Fin M, u a r ≤ 0 := fun r ↦ by
    by_cases hro : r = o
    · subst hro; exact hp_neg a r hpo.symm
    · exact hu_neg a r hro
  have hrow_sum : ∑ r : Fin M, u a r = 0 := (mem_unbiasedStateSpace_iff.mp huS).2.2 a
  exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ hrow_nonpos r).mp hrow_sum q (mem_univ q)

theorem biasedLadderSet_subset_biasedHatLadderSet (N M : ℕ) [NeZero N] (α : ℝ) (o : Fin M) :
    biasedLadderSet N M α o ⊆ biasedHatLadderSet N M α o := by
  intro u hu
  rcases mem_biasedLadderSet_iff.mp hu with ⟨huS, ⟨f, hf⟩, hother⟩
  refine mem_biasedHatLadderSet_iff.mpr ⟨huS, fun a ↦ ⟨f a, hf a⟩, ?_, ⟨f.symm 0, ?_⟩, hother⟩
  · intro a b hab
    dsimp only at hab
    rw [hf a, hf b] at hab
    exact f.injective (Fin.ext (Nat.cast_injective hab))
  · simp [hf (f.symm 0)]

theorem biasedHatLadderSet_subset_biasedConsensusSet {N M : ℕ}
    (hN : 2 ≤ N) {α : ℝ} (hγ : 0 ≤ gammaParam M α) (o : Fin M) :
    biasedHatLadderSet N M α o ⊆ biasedConsensusSet N M α o := by
  intro u hu
  rcases mem_biasedHatLadderSet_iff.mp hu with ⟨huS, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    let a₁ : Fin N := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have ha₁_ne : a₁ ≠ a₀ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [a₁] at hval
      split_ifs at hval <;> omega
    have hu1 : u a₁ o = 0 := by rw [h0]; rfl
    exact ha₁_ne (hinj (hu1.trans ha₀.symm))
  refine mem_biasedConsensusSet_iff.mpr ⟨huS, hu_ne, fun a ↦ ?_, fun a p hpo ↦ ?_⟩
  · obtain ⟨k, hka⟩ := hk a
    rw [hka]; positivity
  · rw [hother a p hpo]
    obtain ⟨k, hka⟩ := hk a
    rw [hka]
    nlinarith

theorem biasedLadderSet_subset_biasedConsensusSet {N M : ℕ} [NeZero N]
    (hN : 2 ≤ N) {α : ℝ} (hγ : 0 ≤ gammaParam M α) (o : Fin M) :
    biasedLadderSet N M α o ⊆ biasedConsensusSet N M α o :=
  (biasedLadderSet_subset_biasedHatLadderSet N M α o).trans
    (biasedHatLadderSet_subset_biasedConsensusSet hN hγ o)

theorem biasedConsensusSet_disjoint_otherBiasedConsensusSet (N M : ℕ) (hM : 2 ≤ M)
    {α : ℝ} (hα : 0 ≤ α) (o : Fin M) :
    Disjoint (biasedConsensusSet N M α o) (otherBiasedConsensusSet N M α o) := by
  rw [Set.disjoint_left]
  intro u huo huother
  rcases mem_biasedConsensusSet_iff.mp huo with ⟨huS, hu_ne, _, hu_neg⟩
  rcases mem_otherBiasedConsensusSet_iff.mp huother with ⟨p, hpo, hup⟩
  rcases mem_biasedConsensusSet_iff.mp hup with ⟨_, _, _, hp_neg⟩
  rcases mem_biasedStateSpace_iff.mp huS with ⟨c, _, _, hrow⟩
  have hMsub : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  apply hu_ne
  ext a q
  have hrow_nonpos : ∀ r : Fin M, u a r ≤ 0 := fun r ↦ by
    by_cases hro : r = o
    · subst hro; exact hp_neg a r hpo.symm
    · exact hu_neg a r hro
  have hsum_nonneg : 0 ≤ ∑ r : Fin M, u a r := by
    rw [show ∑ r : Fin M, u a r = ∑ r : Fin M, biasedRow α (c a) r from
      Finset.sum_congr rfl fun r _ ↦ hrow a r, sum_biasedRow hM α (c a)]
    positivity
  have hsum_zero : ∑ r : Fin M, u a r = 0 :=
    le_antisymm (Finset.sum_nonpos fun r _ ↦ hrow_nonpos r) hsum_nonneg
  exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ hrow_nonpos r).mp hsum_zero q (mem_univ q)

/-- Canonical ladder matrix in `\mathcal{L}^o` with `u(a, o) = a`. -/
noncomputable def canonLadderMatrix {N M : ℕ} (o : Fin M) : Matrix (Fin N) (Fin M) ℝ :=
  fun a p ↦ if p = o then (a.1 : ℝ) else -(a.1 : ℝ) / ((M : ℝ) - 1)

theorem canonLadderMatrix_mem_ladderSet {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (o : Fin M) :
    canonLadderMatrix (N := N) o ∈ ladderSet N M o := by
  have hMne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  refine mem_ladderSet_iff.mpr ⟨mem_unbiasedStateSpace_iff.mpr ⟨fun a p ↦ ?_, ?_, fun a ↦ ?_⟩,
      ⟨Equiv.refl _, fun a ↦ by simp [canonLadderMatrix]⟩, fun a p hpo ↦ ?_⟩
  · simp only [canonLadderMatrix]
    split_ifs
    · exact ⟨(a.1 : ℤ), 0, by simp⟩
    · exact ⟨0, -(a.1 : ℤ), by push_cast; ring⟩
  · refine (minRowNorm_eq_zero_iff _).mpr ⟨0, fun p ↦ ?_⟩
    simp [canonLadderMatrix]
  · rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o)]
    simp only [canonLadderMatrix, ite_true]
    have hrest : ∑ p ∈ Finset.univ.erase o,
        (if p = o then (a.1 : ℝ) else -(a.1 : ℝ) / ((M : ℝ) - 1)) =
        ∑ _ ∈ Finset.univ.erase o, -(a.1 : ℝ) / ((M : ℝ) - 1) :=
      Finset.sum_congr rfl fun p hp ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    field_simp [hMne]; ring
  · simp [canonLadderMatrix, hpo]

/-- Canonical ladder state in `UnbiasedState N M` supporting opinion `o`. -/
noncomputable def canonLadder {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (o : Fin M) :
    UnbiasedState N M :=
  ⟨canonLadderMatrix o, (mem_ladderSet_iff.mp (canonLadderMatrix_mem_ladderSet hM o)).1⟩

theorem canonLadder_mem_ladderSet {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (o : Fin M) :
    canonLadder (N := N) hM o ∈ unbiasedSet (ladderSet N M o) :=
  canonLadderMatrix_mem_ladderSet hM o

/-- Canonical biased ladder matrix in `\mathcal{L}_\alpha^o` with `u(a, o) = a`. -/
noncomputable def canonBiasedLadderMatrix {N M : ℕ} (α : ℝ) (o : Fin M) :
    Matrix (Fin N) (Fin M) ℝ :=
  fun a p ↦ if p = o then (a.1 : ℝ) else -gammaParam M α * (a.1 : ℝ)

theorem canonBiasedLadderMatrix_mem_biasedLadderSet {N M : ℕ} [NeZero N] (α : ℝ) (o : Fin M) :
    canonBiasedLadderMatrix (N := N) α o ∈ biasedLadderSet N M α o := by
  let c : Fin N → Fin M → ℕ := fun a p ↦ if p = o then a.1 else 0
  have hsum_c : ∀ a : Fin N, ∑ p : Fin M, c a p = a.1 := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o)]
    have hrest : ∑ p ∈ Finset.univ.erase o, c a p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [c, Finset.ne_of_mem_erase hp]
    simp [c, hrest]
  refine mem_biasedLadderSet_iff.mpr ⟨mem_biasedStateSpace_iff.mpr ⟨c, ?_, ⟨0, ?_⟩, fun a p ↦ ?_⟩,
      ⟨Equiv.refl _, fun a ↦ by simp [canonBiasedLadderMatrix]⟩, fun a p hpo ↦ ?_⟩
  · intro a b hab
    dsimp only at hab
    rw [hsum_c a, hsum_c b] at hab
    exact Fin.ext hab
  · simp [hsum_c 0]
  · simp only [canonBiasedLadderMatrix, biasedRow_apply, hsum_c a]
    by_cases hpo : p = o
    · subst hpo; simp [c]; ring
    · simp [c, hpo]
  · simp [canonBiasedLadderMatrix, hpo]

/-- Canonical biased ladder state in `BiasedState N M α` supporting opinion `o`. -/
noncomputable def canonBiasedLadder {N M : ℕ} [NeZero N] (α : ℝ) (o : Fin M) :
    BiasedState N M α :=
  ⟨canonBiasedLadderMatrix α o,
    (mem_biasedLadderSet_iff.mp (canonBiasedLadderMatrix_mem_biasedLadderSet α o)).1⟩

theorem canonBiasedLadder_mem_biasedLadderSet {N M : ℕ} [NeZero N] (α : ℝ) (o : Fin M) :
    canonBiasedLadder (N := N) α o ∈ biasedSet (biasedLadderSet N M α o) :=
  canonBiasedLadderMatrix_mem_biasedLadderSet α o

/-! ### Actor and opinion permutation symmetries -/

/-- Matrix entry permutation induced by actor bijection `eA` and opinion bijection `eO`. -/
def permMatrix {N M : ℕ} (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M)
    (u : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  fun a o ↦ u (eA.symm a) (eO.symm o)

@[simp, grind =]
theorem permMatrix_apply {N M : ℕ} (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M)
    (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) (o : Fin M) :
    permMatrix eA eO u a o = u (eA.symm a) (eO.symm o) := by
  unfold permMatrix; rfl

theorem permMatrix_piOp {N M : ℕ} (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M)
    (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    permMatrix eA eO (piOp a o u) = piOp (eA a) (eO o) (permMatrix eA eO u) := by
  ext b p
  simp only [permMatrix_apply, piOp_apply]
  have h1 : (eA.symm b = a) ↔ (b = eA a) := eA.symm_apply_eq
  have h2 : (eO.symm p = o) ↔ (p = eO o) := eO.symm_apply_eq
  simp only [h1, h2]

theorem permMatrix_biasOp {N M : ℕ} (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M)
    (α : ℝ) (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    permMatrix eA eO (biasOp α a o u) = biasOp α (eA a) (eO o) (permMatrix eA eO u) := by
  ext b p
  simp only [permMatrix_apply, biasOp_apply]
  have h1 : (eA.symm b = a) ↔ (b = eA a) := eA.symm_apply_eq
  have h2 : (eO.symm p = o) ↔ (p = eO o) := eO.symm_apply_eq
  simp only [h1, h2]

theorem permMatrix_rowNorm {N M : ℕ} [NeZero M] (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M)
    (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) :
    rowNorm (permMatrix eA eO u) a = rowNorm u (eA.symm a) := by
  refine le_antisymm (rowNorm_le_iff.mpr fun p ↦ ?_) (rowNorm_le_iff.mpr fun p ↦ ?_)
  · exact abs_le_rowNorm u (eA.symm a) (eO.symm p)
  · simpa [permMatrix_apply] using abs_le_rowNorm (permMatrix eA eO u) a (eO p)

theorem permMatrix_minRowNorm {N M : ℕ} [NeZero N] [NeZero M]
    (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    minRowNorm (permMatrix eA eO u) = minRowNorm u := by
  rw [minRowNorm_def, minRowNorm_def]
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
    (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
  · rw [← show rowNorm (permMatrix eA eO u) (eA a) = rowNorm u a by
      rw [permMatrix_rowNorm, eA.symm_apply_apply]]
    exact Finset.inf'_le (rowNorm (permMatrix eA eO u)) (mem_univ (eA a))
  · rw [permMatrix_rowNorm]
    exact Finset.inf'_le (rowNorm u) (mem_univ (eA.symm a))

theorem permMatrix_mem_unbiasedStateSpace {N M : ℕ} [NeZero N] [NeZero M]
    (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) {u : Matrix (Fin N) (Fin M) ℝ}
    (hu : u ∈ unbiasedStateSpace N M) :
    permMatrix eA eO u ∈ unbiasedStateSpace N M := by
  rcases mem_unbiasedStateSpace_iff.mp hu with ⟨hlattice, hmin, hsum⟩
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun a o ↦ hlattice _ _, ?_, fun a ↦ ?_⟩
  · rw [permMatrix_minRowNorm, hmin]
  · simp_rw [permMatrix_apply]
    rw [eO.symm.sum_comp (fun q ↦ u (eA.symm a) q)]
    exact hsum (eA.symm a)

theorem permMatrix_mem_biasedStateSpace {N M : ℕ}
    (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) {α : ℝ} {u : Matrix (Fin N) (Fin M) ℝ}
    (hu : u ∈ biasedStateSpace N M α) :
    permMatrix eA eO u ∈ biasedStateSpace N M α := by
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, hinj, ⟨a₀, ha₀⟩, hrow⟩
  let c' : Fin N → Fin M → ℕ := fun b p ↦ c (eA.symm b) (eO.symm p)
  have hsum : ∀ b : Fin N, ∑ p : Fin M, c' b p = ∑ q : Fin M, c (eA.symm b) q := fun b ↦
    eO.symm.sum_comp (fun q ↦ c (eA.symm b) q)
  refine mem_biasedStateSpace_iff.mpr ⟨c', fun b₁ b₂ h ↦ ?_, ⟨eA a₀, ?_⟩, fun b p ↦ ?_⟩
  · dsimp only at h
    rw [hsum b₁, hsum b₂] at h
    exact eA.symm.injective (hinj h)
  · simp [hsum (eA a₀), ha₀]
  · simp only [permMatrix_apply, hrow, biasedRow_apply, hsum b]
    rfl

/-- State equivalence on `UnbiasedState N M` induced by actor and opinion permutations. -/
def unbiasedPermEquiv {N M : ℕ} [NeZero N] [NeZero M]
    (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) :
    UnbiasedState N M ≃ UnbiasedState N M where
  toFun u := ⟨permMatrix eA eO u.val, permMatrix_mem_unbiasedStateSpace eA eO u.mem⟩
  invFun u := ⟨permMatrix eA.symm eO.symm u.val,
    permMatrix_mem_unbiasedStateSpace eA.symm eO.symm u.mem⟩
  left_inv u := by ext a o; simp [permMatrix]
  right_inv u := by ext a o; simp [permMatrix]

theorem unbiasedProcess_hittingTime_gt_perm {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) (u : UnbiasedState N M) (o : Fin M) (t : ℝ) :
    markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          (unbiasedPermEquiv eA eO u) (unbiasedSet (otherConsensusSet N M (eO o))) ω} =
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          u (unbiasedSet (otherConsensusSet N M o)) ω} := by
  have hpre : unbiasedPermEquiv eA eO ⁻¹' unbiasedSet (otherConsensusSet N M (eO o)) =
      unbiasedSet (otherConsensusSet N M o) := by
    ext v
    simp only [Set.mem_preimage, mem_unbiasedSet_iff, mem_otherConsensusSet_iff,
      unbiasedPermEquiv, Equiv.coe_fn_mk]
    refine ⟨fun ⟨p, hpe, hv⟩ ↦ ?_, fun ⟨p, hpo, hv⟩ ↦ ?_⟩
    · refine ⟨eO.symm p, fun h ↦ hpe (eO.symm_apply_eq.mp h), ?_⟩
      rcases mem_consensusSet_iff.mp hv with ⟨_, hne, hpos, hneg⟩
      refine mem_consensusSet_iff.mpr ⟨v.mem, fun hv0 ↦ hne ?_, fun a ↦ ?_, fun a q hq ↦ ?_⟩
      · ext a q; simp [permMatrix, hv0]
      · simpa [permMatrix] using hpos (eA a)
      · simpa [permMatrix] using
          hneg (eA a) (eO q) (fun h ↦ hq (eO.eq_symm_apply.mpr h))
    · refine ⟨eO p, fun h ↦ hpo (eO.injective h), ?_⟩
      rcases mem_consensusSet_iff.mp hv with ⟨_, hne, hpos, hneg⟩
      refine mem_consensusSet_iff.mpr ⟨permMatrix_mem_unbiasedStateSpace eA eO v.mem,
        fun hv0 ↦ hne ?_, fun a ↦ ?_, fun a q hq ↦ ?_⟩
      · ext a q
        have h0 := congrArg (fun m ↦ m (eA a) (eO q)) hv0
        simpa [permMatrix] using h0
      · simpa [permMatrix] using hpos (eA.symm a)
      · exact hneg (eA.symm a) (eO.symm q) (fun h ↦ hq (eO.symm_apply_eq.mp h))
  rw [← hpre]
  exact MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_equiv
    (unbiasedProcess N M hM β) (unbiasedProcess N M hM β)
    (unbiasedPermEquiv eA eO) (Equiv.prodCongr eA eO)
    (fun ⟨a, q⟩ v ↦ by
      ext b r
      simp [unbiasedPermEquiv, permMatrix_piOp])
    (fun v ⟨a, q⟩ ↦ by
      simp [unbiasedPermEquiv, permMatrix])
    u (unbiasedSet (otherConsensusSet N M (eO o))) t

/-- State equivalence on `BiasedState N M α` induced by actor and opinion permutations. -/
def biasedPermEquiv {N M : ℕ} (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) (α : ℝ) :
    BiasedState N M α ≃ BiasedState N M α where
  toFun u := ⟨permMatrix eA eO u.val, permMatrix_mem_biasedStateSpace eA eO u.mem⟩
  invFun u := ⟨permMatrix eA.symm eO.symm u.val,
    permMatrix_mem_biasedStateSpace eA.symm eO.symm u.mem⟩
  left_inv u := by ext a o; simp [permMatrix]
  right_inv u := by ext a o; simp [permMatrix]

theorem biasedProcess_hittingTime_gt_perm {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (eA : Fin N ≃ Fin N) (eO : Fin M ≃ Fin M) (u : BiasedState N M α)
    (o : Fin M) (t : ℝ) :
    markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
          (biasedPermEquiv eA eO α u) (biasedSet (otherBiasedConsensusSet N M α (eO o))) ω} =
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
          u (biasedSet (otherBiasedConsensusSet N M α o)) ω} := by
  have hpre : biasedPermEquiv eA eO α ⁻¹'
      biasedSet (otherBiasedConsensusSet N M α (eO o)) =
      biasedSet (otherBiasedConsensusSet N M α o) := by
    ext v
    simp only [Set.mem_preimage, mem_biasedSet_iff, mem_otherBiasedConsensusSet_iff,
      biasedPermEquiv, Equiv.coe_fn_mk]
    refine ⟨fun ⟨p, hpe, hv⟩ ↦ ?_, fun ⟨p, hpo, hv⟩ ↦ ?_⟩
    · refine ⟨eO.symm p, fun h ↦ hpe (eO.symm_apply_eq.mp h), ?_⟩
      rcases mem_biasedConsensusSet_iff.mp hv with ⟨_, hne, hpos, hneg⟩
      refine mem_biasedConsensusSet_iff.mpr ⟨v.mem, fun hv0 ↦ hne ?_, fun a ↦ ?_, fun a q hq ↦ ?_⟩
      · ext a q; simp [permMatrix, hv0]
      · simpa [permMatrix] using hpos (eA a)
      · simpa [permMatrix] using
          hneg (eA a) (eO q) (fun h ↦ hq (eO.eq_symm_apply.mpr h))
    · refine ⟨eO p, fun h ↦ hpo (eO.injective h), ?_⟩
      rcases mem_biasedConsensusSet_iff.mp hv with ⟨_, hne, hpos, hneg⟩
      refine mem_biasedConsensusSet_iff.mpr ⟨permMatrix_mem_biasedStateSpace eA eO v.mem,
        fun hv0 ↦ hne ?_, fun a ↦ ?_, fun a q hq ↦ ?_⟩
      · ext a q
        have h0 := congrArg (fun m ↦ m (eA a) (eO q)) hv0
        simpa [permMatrix] using h0
      · simpa [permMatrix] using hpos (eA.symm a)
      · exact hneg (eA.symm a) (eO.symm q) (fun h ↦ hq (eO.symm_apply_eq.mp h))
  rw [← hpre]
  exact MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_equiv
    (biasedProcess N M hM α β) (biasedProcess N M hM α β)
    (biasedPermEquiv eA eO α) (Equiv.prodCongr eA eO)
    (fun ⟨a, q⟩ v ↦ by
      ext b r
      simp [biasedPermEquiv, permMatrix_biasOp])
    (fun v ⟨a, q⟩ ↦ by
      simp [biasedPermEquiv, permMatrix])
    u (biasedSet (otherBiasedConsensusSet N M α (eO o))) t

theorem unbiasedProcess_ladder_hittingTime_gt_eq {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) {o₁ o₂ : Fin M} {l₁ l₂ : UnbiasedState N M}
    (hl₁ : l₁.val ∈ ladderSet N M o₁) (hl₂ : l₂.val ∈ ladderSet N M o₂) (t : ℝ) :
    markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          l₁ (unbiasedSet (otherConsensusSet N M o₁)) ω} =
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          l₂ (unbiasedSet (otherConsensusSet N M o₂)) ω} := by
  have hcanon : ∀ {o : Fin M} {l : UnbiasedState N M}, l.val ∈ ladderSet N M o →
      markJumpClockMeasure (Fin N × Fin M)
          {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
            l (unbiasedSet (otherConsensusSet N M o)) ω} =
        markJumpClockMeasure (Fin N × Fin M)
          {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
            (canonLadder hM 0) (unbiasedSet (otherConsensusSet N M 0)) ω} := by
    intro o l hl
    rcases mem_ladderSet_iff.mp hl with ⟨_, ⟨f, hf⟩, hother⟩
    let eO : Fin M ≃ Fin M := Equiv.swap o 0
    have hperm_eq : unbiasedPermEquiv f eO l = canonLadder hM 0 := by
      ext a p
      simp only [unbiasedPermEquiv, Equiv.coe_fn_mk, permMatrix_apply, canonLadder,
        canonLadderMatrix]
      by_cases hp0 : p = 0
      · subst hp0
        have heO : eO.symm 0 = o := by simp [eO]
        rw [heO, hf]
        simp
      · have heO : eO.symm p ≠ o := fun h ↦ hp0 (by simpa [eO] using eO.symm_apply_eq.mp h)
        rw [hother _ _ heO, hf]
        simp [hp0]
    have h0 : eO o = 0 := by simp [eO]
    have heq := unbiasedProcess_hittingTime_gt_perm hM β f eO l o t
    rw [hperm_eq, h0] at heq
    exact heq.symm
  exact (hcanon hl₁).trans (hcanon hl₂).symm

theorem biasedProcess_ladder_hittingTime_gt_eq {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) {o₁ o₂ : Fin M} {l₁ l₂ : BiasedState N M α}
    (hl₁ : l₁.val ∈ biasedLadderSet N M α o₁) (hl₂ : l₂.val ∈ biasedLadderSet N M α o₂)
    (t : ℝ) :
    markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
          l₁ (biasedSet (otherBiasedConsensusSet N M α o₁)) ω} =
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
          l₂ (biasedSet (otherBiasedConsensusSet N M α o₂)) ω} := by
  have hcanon : ∀ {o : Fin M} {l : BiasedState N M α}, l.val ∈ biasedLadderSet N M α o →
      markJumpClockMeasure (Fin N × Fin M)
          {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
            l (biasedSet (otherBiasedConsensusSet N M α o)) ω} =
        markJumpClockMeasure (Fin N × Fin M)
          {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
            (canonBiasedLadder α 0) (biasedSet (otherBiasedConsensusSet N M α 0)) ω} := by
    intro o l hl
    rcases mem_biasedLadderSet_iff.mp hl with ⟨_, ⟨f, hf⟩, hother⟩
    let eO : Fin M ≃ Fin M := Equiv.swap o 0
    have hperm_eq : biasedPermEquiv f eO α l = canonBiasedLadder α 0 := by
      ext a p
      simp only [biasedPermEquiv, Equiv.coe_fn_mk, permMatrix_apply, canonBiasedLadder,
        canonBiasedLadderMatrix]
      by_cases hp0 : p = 0
      · subst hp0
        have heO : eO.symm 0 = o := by simp [eO]
        rw [heO, hf]
        simp
      · have heO : eO.symm p ≠ o := fun h ↦ hp0 (by simpa [eO] using eO.symm_apply_eq.mp h)
        rw [hother _ _ heO, hf]
        simp [hp0]
    have h0 : eO o = 0 := by simp [eO]
    have heq := biasedProcess_hittingTime_gt_perm hM α β f eO l o t
    rw [hperm_eq, h0] at heq
    exact heq.symm
  exact (hcanon hl₁).trans (hcanon hl₂).symm

end Papers.arxiv_2607_19651
