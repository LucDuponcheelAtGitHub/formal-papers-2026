module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Timed Automata, Sequential Strategies, and Execution-Time Opacity

This module formalizes the core definitions of Section 2 (`sec:preliminaries`) of
Sarah Dépernet and Engel Lefaucheux, *Execution-Time Opacity in (Controllable) Timed Automata
is Hard* (`arXiv:2610.15478`, EPTCS 454, 2026, pp. 84–100):

- Clock valuations (`Clock → ℝ≥0`), clock constraints (`CompOp`, `AtomicConstraint`,
  `ClockConstraint`), shift and reset operations, and constraint convexity.
- Timed automata with private locations, final locations, and controllable actions
  (`TimedAutomaton`, Definition 1 / `def:TA`), together with their continuous-time semantics
  (`Config`, `DelayStep`, `DiscreteStep`, `Step`, `Run`, Definition 2 / `def:semantics`).
- Sequential strategies (`SequentialStrategy`), implementations (`StrategyImpl`), enabled
  actions (`enabledAt`), and `σ`-compatible runs (`Run.IsCompatible`), plus the exact
  monotone-factorization characterization `isCompatible_iff_exists_monotone`.
- Uncontrolled and controlled weak/full execution-time opacity (`WeaklyETOpaque`,
  `FullyETOpaque`, `WeaklyETOpaqueUnder`, `FullyETOpaqueUnder`, `ExistsWeakStrategy`,
  `ExistsFullStrategy`).
- Concrete syntactic timed automata (`ConcreteTA`) with binary-encoded clock constants and
  unary counts (`encConcreteTA`), well-formedness (`ConcreteTA.WellFormed`), and the four
  decision problems (`WeakETOpacityTA`, `FullETOpacityTA`, `ControlledWeakETOpacity`,
  `ControlledFullETOpacity`).
- Concrete formalization of Examples 1–3 (`figure:example-TA`, `exa:strategy`,
  `exa:strategy-weak`), serving also as a non-degenerate intended-domain witness.
-/

open scoped NNReal BigOperators
open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Clock constraints and valuations -/

/-- Comparison operators `<, ≤, =, ≥, >` allowed in clock constraints. -/
inductive CompOp : Type
  /-- Strict less-than `<`. -/
  | lt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Equality `=`. -/
  | eq
  /-- Greater-than-or-equal `≥`. -/
  | ge
  /-- Strict greater-than `>`. -/
  | gt
  deriving DecidableEq, Repr, Inhabited

/-- Evaluation of a comparison operator on a nonnegative real clock value and a natural constant. -/
@[expose] def CompOp.eval : CompOp → ℝ≥0 → ℕ → Prop
  | .lt, x, d => x < (d : ℝ≥0)
  | .le, x, d => x ≤ (d : ℝ≥0)
  | .eq, x, d => x = (d : ℝ≥0)
  | .ge, x, d => (d : ℝ≥0) ≤ x
  | .gt, x, d => (d : ℝ≥0) < x

/-- Boolean evaluation of a comparison operator at `0`, used for the initial invariant check. -/
@[expose] def CompOp.evalZero : CompOp → ℕ → Bool
  | .lt, d => decide (0 < d)
  | .le, _ => true
  | .eq, d => decide (0 = d)
  | .ge, d => decide (d = 0)
  | .gt, _ => false

theorem CompOp.evalZero_eq_true_iff (op : CompOp) (d : ℕ) :
    op.evalZero d = true ↔ op.eval 0 d := by
  cases op <;> simp [CompOp.evalZero, CompOp.eval, eq_comm]

/-- Encoding of `CompOp` as a finite sum of tags for polynomial-time complexity statements. -/
enc_inductive encCompOp : CompOp where
  | lt
  | le
  | eq
  | ge
  | gt

/-- An atomic clock constraint `clock op bound` with `bound ∈ ℕ`. -/
@[ext]
structure AtomicConstraint (Clock : Type*) where
  /-- The clock being constrained. -/
  clock : Clock
  /-- The comparison operator. -/
  op : CompOp
  /-- The natural-number threshold constant. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- A clock constraint is a finite conjunction of atomic inequalities over `Clock`. -/
abbrev ClockConstraint (Clock : Type*) := List (AtomicConstraint Clock)

/-- The zero clock valuation assigning `0` to every clock. -/
@[expose] def zeroVal {Clock : Type*} : Clock → ℝ≥0 := fun _ ↦ 0

/-- Time-shifted clock valuation `(μ + d)(x) = μ(x) + d`. -/
@[expose] def shiftVal {Clock : Type*} (μ : Clock → ℝ≥0) (d : ℝ≥0) : Clock → ℝ≥0 :=
  fun x ↦ μ x + d

/-- Predicate stating that `μ'` is obtained from `μ` by resetting all clocks in `R`. -/
@[expose] def IsReset {Clock : Type*} (μ μ' : Clock → ℝ≥0) (R : Set Clock) : Prop :=
  (∀ x ∈ R, μ' x = 0) ∧ (∀ x ∉ R, μ' x = μ x)

/-- Computable reset valuation given a `DecidablePred` on `R`. -/
@[expose] def resetVal {Clock : Type*} (μ : Clock → ℝ≥0) (R : Set Clock) [DecidablePred (· ∈ R)] :
    Clock → ℝ≥0 :=
  fun x ↦ if x ∈ R then 0 else μ x

/-- Satisfaction `μ ⊨ C` of a clock constraint `C` by a clock valuation `μ`. -/
@[expose] def satisfies {Clock : Type*} (μ : Clock → ℝ≥0) (C : ClockConstraint Clock) : Prop :=
  ∀ a ∈ C, a.op.eval (μ a.clock) a.bound

@[simp]
theorem satisfies_nil {Clock : Type*} (μ : Clock → ℝ≥0) :
    satisfies μ ([] : ClockConstraint Clock) :=
  fun _ h ↦ False.elim (List.not_mem_nil h)

theorem satisfies_append {Clock : Type*} (μ : Clock → ℝ≥0) (C₁ C₂ : ClockConstraint Clock) :
    satisfies μ (C₁ ++ C₂) ↔ satisfies μ C₁ ∧ satisfies μ C₂ := by
  simp only [satisfies, List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha ↦ ha.elim (h₁ a) (h₂ a)⟩

@[simp]
theorem shiftVal_zero {Clock : Type*} (μ : Clock → ℝ≥0) : shiftVal μ 0 = μ := by
  funext x
  simp [shiftVal]

theorem shiftVal_add {Clock : Type*} (μ : Clock → ℝ≥0) (d₁ d₂ : ℝ≥0) :
    shiftVal (shiftVal μ d₁) d₂ = shiftVal μ (d₁ + d₂) := by
  funext x
  simp [shiftVal, add_assoc]

theorem isReset_resetVal {Clock : Type*} (μ : Clock → ℝ≥0) (R : Set Clock)
    [DecidablePred (· ∈ R)] : IsReset μ (resetVal μ R) R :=
  ⟨fun x hx ↦ by simp [resetVal, hx], fun x hx ↦ by simp [resetVal, hx]⟩

theorem IsReset.eq_resetVal {Clock : Type*} {μ μ' : Clock → ℝ≥0} {R : Set Clock}
    [DecidablePred (· ∈ R)] (h : IsReset μ μ' R) : μ' = resetVal μ R := by
  funext x
  by_cases hx : x ∈ R
  · simp [resetVal, hx, h.1 x hx]
  · simp [resetVal, hx, h.2 x hx]

/-- Convexity of atomic clock constraints along nonnegative time shifts. -/
theorem CompOp.eval_shift_of_le {op : CompOp} {v d d' : ℝ≥0} {b : ℕ}
    (h0 : op.eval v b) (hd : op.eval (v + d) b) (h' : d' ≤ d) :
    op.eval (v + d') b := by
  cases op with
  | lt =>
    exact lt_of_le_of_lt (add_le_add le_rfl h') hd
  | le =>
    exact le_trans (add_le_add le_rfl h') hd
  | eq =>
    have hv : v = (b : ℝ≥0) := h0
    have hvd : v + d = (b : ℝ≥0) := hd
    have hd0 : d = 0 := by
      have : v + d = v + 0 := by rw [add_zero, hvd, hv]
      exact add_left_cancel this
    have hd'0 : d' = 0 := le_antisymm (h'.trans hd0.le) zero_le
    simp only [CompOp.eval, hv, hd'0, add_zero]
  | ge =>
    exact le_trans h0 le_self_add
  | gt =>
    exact lt_of_lt_of_le h0 le_self_add

/-- Convexity of clock constraints: staying in `C` across `[0, d]` is equivalent to satisfying
`C` at both endpoints `0` and `d`. -/
theorem satisfies_shift_forall_iff {Clock : Type*} {μ : Clock → ℝ≥0} {d : ℝ≥0}
    {C : ClockConstraint Clock} :
    (∀ d' ≤ d, satisfies (shiftVal μ d') C) ↔ satisfies μ C ∧ satisfies (shiftVal μ d) C := by
  constructor
  · intro h
    refine ⟨?_, h d le_rfl⟩
    simpa [shiftVal_zero] using h 0 zero_le
  · rintro ⟨h0, hd⟩ d' hd' a ha
    exact CompOp.eval_shift_of_le (h0 a ha) (hd a ha) hd'

/-! ### Timed automata and continuous-time semantics (Definitions 1–2) -/

/-- An edge `(loc, guard, action, reset, loc')` of a timed automaton (Definition 1).
`action = none` represents the uncontrollable label `u`, and `action = some a` represents a
controllable action `a ∈ Σ_c`. -/
@[ext]
structure Edge (Act Loc Clock : Type*) where
  /-- Source location. -/
  src : Loc
  /-- Clock guard enabling the edge. -/
  guard : ClockConstraint Clock
  /-- Action label: `none` for uncontrollable `u`, `some a` for controllable `a`. -/
  action : Option Act
  /-- Set of clocks reset upon taking this edge. -/
  reset : Set Clock
  /-- Target location. -/
  dst : Loc

/-- A timed automaton `A = (Σ_c, L, ℓ_0, L_priv, L_f, X, I, E)` with private locations, final
locations, and controllable actions (Definition 1 / `def:TA`). -/
structure TimedAutomaton (Act Loc Clock : Type*) where
  /-- Initial location `ℓ_0`. -/
  init : Loc
  /-- Set of private locations `L_priv`. -/
  priv : Set Loc
  /-- Set of final locations `L_f`. -/
  final : Set Loc
  /-- Location invariant assignment `I`. -/
  invariant : Loc → ClockConstraint Clock
  /-- Initial valuation satisfies the initial location invariant (`0 ⊨ I(ℓ_0)`). -/
  init_inv : satisfies zeroVal (invariant init)
  /-- Set of edges `E`. -/
  edges : Set (Edge Act Loc Clock)

/-- A configuration `(ℓ, μ)` of a timed automaton `A` satisfying `μ ⊨ I(ℓ)` (Definition 2). -/
@[ext]
structure Config {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) where
  /-- Current location. -/
  loc : Loc
  /-- Current clock valuation. -/
  val : Clock → ℝ≥0
  /-- Location invariant holds at `val`. -/
  inv : satisfies val (A.invariant loc)

/-- The initial configuration `(ℓ_0, 0)` of a timed automaton `A`. -/
@[expose] def TimedAutomaton.initConfig {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    Config A :=
  ⟨A.init, zeroVal, A.init_inv⟩

/-- A continuous delay transition `(ℓ, μ) →^d (ℓ, μ + d)` (Definition 2, item 2b). -/
@[expose] def DelayStep {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (c : Config A) (d : ℝ≥0) (c' : Config A) : Prop :=
  c'.loc = c.loc ∧ c'.val = shiftVal c.val d ∧
    ∀ d' ≤ d, satisfies (shiftVal c.val d') (A.invariant c.loc)

/-- A discrete edge transition `(ℓ, μ) →^e (ℓ', μ')` (Definition 2, item 2a). -/
@[expose] def DiscreteStep {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (c : Config A) (e : Edge Act Loc Clock) (c' : Config A) : Prop :=
  e ∈ A.edges ∧ e.src = c.loc ∧ e.dst = c'.loc ∧
    satisfies c.val e.guard ∧ IsReset c.val c'.val e.reset

/-- Combined delay-and-discrete step `(ℓ, μ) →^{(d, e)} (ℓ', μ')`. -/
@[expose] def Step {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (c : Config A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A) : Prop :=
  ∃ c'' : Config A, DelayStep A c d c'' ∧ DiscreteStep A c'' e c'

/-- Convexity characterization of `DelayStep`: checking the invariant at `c'.val` suffices. -/
theorem delayStep_iff {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    {c c' : Config A} {d : ℝ≥0} :
    DelayStep A c d c' ↔ c'.loc = c.loc ∧ c'.val = shiftVal c.val d := by
  constructor
  · exact fun h ↦ ⟨h.1, h.2.1⟩
  · rintro ⟨hloc, hval⟩
    refine ⟨hloc, hval, ?_⟩
    rw [satisfies_shift_forall_iff]
    refine ⟨c.inv, ?_⟩
    rw [← hval, ← hloc]
    exact c'.inv

/-- A finite run of `A` starting from `(ℓ_0, 0)` and ending upon first reaching `L_f`
(Section 2.1, `ET-opacity.tex:1040-1046`). -/
structure Run {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) where
  /-- Number of combined delay-edge steps in the run. -/
  len : ℕ
  /-- Sequence of `len + 1` configurations. -/
  configs : Fin (len + 1) → Config A
  /-- Delay elapsed in each step. -/
  delays : Fin len → ℝ≥0
  /-- Edge taken in each step. -/
  edges : Fin len → Edge Act Loc Clock
  /-- The run starts at the initial configuration `(ℓ_0, 0)`. -/
  init_eq : configs 0 = A.initConfig
  /-- The final configuration lies in `L_f`. -/
  final_last : (configs (Fin.last len)).loc ∈ A.final
  /-- No strict prefix configuration lies in `L_f`. -/
  nonfinal_init : ∀ i : Fin len, (configs i.castSucc).loc ∉ A.final
  /-- Consecutive configurations are connected by combined delay-edge steps. -/
  steps : ∀ i : Fin len, Step A (configs i.castSucc) (delays i) (edges i) (configs i.succ)

/-- Total execution time (duration) `dur(ρ)` of a run `ρ`: the sum of all delays. -/
@[expose] def Run.duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : ℝ≥0 :=
  ∑ i : Fin ρ.len, ρ.delays i

/-- A run is private if it visits at least one location in `L_priv`. -/
@[expose] def Run.isPrivate {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : Prop :=
  ∃ i : Fin (ρ.len + 1), (ρ.configs i).loc ∈ A.priv

/-- Global timestamp `∑_{k ≤ i} d_k` at which the `i`-th edge of `ρ` fires. -/
@[expose] def Run.transitionTime {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (i : Fin ρ.len) : ℝ≥0 :=
  ∑ k : Fin ρ.len, if k.val ≤ i.val then ρ.delays k else 0

theorem Run.transitionTime_mono {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) {i j : Fin ρ.len} (hij : i ≤ j) :
    ρ.transitionTime i ≤ ρ.transitionTime j := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hki : k.val ≤ i.val
  · have hkj : k.val ≤ j.val := le_trans hki hij
    simp [hki, hkj]
  · simp [hki]

theorem Run.transitionTime_le_duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (i : Fin ρ.len) : ρ.transitionTime i ≤ ρ.duration := by
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> simp

/-- Set `D_priv(A)` of durations of private runs of `A`. -/
@[expose] def privDurations {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) : Set ℝ≥0 :=
  { d | ∃ ρ : Run A, ρ.isPrivate ∧ ρ.duration = d }

/-- Set `D_pub(A)` of durations of public runs of `A`. -/
@[expose] def pubDurations {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) : Set ℝ≥0 :=
  { d | ∃ ρ : Run A, ¬ ρ.isPrivate ∧ ρ.duration = d }

/-- Uncontrolled weak ET-opacity: `D_priv(A) ⊆ D_pub(A)`. -/
@[expose] def WeaklyETOpaque {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) : Prop :=
  privDurations A ⊆ pubDurations A

/-- Uncontrolled full ET-opacity: `D_priv(A) = D_pub(A)`. -/
@[expose] def FullyETOpaque {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) : Prop :=
  privDurations A = pubDurations A

/-! ### Sequential strategies and controlled ET-opacity (Sections 2.2–2.3) -/

/-- A sequential strategy `σ` (Section 2.2, `ET-opacity.tex:1068-1081`): assigns a single set of
controllable actions to each singleton `{n}` and a nonempty finite sequence of sets of
controllable actions to each open unit interval `(n, n + 1)`. -/
structure SequentialStrategy (Act : Type*) where
  /-- Controllable actions enabled at integer time `{n}`. -/
  atNat : ℕ → Set Act
  /-- Nonempty sequence of controllable action sets enabled on `(n, n + 1)`. -/
  atOpen : ℕ → List (Set Act)
  /-- Each open-interval sequence has length `K_n ≥ 1`. -/
  atOpen_nonempty : ∀ n, atOpen n ≠ []

/-- An implementation `ν` of a sequential strategy `σ` (`ET-opacity.tex:1085-1096`), assigning
strictly increasing switching timestamps `n < t_1 < ... < t_{K_n} = n + 1` in each `(n, n + 1)`. -/
structure StrategyImpl {Act : Type*} (σ : SequentialStrategy Act) where
  /-- Switching timestamps `t_k` for each unit interval `(n, n + 1)`. -/
  times : ∀ n, Fin (σ.atOpen n).length → ℝ≥0
  /-- Timestamps are strictly increasing within each unit interval. -/
  strictMono : ∀ n, StrictMono (times n)
  /-- All timestamps lie strictly above `n`. -/
  gt_nat : ∀ n (k : Fin (σ.atOpen n).length), (n : ℝ≥0) < times n k
  /-- The final timestamp in `(n, n + 1)` equals `n + 1`. -/
  last_eq : ∀ n,
    times n ⟨(σ.atOpen n).length - 1,
      Nat.sub_lt (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) Nat.zero_lt_one⟩ =
    ((n + 1 : ℕ) : ℝ≥0)

/-- The control label `a ∈ Σ_c ∪ {u}` is enabled by implementation `ν` at time `t`
(`ET-opacity.tex:1093-1096`). Uncontrollable action `none` (`u`) is always enabled. -/
@[expose] def enabledAt {Act : Type*} {σ : SequentialStrategy Act}
    (ν : StrategyImpl σ) (t : ℝ≥0) : Option Act → Prop
  | none => True
  | some act =>
    (∀ n : ℕ, t = (n : ℝ≥0) → act ∈ σ.atNat n) ∧
    (∀ n : ℕ, (n : ℝ≥0) < t → t < ((n + 1 : ℕ) : ℝ≥0) →
      ∃ k : Fin (σ.atOpen n).length,
        t ≤ ν.times n k ∧ (∀ j : Fin (σ.atOpen n).length, j < k → ν.times n j < t) ∧
        act ∈ (σ.atOpen n)[k])

theorem enabledAt_nat {Act : Type*} {σ : SequentialStrategy Act}
    (ν : StrategyImpl σ) (n : ℕ) (act : Act) :
    enabledAt ν (n : ℝ≥0) (some act) ↔ act ∈ σ.atNat n := by
  constructor
  · intro h
    exact h.1 n rfl
  · intro h
    refine ⟨fun m hm ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
    · have : n = m := by exact_mod_cast hm
      subst this; exact h
    · exfalso
      have h1 : m < n := by exact_mod_cast hm1
      have h2 : n < m + 1 := by exact_mod_cast hm2
      omega

theorem enabledAt_open {Act : Type*} {σ : SequentialStrategy Act}
    (ν : StrategyImpl σ) {n : ℕ} {t : ℝ≥0}
    (h1 : (n : ℝ≥0) < t) (h2 : t < ((n + 1 : ℕ) : ℝ≥0)) (act : Act) :
    enabledAt ν t (some act) ↔
      ∃ k : Fin (σ.atOpen n).length,
        t ≤ ν.times n k ∧ (∀ j : Fin (σ.atOpen n).length, j < k → ν.times n j < t) ∧
        act ∈ (σ.atOpen n)[k] := by
  constructor
  · intro h
    exact h.2 n h1 h2
  · intro h
    refine ⟨fun m hm ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
    · exfalso
      rw [hm] at h1 h2
      have h1' : n < m := by exact_mod_cast h1
      have h2' : m < n + 1 := by exact_mod_cast h2
      omega
    · have hmn : m = n := by
        have hlt1 : (m : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := lt_trans hm1 h2
        have hlt2 : (n : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) := lt_trans h1 hm2
        have hlt1' : m < n + 1 := by exact_mod_cast hlt1
        have hlt2' : n < m + 1 := by exact_mod_cast hlt2
        omega
      subst hmn
      exact h

/-- A run `ρ` is `σ`-compatible if there exists an implementation `ν` of `σ` enabling every
transition of `ρ` at its firing time (`ET-opacity.tex:1105-1111`). -/
@[expose] def Run.IsCompatible {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (σ : SequentialStrategy Act) (ρ : Run A) : Prop :=
  ∃ ν : StrategyImpl σ, ∀ i : Fin ρ.len, enabledAt ν (ρ.transitionTime i) (ρ.edges i).action

/-- Every sequential strategy admits a canonical uniform implementation dividing `(n, n + 1)`
into equal sub-intervals. -/
noncomputable def SequentialStrategy.canonicalImpl {Act : Type*}
    (σ : SequentialStrategy Act) : StrategyImpl σ where
  times n k := (n : ℝ≥0) + ((k.val + 1 : ℕ) : ℝ≥0) / ((σ.atOpen n).length : ℝ≥0)
  strictMono n := by
    intro a b hab
    have hlen : (0 : ℝ≥0) < ((σ.atOpen n).length : ℝ≥0) := by
      exact_mod_cast List.length_pos_of_ne_nil (σ.atOpen_nonempty n)
    have hnum : ((a.val + 1 : ℕ) : ℝ≥0) < ((b.val + 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.add_lt_add_right hab 1
    exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right hnum hlen)
  gt_nat n k := by
    have hlen : (0 : ℝ≥0) < ((σ.atOpen n).length : ℝ≥0) := by
      exact_mod_cast List.length_pos_of_ne_nil (σ.atOpen_nonempty n)
    have hpos : (0 : ℝ≥0) < ((k.val + 1 : ℕ) : ℝ≥0) / ((σ.atOpen n).length : ℝ≥0) :=
      div_pos (by exact_mod_cast Nat.succ_pos k.val) hlen
    exact lt_add_of_pos_right (n : ℝ≥0) hpos
  last_eq n := by
    have hpos : 0 < (σ.atOpen n).length := List.length_pos_of_ne_nil (σ.atOpen_nonempty n)
    have hsub : (σ.atOpen n).length - 1 + 1 = (σ.atOpen n).length := Nat.sub_add_cancel hpos
    have hne : ((σ.atOpen n).length : ℝ≥0) ≠ 0 := by exact_mod_cast hpos.ne'
    simp [hsub, div_self hne]

private noncomputable def buildMidpoints (lo hi : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => (lo 0 + hi 0) / 2
  | j + 1 => (max (buildMidpoints lo hi j) (lo (j + 1)) + hi (j + 1)) / 2

private theorem lt_midpoint {a b : ℝ≥0} (h : a < b) : a < (a + b) / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  have h2 : a * 2 = a + a := by ring
  rw [h2]
  exact add_lt_add_of_le_of_lt le_rfl h

private theorem midpoint_lt {a b : ℝ≥0} (h : a < b) : (a + b) / 2 < b := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  have h2 : b * 2 = b + b := by ring
  rw [h2]
  exact add_lt_add_of_lt_of_le h le_rfl

/-- Auxiliary lemma: given a finite family of points in `(n, n + 1)` with monotone indices into
`Fin K` (`K ≥ 1`), there exist strictly increasing timestamps `n < t_0 < ... < t_{K-1} = n + 1`
such that each point falls in the sub-interval of its assigned index. -/
private theorem exists_impl_times_for_interval {m K : ℕ} (hK : 0 < K) (n : ℕ)
    (T : Fin m → ℝ≥0) (idx : Fin m → Fin K)
    (hT_mem : ∀ i : Fin m, (n : ℝ≥0) < T i ∧ T i < ((n + 1 : ℕ) : ℝ≥0))
    (hidx_mono : ∀ i j : Fin m, T i ≤ T j → idx i ≤ idx j) :
    ∃ ts : Fin K → ℝ≥0, StrictMono ts ∧ (∀ k, (n : ℝ≥0) < ts k) ∧
      ts ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ = ((n + 1 : ℕ) : ℝ≥0) ∧
      ∀ i : Fin m, T i ≤ ts (idx i) ∧ ∀ j : Fin K, j < idx i → ts j < T i := by
  classical
  let loSet (k : ℕ) : Finset ℝ≥0 :=
    Finset.univ.filter (fun i : Fin m ↦ (idx i).val ≤ k) |>.image T
  let hiSet (k : ℕ) : Finset ℝ≥0 :=
    Finset.univ.filter (fun i : Fin m ↦ k < (idx i).val) |>.image T
  let lo (k : ℕ) : ℝ≥0 := (insert (n : ℝ≥0) (loSet k)).max' (Finset.insert_nonempty _ _)
  let hi (k : ℕ) : ℝ≥0 := (insert ((n + 1 : ℕ) : ℝ≥0) (hiSet k)).min' (Finset.insert_nonempty _ _)
  have hlo_lt_hi : ∀ k, lo k < hi k := by
    intro k
    have hlo_mem : lo k ∈ insert (n : ℝ≥0) (loSet k) := Finset.max'_mem _ _
    have hhi_mem : hi k ∈ insert ((n + 1 : ℕ) : ℝ≥0) (hiSet k) := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hlo_mem with hlo_eq | hlo_in <;>
    rcases Finset.mem_insert.mp hhi_mem with hhi_eq | hhi_in
    · rw [hlo_eq, hhi_eq]; exact_mod_cast Nat.lt_succ_self n
    · rcases Finset.mem_image.mp hhi_in with ⟨j, _, hj_eq⟩
      rw [hlo_eq, ← hj_eq]
      exact (hT_mem j).1
    · rcases Finset.mem_image.mp hlo_in with ⟨i, _, hi_eq⟩
      rw [hhi_eq, ← hi_eq]
      exact (hT_mem i).2
    · rcases Finset.mem_image.mp hlo_in with ⟨i, hi', hi_eq⟩
      rcases Finset.mem_image.mp hhi_in with ⟨j, hj', hj_eq⟩
      have hi'' : (idx i).val ≤ k := (Finset.mem_filter.mp hi').2
      have hj'' : k < (idx j).val := (Finset.mem_filter.mp hj').2
      rw [← hi_eq, ← hj_eq]
      by_contra hge
      push Not at hge
      have hle : (idx j).val ≤ (idx i).val := hidx_mono j i hge
      omega
  have hhi_mono : ∀ k₁ k₂, k₁ ≤ k₂ → hi k₁ ≤ hi k₂ := by
    intro k₁ k₂ hle
    apply Finset.le_min'
    intro x hx
    apply Finset.min'_le
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_image.mp hx' with ⟨i, hi', rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_lt hle (Finset.mem_filter.mp hi').2⟩, rfl⟩
  have hlo_ge_n : ∀ k, (n : ℝ≥0) ≤ lo k := fun k ↦
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hhi_le_succ : ∀ k, hi k ≤ ((n + 1 : ℕ) : ℝ≥0) := fun k ↦
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hT_le_lo : ∀ (i : Fin m) (k : ℕ), (idx i).val ≤ k → T i ≤ lo k := fun i k hik ↦
    Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩, rfl⟩))
  have hhi_le_T : ∀ (i : Fin m) (k : ℕ), k < (idx i).val → hi k ≤ T i := fun i k hik ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩, rfl⟩))
  have hbuild_bounds : ∀ k, lo k < buildMidpoints lo hi k ∧ buildMidpoints lo hi k < hi k := by
    intro k
    induction k with
    | zero =>
      exact ⟨lt_midpoint (hlo_lt_hi 0), midpoint_lt (hlo_lt_hi 0)⟩
    | succ j ih =>
      have hmax_lt : max (buildMidpoints lo hi j) (lo (j + 1)) < hi (j + 1) :=
        max_lt (lt_of_lt_of_le ih.2 (hhi_mono j (j + 1) (Nat.le_succ j))) (hlo_lt_hi (j + 1))
      exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_midpoint hmax_lt), midpoint_lt hmax_lt⟩
  have hbuild_strictMono : StrictMono (buildMidpoints lo hi) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have hmax_lt : max (buildMidpoints lo hi j) (lo (j + 1)) < hi (j + 1) :=
      max_lt (lt_of_lt_of_le (hbuild_bounds j).2 (hhi_mono j (j + 1) (Nat.le_succ j)))
        (hlo_lt_hi (j + 1))
    exact lt_of_le_of_lt (le_max_left _ _) (lt_midpoint hmax_lt)
  let ts : Fin K → ℝ≥0 := fun k ↦
    if k.val = K - 1 then ((n + 1 : ℕ) : ℝ≥0) else buildMidpoints lo hi k.val
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [ts]
    split_ifs with ha hb hb
    · omega
    · omega
    · exact lt_of_lt_of_le (hbuild_bounds a.val).2 (hhi_le_succ a.val)
    · exact hbuild_strictMono hab
  · intro k
    dsimp only [ts]
    split_ifs with hk
    · exact_mod_cast Nat.lt_succ_self n
    · exact lt_of_le_of_lt (hlo_ge_n k.val) (hbuild_bounds k.val).1
  · simp [ts]
  · intro i
    constructor
    · dsimp only [ts]
      split_ifs with hk
      · exact (hT_mem i).2.le
      · exact le_trans (hT_le_lo i (idx i).val le_rfl) (hbuild_bounds (idx i).val).1.le
    · intro j hj
      have hj_ne : j.val ≠ K - 1 := by omega
      dsimp only [ts]
      rw [ite_eq_right hj_ne]
      exact lt_of_lt_of_le (hbuild_bounds j.val).2 (hhi_le_T i j.val hj)

/-- Exact characterization of `σ`-compatibility without quantifying over real-valued timestamps:
a run is `σ`-compatible iff every integer-time transition is allowed by `σ.atNat` and on each open
unit interval `(n, n + 1)` the transitions map monotonically (factoring through timestamps) into
`σ.atOpen n`. -/
theorem Run.isCompatible_iff_exists_monotone {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (σ : SequentialStrategy Act) (ρ : Run A) :
    ρ.IsCompatible σ ↔
      (∀ (i : Fin ρ.len) (act : Act) (n : ℕ),
        (ρ.edges i).action = some act → ρ.transitionTime i = (n : ℝ≥0) → act ∈ σ.atNat n) ∧
      (∀ n : ℕ, ∃ idx : {i : Fin ρ.len // (n : ℝ≥0) < ρ.transitionTime i ∧
            ρ.transitionTime i < ((n + 1 : ℕ) : ℝ≥0)} → Fin (σ.atOpen n).length,
        (∀ a b, ρ.transitionTime a.1 ≤ ρ.transitionTime b.1 → idx a ≤ idx b) ∧
        (∀ a (act : Act), (ρ.edges a.1).action = some act → act ∈ (σ.atOpen n)[idx a])) := by
  classical
  constructor
  · rintro ⟨ν, hν⟩
    constructor
    · intro i act n hact ht
      have hi := hν i
      rw [hact, ht, enabledAt_nat] at hi
      exact hi
    · intro n
      let S := {i : Fin ρ.len // (n : ℝ≥0) < ρ.transitionTime i ∧
          ρ.transitionTime i < ((n + 1 : ℕ) : ℝ≥0)}
      have hex : ∀ a : S, ∃ k : Fin (σ.atOpen n).length,
          ρ.transitionTime a.1 ≤ ν.times n k ∧
          (∀ j : Fin (σ.atOpen n).length, j < k → ν.times n j < ρ.transitionTime a.1) := by
        intro a
        have hne : ∃ k : Fin (σ.atOpen n).length, ρ.transitionTime a.1 ≤ ν.times n k := by
          refine ⟨⟨(σ.atOpen n).length - 1,
            Nat.sub_lt (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) Nat.zero_lt_one⟩, ?_⟩
          rw [ν.last_eq n]
          exact a.2.2.le
        let P : ℕ → Prop := fun m ↦ ∃ hm : m < (σ.atOpen n).length,
          ρ.transitionTime a.1 ≤ ν.times n ⟨m, hm⟩
        have hP : ∃ m, P m := by
          rcases hne with ⟨k, hk⟩
          exact ⟨k.val, k.isLt, hk⟩
        let m₀ := Nat.find hP
        obtain ⟨hm₀, hle⟩ := Nat.find_spec hP
        refine ⟨⟨m₀, hm₀⟩, hle, fun j hj ↦ ?_⟩
        by_contra hnot
        push Not at hnot
        exact Nat.find_min hP hj ⟨j.isLt, hnot⟩
      let idx : S → Fin (σ.atOpen n).length := fun a ↦ (hex a).choose
      have hidx_spec : ∀ a : S, ρ.transitionTime a.1 ≤ ν.times n (idx a) ∧
          (∀ j : Fin (σ.atOpen n).length, j < idx a → ν.times n j < ρ.transitionTime a.1) :=
        fun a ↦ (hex a).choose_spec
      refine ⟨idx, ?_, ?_⟩
      · intro a b hab
        by_contra hlt
        push Not at hlt
        have h1 : ν.times n (idx b) < ρ.transitionTime a.1 := (hidx_spec a).2 (idx b) hlt
        have h2 : ρ.transitionTime b.1 ≤ ν.times n (idx b) := (hidx_spec b).1
        exact not_lt_of_ge (le_trans hab h2) h1
      · intro a act hact
        have hi := hν a.1
        rw [hact, enabledAt_open ν a.2.1 a.2.2] at hi
        rcases hi with ⟨k, hk1, hk2, hmem⟩
        have heq : k = idx a := by
          apply le_antisymm
          · by_contra hlt
            push Not at hlt
            exact not_lt_of_ge (hidx_spec a).1 (hk2 (idx a) hlt)
          · by_contra hlt
            push Not at hlt
            exact not_lt_of_ge hk1 ((hidx_spec a).2 k hlt)
        subst heq
        exact hmem
  · rintro ⟨hnat, hopen⟩
    have hts : ∀ n : ℕ, ∃ ts : Fin (σ.atOpen n).length → ℝ≥0,
        StrictMono ts ∧ (∀ k, (n : ℝ≥0) < ts k) ∧
        ts ⟨(σ.atOpen n).length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) Nat.zero_lt_one⟩ =
          ((n + 1 : ℕ) : ℝ≥0) ∧
        ∀ (i : Fin ρ.len) (h1 : (n : ℝ≥0) < ρ.transitionTime i)
          (h2 : ρ.transitionTime i < ((n + 1 : ℕ) : ℝ≥0)) (act : Act),
          (ρ.edges i).action = some act →
          ∃ k : Fin (σ.atOpen n).length,
            ρ.transitionTime i ≤ ts k ∧ (∀ j, j < k → ts j < ρ.transitionTime i) ∧
            act ∈ (σ.atOpen n)[k] := by
      intro n
      obtain ⟨idx, hmono, hact⟩ := hopen n
      let S := {i : Fin ρ.len // (n : ℝ≥0) < ρ.transitionTime i ∧
          ρ.transitionTime i < ((n + 1 : ℕ) : ℝ≥0)}
      let e := Fintype.equivFin S
      obtain ⟨ts, hsm, hgt, hlast, hpos⟩ :=
        exists_impl_times_for_interval (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) n
          (fun j : Fin (Fintype.card S) ↦ ρ.transitionTime (e.symm j).1)
          (fun j : Fin (Fintype.card S) ↦ idx (e.symm j))
          (fun j ↦ (e.symm j).2)
          (fun j₁ j₂ hle ↦ hmono (e.symm j₁) (e.symm j₂) hle)
      refine ⟨ts, hsm, hgt, hlast, fun i h1 h2 act hact' ↦ ?_⟩
      let a : S := ⟨i, h1, h2⟩
      have hpa := hpos (e a)
      simp only [Equiv.symm_apply_apply] at hpa
      exact ⟨idx a, hpa.1, hpa.2, hact a act hact'⟩
    refine ⟨{
      times := fun n ↦ (hts n).choose
      strictMono := fun n ↦ (hts n).choose_spec.1
      gt_nat := fun n ↦ (hts n).choose_spec.2.1
      last_eq := fun n ↦ (hts n).choose_spec.2.2.1
    }, ?_⟩
    intro i
    cases hact : (ρ.edges i).action with
    | none => trivial
    | some act =>
      exact ⟨fun n hn ↦ hnat i act n hact hn,
        fun n h1 h2 ↦ (hts n).choose_spec.2.2.2 i h1 h2 act hact⟩

/-- Set `D_priv^σ(A)` of durations of `σ`-compatible private runs of `A`. -/
@[expose] def privDurationsUnder {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) : Set ℝ≥0 :=
  { d | ∃ ρ : Run A, ρ.IsCompatible σ ∧ ρ.isPrivate ∧ ρ.duration = d }

/-- Set `D_pub^σ(A)` of durations of `σ`-compatible public runs of `A`. -/
@[expose] def pubDurationsUnder {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) : Set ℝ≥0 :=
  { d | ∃ ρ : Run A, ρ.IsCompatible σ ∧ ¬ ρ.isPrivate ∧ ρ.duration = d }

/-- Controlled weak ET-opacity under `σ`: `D_priv^σ(A) ⊆ D_pub^σ(A)`. -/
@[expose] def WeaklyETOpaqueUnder {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) : Prop :=
  privDurationsUnder A σ ⊆ pubDurationsUnder A σ

/-- Controlled full ET-opacity under `σ`: `D_priv^σ(A) = D_pub^σ(A)`. -/
@[expose] def FullyETOpaqueUnder {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) : Prop :=
  privDurationsUnder A σ = pubDurationsUnder A σ

/-- Existence of a sequential strategy making `A` weakly ET-opaque. -/
@[expose] def ExistsWeakStrategy {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    Prop :=
  ∃ σ : SequentialStrategy Act, WeaklyETOpaqueUnder A σ

/-- Existence of a sequential strategy making `A` fully ET-opaque. -/
@[expose] def ExistsFullStrategy {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    Prop :=
  ∃ σ : SequentialStrategy Act, FullyETOpaqueUnder A σ

/-- When there are no controllable actions (`Act = Empty`), every run is compatible with the unique
sequential strategy, so controlled and uncontrolled ET-opacity coincide. -/
theorem existsWeakStrategy_iff_weaklyETOpaque_of_isEmpty {Act Loc Clock : Type*} [IsEmpty Act]
    (A : TimedAutomaton Act Loc Clock) :
    ExistsWeakStrategy A ↔ WeaklyETOpaque A := by
  let σ₀ : SequentialStrategy Act :=
    { atNat := fun _ ↦ ∅
      atOpen := fun _ ↦ [∅]
      atOpen_nonempty := fun _ ↦ by simp }
  have hcomp : ∀ (σ : SequentialStrategy Act) (ρ : Run A), ρ.IsCompatible σ := by
    intro σ ρ
    refine ⟨σ.canonicalImpl, fun i ↦ ?_⟩
    cases h : (ρ.edges i).action with
    | none => trivial
    | some a => exact isEmptyElim a
  have hpriv : ∀ σ, privDurationsUnder A σ = privDurations A := fun σ ↦ by
    ext d; simp [privDurationsUnder, privDurations, hcomp σ]
  have hpub : ∀ σ, pubDurationsUnder A σ = pubDurations A := fun σ ↦ by
    ext d; simp [pubDurationsUnder, pubDurations, hcomp σ]
  exact ⟨fun ⟨σ, h⟩ ↦ by simpa [WeaklyETOpaqueUnder, WeaklyETOpaque, hpriv σ, hpub σ] using h,
    fun h ↦ ⟨σ₀, by simpa [WeaklyETOpaqueUnder, WeaklyETOpaque, hpriv σ₀, hpub σ₀] using h⟩⟩

/-! ### Concrete syntactic timed automata and binary-constant encoding -/

/-- A concrete atomic clock constraint with `clock : ℕ` (unary) and `bound : ℕ` (binary). -/
@[ext]
structure ConcreteAtom where
  /-- Clock index (encoded in unary). -/
  clock : ℕ
  /-- Comparison operator. -/
  op : CompOp
  /-- Threshold constant (encoded in binary, as standard for timed automata). -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ConcreteAtom` with unary clock index and binary threshold constant. -/
enc_structure encConcreteAtom : ConcreteAtom where
  clock : encUnary,
  op : encCompOp,
  bound : encNat

/-- A concrete edge of a syntactic timed automaton. -/
@[ext]
structure ConcreteEdge where
  /-- Source location index. -/
  src : ℕ
  /-- Guard as a list of atomic constraints. -/
  guard : List ConcreteAtom
  /-- Action label (`none` for uncontrollable `u`, `some a` for controllable action `a`). -/
  action : Option ℕ
  /-- List of reset clock indices. -/
  reset : List ℕ
  /-- Target location index. -/
  dst : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of a list of unary natural numbers. -/
abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Encoding of an optional unary natural number. -/
abbrev encUnaryOption : Option ℕ ↪ List Bool := encOption encUnary

/-- Encoding of a list of concrete clock atoms. -/
abbrev encConcreteAtomList : List ConcreteAtom ↪ List Bool := encList encConcreteAtom

/-- Encoding of a list of clock constraints (invariants). -/
abbrev encConcreteInvList : List (List ConcreteAtom) ↪ List Bool := encList encConcreteAtomList

/-- Encoding of `ConcreteEdge` with unary location/clock/action indices and binary guard
constants. -/
enc_structure encConcreteEdge : ConcreteEdge where
  src : encUnary,
  guard : encConcreteAtomList,
  action : encUnaryOption,
  reset : encUnaryList,
  dst : encUnary

/-- Encoding of a list of concrete edges. -/
abbrev encConcreteEdgeList : List ConcreteEdge ↪ List Bool := encList encConcreteEdge

/-- A concrete syntactic timed automaton `A` suitable for Turing-machine encoding.
Counts and indices are encoded in unary while clock-constraint thresholds are encoded in binary,
matching the paper's complexity convention (`ET-opacity.tex:1999`). -/
@[ext]
structure ConcreteTA where
  /-- Number of controllable actions `|Σ_c|`. -/
  numActions : ℕ
  /-- Number of locations `|L|`. -/
  numLocs : ℕ
  /-- Number of clocks `|X|`. -/
  numClocks : ℕ
  /-- Initial location index `ℓ_0`. -/
  initLoc : ℕ
  /-- List of private location indices `L_priv`. -/
  privLocs : List ℕ
  /-- List of final location indices `L_f`. -/
  finalLocs : List ℕ
  /-- Location invariants (one constraint per location). -/
  invariants : List (List ConcreteAtom)
  /-- List of edges `E`. -/
  edges : List ConcreteEdge
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bitstring encoding of `ConcreteTA` (`encUnary` for counts/indices, `encNat` for
clock constants). -/
enc_structure encConcreteTA : ConcreteTA where
  numActions : encUnary,
  numLocs : encUnary,
  numClocks : encUnary,
  initLoc : encUnary,
  privLocs : encUnaryList,
  finalLocs : encUnaryList,
  invariants : encConcreteInvList,
  edges : encConcreteEdgeList

/-- Boolean check that a `ConcreteAtom` refers to a valid clock `< numClocks`. -/
@[expose] def ConcreteAtom.wellFormedBool (numClocks : ℕ) (a : ConcreteAtom) : Bool :=
  decide (a.clock < numClocks)

/-- Boolean check that a `ConcreteEdge` has all indices in bounds. -/
@[expose] def ConcreteEdge.wellFormedBool (numActions numLocs numClocks : ℕ)
    (e : ConcreteEdge) : Bool :=
  decide (e.src < numLocs) &&
  decide (e.dst < numLocs) &&
  (e.guard.all (ConcreteAtom.wellFormedBool numClocks)) &&
  (e.action.all fun a ↦ decide (a < numActions)) &&
  (e.reset.all fun c ↦ decide (c < numClocks))

/-- Boolean check that a `ConcreteTA` satisfies all structural requirements of Definition 1,
including `0 ⊨ I(ℓ_0)`. -/
@[expose] def ConcreteTA.wellFormedBool (A : ConcreteTA) : Bool :=
  decide (A.initLoc < A.numLocs) &&
  decide (A.invariants.length = A.numLocs) &&
  (A.privLocs.all fun l ↦ decide (l < A.numLocs)) &&
  (A.finalLocs.all fun l ↦ decide (l < A.numLocs)) &&
  (A.invariants.all fun inv ↦ inv.all (ConcreteAtom.wellFormedBool A.numClocks)) &&
  (A.edges.all (ConcreteEdge.wellFormedBool A.numActions A.numLocs A.numClocks)) &&
  ((A.invariants.getD A.initLoc []).all fun a ↦ a.op.evalZero a.bound)

/-- Well-formedness predicate for a `ConcreteTA`. -/
@[expose] def ConcreteTA.WellFormed (A : ConcreteTA) : Prop :=
  A.wellFormedBool = true

/-- Convert a list of `ConcreteAtom`s to a `ClockConstraint (Fin numClocks)`, dropping any
out-of-bounds atoms (for well-formed TAs, no atom is ever dropped). -/
@[expose] def toConstraint (numClocks : ℕ) (cs : List ConcreteAtom) :
    ClockConstraint (Fin numClocks) :=
  cs.filterMap fun a ↦
    if h : a.clock < numClocks then some ⟨⟨a.clock, h⟩, a.op, a.bound⟩ else none

theorem mem_toConstraint_iff {numClocks : ℕ} {cs : List ConcreteAtom}
    {a : AtomicConstraint (Fin numClocks)} :
    a ∈ toConstraint numClocks cs ↔
      ∃ c ∈ cs, c.clock = a.clock.val ∧ c.op = a.op ∧ c.bound = a.bound := by
  simp only [toConstraint, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hsome⟩
    split_ifs at hsome with hlt
    simp only [Option.some.injEq] at hsome
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · exact congrArg (fun x ↦ x.clock.val) hsome
    · exact congrArg AtomicConstraint.op hsome
    · exact congrArg AtomicConstraint.bound hsome
  · rintro ⟨c, hc, hclk, hop, hbd⟩
    refine ⟨c, hc, ?_⟩
    have hlt : c.clock < numClocks := hclk ▸ a.clock.isLt
    rw [dite_eq_left hlt]
    congr 1
    ext
    · exact hclk
    · exact hop
    · exact hbd

/-- Convert a `ConcreteEdge` to a semantic `Edge` when its endpoints and action are in bounds. -/
@[expose] def ConcreteEdge.toEdge? (numActions numLocs numClocks : ℕ) (e : ConcreteEdge) :
    Option (Edge (Fin numActions) (Fin numLocs) (Fin numClocks)) :=
  if hsrc : e.src < numLocs then
    if hdst : e.dst < numLocs then
      match e.action with
      | none =>
        some ⟨⟨e.src, hsrc⟩, toConstraint numClocks e.guard, none,
          {c : Fin numClocks | c.val ∈ e.reset}, ⟨e.dst, hdst⟩⟩
      | some a =>
        if ha : a < numActions then
          some ⟨⟨e.src, hsrc⟩, toConstraint numClocks e.guard, some ⟨a, ha⟩,
            {c : Fin numClocks | c.val ∈ e.reset}, ⟨e.dst, hdst⟩⟩
        else none
    else none
  else none

/-- Extract the semantic `TimedAutomaton` of a well-formed `ConcreteTA`. -/
@[expose] def ConcreteTA.toTA (A : ConcreteTA) (h : A.WellFormed) :
    TimedAutomaton (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks) where
  init :=
    ⟨A.initLoc, by
      have hw := h
      simp only [ConcreteTA.WellFormed, ConcreteTA.wellFormedBool, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      exact hw.1.1.1.1.1.1⟩
  priv := {l : Fin A.numLocs | l.val ∈ A.privLocs}
  final := {l : Fin A.numLocs | l.val ∈ A.finalLocs}
  invariant l := toConstraint A.numClocks (A.invariants.getD l.val [])
  init_inv := by
    intro a ha
    rw [mem_toConstraint_iff] at ha
    rcases ha with ⟨c, hc, _, hop, hbd⟩
    have hw := h
    simp only [ConcreteTA.WellFormed, ConcreteTA.wellFormedBool, Bool.and_eq_true,
      List.all_eq_true] at hw
    have hzero : c.op.evalZero c.bound = true := hw.2 c hc
    rw [CompOp.evalZero_eq_true_iff] at hzero
    simpa [zeroVal, hop, hbd] using hzero
  edges := {e | ∃ ce ∈ A.edges, ce.toEdge? A.numActions A.numLocs A.numClocks = some e}

/-- Decision problem: weak ET-opacity of an uncontrolled timed automaton
(`ET-opacity.tex:1142`). -/
@[expose] def WeakETOpacityTA : Set ConcreteTA :=
  { A | ∃ h : A.WellFormed, WeaklyETOpaque (A.toTA h) }

/-- Decision problem: full ET-opacity of an uncontrolled timed automaton
(`ET-opacity.tex:1142`). -/
@[expose] def FullETOpacityTA : Set ConcreteTA :=
  { A | ∃ h : A.WellFormed, FullyETOpaque (A.toTA h) }

/-- Decision problem: weak ET-opacity of a controlled timed automaton
(`ET-opacity.tex:1157`). -/
@[expose] def ControlledWeakETOpacity : Set ConcreteTA :=
  { A | ∃ h : A.WellFormed, ExistsWeakStrategy (A.toTA h) }

/-- Decision problem: full ET-opacity of a controlled timed automaton
(`ET-opacity.tex:1157`). -/
@[expose] def ControlledFullETOpacity : Set ConcreteTA :=
  { A | ∃ h : A.WellFormed, ExistsFullStrategy (A.toTA h) }

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem CompOp.eval_def (op : CompOp) (x : ℝ≥0) (d : ℕ) :
    op.eval x d = match op with
      | .lt => x < (d : ℝ≥0)
      | .le => x ≤ (d : ℝ≥0)
      | .eq => x = (d : ℝ≥0)
      | .ge => (d : ℝ≥0) ≤ x
      | .gt => (d : ℝ≥0) < x := by
  cases op <;> rfl

theorem CompOp.evalZero_def (op : CompOp) (d : ℕ) :
    op.evalZero d = match op with
      | .lt => decide (0 < d)
      | .le => true
      | .eq => decide (0 = d)
      | .ge => decide (d = 0)
      | .gt => false := by
  cases op <;> rfl

theorem zeroVal_def {Clock : Type*} : (zeroVal : Clock → ℝ≥0) = fun _ ↦ 0 := rfl

theorem zeroVal_apply {Clock : Type*} (c : Clock) : (zeroVal : Clock → ℝ≥0) c = 0 := rfl

theorem shiftVal_def {Clock : Type*} (μ : Clock → ℝ≥0) (d : ℝ≥0) :
    shiftVal μ d = fun x ↦ μ x + d := rfl

theorem shiftVal_apply {Clock : Type*} (μ : Clock → ℝ≥0) (d : ℝ≥0) (x : Clock) :
    shiftVal μ d x = μ x + d := rfl

theorem satisfies_def {Clock : Type*} (μ : Clock → ℝ≥0) (C : ClockConstraint Clock) :
    satisfies μ C = ∀ a ∈ C, a.op.eval (μ a.clock) a.bound := rfl

theorem TimedAutomaton.initConfig_def {Act Loc Clock : Type*}
    (A : TimedAutomaton Act Loc Clock) :
    A.initConfig = ⟨A.init, zeroVal, A.init_inv⟩ := rfl

theorem Run.duration_def {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : ρ.duration = ∑ i : Fin ρ.len, ρ.delays i := rfl

theorem Run.isPrivate_def {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : ρ.isPrivate = ∃ i : Fin (ρ.len + 1), (ρ.configs i).loc ∈ A.priv := rfl

theorem Run.transitionTime_def {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (i : Fin ρ.len) :
    ρ.transitionTime i = ∑ k : Fin ρ.len, if k.val ≤ i.val then ρ.delays k else 0 := rfl

theorem privDurations_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    privDurations A = { d | ∃ ρ : Run A, ρ.isPrivate ∧ ρ.duration = d } := rfl

theorem pubDurations_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    pubDurations A = { d | ∃ ρ : Run A, ¬ ρ.isPrivate ∧ ρ.duration = d } := rfl

theorem WeaklyETOpaque_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    WeaklyETOpaque A = (privDurations A ⊆ pubDurations A) := rfl

theorem FullyETOpaque_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    FullyETOpaque A = (privDurations A = pubDurations A) := rfl

theorem privDurationsUnder_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) :
    privDurationsUnder A σ =
      { d | ∃ ρ : Run A, ρ.IsCompatible σ ∧ ρ.isPrivate ∧ ρ.duration = d } := rfl

theorem pubDurationsUnder_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) :
    pubDurationsUnder A σ =
      { d | ∃ ρ : Run A, ρ.IsCompatible σ ∧ ¬ ρ.isPrivate ∧ ρ.duration = d } := rfl

theorem WeaklyETOpaqueUnder_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) :
    WeaklyETOpaqueUnder A σ = (privDurationsUnder A σ ⊆ pubDurationsUnder A σ) := rfl

theorem FullyETOpaqueUnder_def {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) :
    FullyETOpaqueUnder A σ = (privDurationsUnder A σ = pubDurationsUnder A σ) := rfl

theorem ConcreteAtom.wellFormedBool_def (numClocks : ℕ) (a : ConcreteAtom) :
    a.wellFormedBool numClocks = decide (a.clock < numClocks) := rfl

theorem ConcreteEdge.wellFormedBool_def (numActions numLocs numClocks : ℕ) (e : ConcreteEdge) :
    e.wellFormedBool numActions numLocs numClocks =
      (decide (e.src < numLocs) &&
      decide (e.dst < numLocs) &&
      (e.guard.all (ConcreteAtom.wellFormedBool numClocks)) &&
      (e.action.all fun a ↦ decide (a < numActions)) &&
      (e.reset.all fun c ↦ decide (c < numClocks))) := rfl

theorem ConcreteTA.wellFormedBool_def (A : ConcreteTA) :
    A.wellFormedBool =
      (decide (A.initLoc < A.numLocs) &&
      decide (A.invariants.length = A.numLocs) &&
      (A.privLocs.all fun l ↦ decide (l < A.numLocs)) &&
      (A.finalLocs.all fun l ↦ decide (l < A.numLocs)) &&
      (A.invariants.all fun inv ↦ inv.all (ConcreteAtom.wellFormedBool A.numClocks)) &&
      (A.edges.all (ConcreteEdge.wellFormedBool A.numActions A.numLocs A.numClocks)) &&
      ((A.invariants.getD A.initLoc []).all fun a ↦ a.op.evalZero a.bound)) := rfl

theorem ConcreteTA.WellFormed_def (A : ConcreteTA) :
    A.WellFormed = (A.wellFormedBool = true) := rfl

theorem toConstraint_def (numClocks : ℕ) (cs : List ConcreteAtom) :
    toConstraint numClocks cs =
      cs.filterMap fun a ↦
        if h : a.clock < numClocks then some ⟨⟨a.clock, h⟩, a.op, a.bound⟩ else none := rfl

theorem ConcreteEdge.toEdge?_def (numActions numLocs numClocks : ℕ) (e : ConcreteEdge) :
    e.toEdge? numActions numLocs numClocks =
      if hsrc : e.src < numLocs then
        if hdst : e.dst < numLocs then
          match e.action with
          | none =>
            some ⟨⟨e.src, hsrc⟩, toConstraint numClocks e.guard, none,
              {c : Fin numClocks | c.val ∈ e.reset}, ⟨e.dst, hdst⟩⟩
          | some a =>
            if ha : a < numActions then
              some ⟨⟨e.src, hsrc⟩, toConstraint numClocks e.guard, some ⟨a, ha⟩,
                {c : Fin numClocks | c.val ∈ e.reset}, ⟨e.dst, hdst⟩⟩
            else none
        else none
      else none := rfl

theorem ConcreteTA.initLoc_lt_of_wellFormed {A : ConcreteTA} (h : A.WellFormed) :
    A.initLoc < A.numLocs := by
  have hw := h
  simp only [ConcreteTA.WellFormed, ConcreteTA.wellFormedBool, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  exact hw.1.1.1.1.1.1

theorem ConcreteTA.init_inv_of_wellFormed {A : ConcreteTA} (h : A.WellFormed) :
    satisfies (zeroVal : Fin A.numClocks → ℝ≥0)
      (toConstraint A.numClocks (A.invariants.getD A.initLoc [])) := by
  intro a ha
  rw [mem_toConstraint_iff] at ha
  rcases ha with ⟨c, hc, _, hop, hbd⟩
  have hw := h
  simp only [ConcreteTA.WellFormed, ConcreteTA.wellFormedBool, Bool.and_eq_true,
    List.all_eq_true] at hw
  have hzero : c.op.evalZero c.bound = true := hw.2 c hc
  rw [CompOp.evalZero_eq_true_iff] at hzero
  simpa [zeroVal, hop, hbd] using hzero

theorem ConcreteTA.toTA_def (A : ConcreteTA) (h : A.WellFormed) :
    A.toTA h =
      { init := ⟨A.initLoc, ConcreteTA.initLoc_lt_of_wellFormed h⟩
        priv := {l : Fin A.numLocs | l.val ∈ A.privLocs}
        final := {l : Fin A.numLocs | l.val ∈ A.finalLocs}
        invariant := fun l ↦ toConstraint A.numClocks (A.invariants.getD l.val [])
        init_inv := ConcreteTA.init_inv_of_wellFormed h
        edges := {e | ∃ ce ∈ A.edges, ce.toEdge? A.numActions A.numLocs A.numClocks = some e} } :=
  rfl

theorem ConcreteTA.toTA_init (A : ConcreteTA) (h : A.WellFormed) :
    (A.toTA h).init = ⟨A.initLoc, ConcreteTA.initLoc_lt_of_wellFormed h⟩ := rfl

theorem ConcreteTA.toTA_priv (A : ConcreteTA) (h : A.WellFormed) :
    (A.toTA h).priv = {l : Fin A.numLocs | l.val ∈ A.privLocs} := rfl

theorem ConcreteTA.toTA_final (A : ConcreteTA) (h : A.WellFormed) :
    (A.toTA h).final = {l : Fin A.numLocs | l.val ∈ A.finalLocs} := rfl

theorem ConcreteTA.toTA_invariant (A : ConcreteTA) (h : A.WellFormed) (l : Fin A.numLocs) :
    (A.toTA h).invariant l = toConstraint A.numClocks (A.invariants.getD l.val []) := rfl

theorem ConcreteTA.toTA_edges (A : ConcreteTA) (h : A.WellFormed) :
    (A.toTA h).edges =
      {e | ∃ ce ∈ A.edges, ce.toEdge? A.numActions A.numLocs A.numClocks = some e} := rfl

theorem WeakETOpacityTA_def :
    WeakETOpacityTA = { A | ∃ h : A.WellFormed, WeaklyETOpaque (A.toTA h) } := rfl

theorem FullETOpacityTA_def :
    FullETOpacityTA = { A | ∃ h : A.WellFormed, FullyETOpaque (A.toTA h) } := rfl

theorem ControlledWeakETOpacity_def :
    ControlledWeakETOpacity = { A | ∃ h : A.WellFormed, ExistsWeakStrategy (A.toTA h) } := rfl

theorem ControlledFullETOpacity_def :
    ControlledFullETOpacity = { A | ∃ h : A.WellFormed, ExistsFullStrategy (A.toTA h) } := rfl

end Papers.arxiv_2610_15478
