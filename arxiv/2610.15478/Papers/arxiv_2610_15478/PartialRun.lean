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

public import Papers.arxiv_2610_15478.RegionGraph
import Mathlib.Tactic.Linarith

/-!
# Partial Runs and Strategy-Driven Region-Graph Soundness & Completeness

This module defines `PartialRun A` (prefixes of `Run A` with an explicit pending delay) and proves
the exact soundness and completeness of the strategy-driven region sets `stratPreSet`,
`stratPostSet`, and `stratOpenStage` with respect to `σ`-compatible concrete runs.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-! ### Partial runs and strategy compatibility -/

/-- A partial run of a timed automaton `A` starting from `A.initConfig`: `len` completed combined
`(delay, edge)` steps followed by a pending delay `pending` reaching `curConfig`. No strict prefix
lies in `A.final`, and once `A.final` is reached `pending = 0`. -/
structure PartialRun {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) where
  /-- Number of completed discrete transitions. -/
  len : ℕ
  /-- Sequence of configurations before/after each completed transition. -/
  configs : Fin (len + 1) → Config A
  /-- Delay elapsed prior to each completed transition. -/
  delays : Fin len → ℝ≥0
  /-- Edge taken at each completed transition. -/
  edges : Fin len → Edge Act Loc Clock
  /-- Run begins at the initial configuration `(ℓ_0, 0)`. -/
  init_eq : configs 0 = A.initConfig
  /-- No strict prefix configuration lies in `A.final`. -/
  nonfinal_init : ∀ i : Fin len, (configs i.castSucc).loc ∉ A.final
  /-- Consecutive configurations are connected by combined delay-edge steps. -/
  steps : ∀ i : Fin len, Step A (configs i.castSucc) (delays i) (edges i) (configs i.succ)
  /-- Pending delay elapsed after the last discrete transition. -/
  pending : ℝ≥0
  /-- Current configuration reached after the pending delay. -/
  curConfig : Config A
  /-- Pending delay is a valid delay transition from `configs (Fin.last len)` to `curConfig`. -/
  pending_step : DelayStep A (configs (Fin.last len)) pending curConfig
  /-- No positive delay occurs after reaching a final location. -/
  pending_zero_of_final : (configs (Fin.last len)).loc ∈ A.final → pending = 0

/-- Initial empty partial run at `(ℓ_0, 0)` with pending delay `0`. -/
@[expose] def PartialRun.init {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    PartialRun A where
  len := 0
  configs := fun _ ↦ A.initConfig
  delays := Fin.elim0
  edges := Fin.elim0
  init_eq := rfl
  nonfinal_init := fun i ↦ Fin.elim0 i
  steps := fun i ↦ Fin.elim0 i
  pending := 0
  curConfig := A.initConfig
  pending_step := (delayStep_iff).mpr ⟨rfl, by funext c; simp [shiftVal_def]⟩
  pending_zero_of_final := fun _ ↦ rfl

/-- Firing timestamp of the `i`-th completed edge in a partial run. -/
@[expose] def PartialRun.transitionTime {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (i : Fin ρ.len) : ℝ≥0 :=
  ∑ k : Fin ρ.len, if k.val ≤ i.val then ρ.delays k else 0

/-- Current elapsed global time of a partial run (completed delays plus pending delay). -/
@[expose] def PartialRun.curTime {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) : ℝ≥0 :=
  (∑ k : Fin ρ.len, ρ.delays k) + ρ.pending

/-- Whether a partial run has visited a private location. -/
@[expose] def PartialRun.isPrivate {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) : Prop :=
  ∃ i : Fin (ρ.len + 1), (ρ.configs i).loc ∈ A.priv

theorem PartialRun.transitionTime_le_curTime {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : PartialRun A) (i : Fin ρ.len) :
    ρ.transitionTime i ≤ ρ.curTime := by
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) le_self_add
  split_ifs <;> simp

/-- Extend a partial run by a delay `d` from a non-final configuration. -/
@[expose] def PartialRun.extendDelay {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (d : ℝ≥0) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (c' : Config A) (hdel : DelayStep A ρ.curConfig d c') : PartialRun A where
  len := ρ.len
  configs := ρ.configs
  delays := ρ.delays
  edges := ρ.edges
  init_eq := ρ.init_eq
  nonfinal_init := ρ.nonfinal_init
  steps := ρ.steps
  pending := ρ.pending + d
  curConfig := c'
  pending_step := by
    rw [delayStep_iff]
    refine ⟨hdel.1.trans ρ.pending_step.1, ?_⟩
    funext c
    have h1 := congrFun hdel.2.1 c
    have h2 := congrFun ρ.pending_step.2.1 c
    simp only [shiftVal_def] at h1 h2 ⊢
    rw [h1, h2, add_assoc]
  pending_zero_of_final := fun hfin ↦ absurd (ρ.pending_step.1.symm ▸ hfin) hnonfin

theorem PartialRun.extendDelay_curTime {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (d : ℝ≥0) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (c' : Config A) (hdel : DelayStep A ρ.curConfig d c') :
    (ρ.extendDelay d hnonfin c' hdel).curTime = ρ.curTime + d := by
  dsimp only [PartialRun.curTime, PartialRun.extendDelay]
  rw [add_assoc]

/-- Extend a partial run by firing a discrete edge `e` from a non-final configuration. -/
@[expose] def PartialRun.extendDiscrete {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (e : Edge Act Loc Clock) (c' : Config A) (hdisc : DiscreteStep A ρ.curConfig e c') :
    PartialRun A where
  len := ρ.len + 1
  configs := Fin.snoc ρ.configs c'
  delays := Fin.snoc ρ.delays ρ.pending
  edges := Fin.snoc ρ.edges e
  init_eq := by
    have h0 : (0 : Fin (ρ.len + 2)) = (0 : Fin (ρ.len + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]; exact ρ.init_eq
  nonfinal_init := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_castSucc, ← ρ.pending_step.1]; exact hnonfin
    · rw [Fin.snoc_castSucc]; exact ρ.nonfinal_init j
  steps := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hlast : (Fin.last ρ.len).succ = Fin.last (ρ.len + 1) := rfl
      rw [hlast, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
      exact ⟨ρ.curConfig, ρ.pending_step, hdisc⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsucc, Fin.snoc_castSucc]
      exact ρ.steps j
  pending := 0
  curConfig := c'
  pending_step := by
    rw [Fin.snoc_last, delayStep_iff]
    exact ⟨rfl, by funext c; simp [shiftVal_def]⟩
  pending_zero_of_final := fun _ ↦ rfl

theorem PartialRun.extendDiscrete_curTime {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : PartialRun A) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (e : Edge Act Loc Clock) (c' : Config A) (hdisc : DiscreteStep A ρ.curConfig e c') :
    (ρ.extendDiscrete hnonfin e c' hdisc).curTime = ρ.curTime := by
  dsimp only [PartialRun.curTime, PartialRun.extendDiscrete]
  rw [add_zero, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem PartialRun.extendDiscrete_transitionTime_castSucc {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : PartialRun A) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (e : Edge Act Loc Clock) (c' : Config A) (hdisc : DiscreteStep A ρ.curConfig e c')
    (i : Fin ρ.len) :
    (ρ.extendDiscrete hnonfin e c' hdisc).transitionTime i.castSucc = ρ.transitionTime i := by
  dsimp only [PartialRun.transitionTime, PartialRun.extendDiscrete]
  rw [Fin.sum_univ_castSucc]
  have hnot : ¬ ρ.len ≤ i.val := Nat.not_le_of_lt i.isLt
  simp [Fin.snoc_castSucc, hnot]

theorem PartialRun.extendDiscrete_transitionTime_last {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : PartialRun A) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (e : Edge Act Loc Clock) (c' : Config A) (hdisc : DiscreteStep A ρ.curConfig e c') :
    (ρ.extendDiscrete hnonfin e c' hdisc).transitionTime (Fin.last ρ.len) = ρ.curTime := by
  dsimp only [PartialRun.transitionTime, PartialRun.curTime, PartialRun.extendDiscrete]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last, le_refl, ↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [Nat.le_of_lt k.isLt]

theorem PartialRun.extendDiscrete_isPrivate {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : PartialRun A) (hnonfin : ρ.curConfig.loc ∉ A.final)
    (e : Edge Act Loc Clock) (c' : Config A) (hdisc : DiscreteStep A ρ.curConfig e c') :
    (ρ.extendDiscrete hnonfin e c' hdisc).isPrivate ↔ ρ.isPrivate ∨ c'.loc ∈ A.priv := by
  simp only [PartialRun.isPrivate, PartialRun.extendDiscrete]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases (fun h ↦ Or.inr (by simpa using h))
      (fun j h ↦ Or.inl ⟨j, by simpa using h⟩) i hi
  · rintro (⟨j, hj⟩ | hpriv)
    · exact ⟨j.castSucc, by simpa using hj⟩
    · exact ⟨Fin.last (ρ.len + 1), by simpa using hpriv⟩

/-- Promote a partial run whose current location is final to a complete `Run A`. -/
@[expose] def PartialRun.toRun {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (hfin : ρ.curConfig.loc ∈ A.final) : Run A where
  len := ρ.len
  configs := ρ.configs
  delays := ρ.delays
  edges := ρ.edges
  init_eq := ρ.init_eq
  final_last := ρ.pending_step.1 ▸ hfin
  nonfinal_init := ρ.nonfinal_init
  steps := ρ.steps

theorem PartialRun.toRun_duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (hfin : ρ.curConfig.loc ∈ A.final) :
    (ρ.toRun hfin).duration = ρ.curTime := by
  have hp0 : ρ.pending = 0 := ρ.pending_zero_of_final (ρ.pending_step.1 ▸ hfin)
  dsimp only [PartialRun.toRun, Run.duration_def, PartialRun.curTime]
  rw [hp0, add_zero]

theorem PartialRun.toRun_isPrivate {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : PartialRun A) (hfin : ρ.curConfig.loc ∈ A.final) :
    (ρ.toRun hfin).isPrivate ↔ ρ.isPrivate := Iff.rfl

/-- A partial run `ρ` is `σ`-compatible up to open-interval stage `j` in `(n, n + 1)`:
all integer-time transitions are allowed by `σ.atNat`, every open unit interval `(k, k + 1)` has
a timestamp-monotone slot assignment into `σ.atOpen k`, and in `(n, n + 1)` every transition has
slot `≤ j`, with equality whenever its firing time equals `ρ.curTime`. -/
@[expose] def PartialRun.IsCompatibleUpTo {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (ρ : PartialRun (A.toTA hw))
    (n j : ℕ) : Prop :=
  (∀ (i : Fin ρ.len) (act : Fin A.numActions) (k : ℕ),
    (ρ.edges i).action = some act → ρ.transitionTime i = (k : ℝ≥0) → act ∈ σ.atNat k) ∧
  (∀ k : ℕ, ∃ idx : {i : Fin ρ.len // (k : ℝ≥0) < ρ.transitionTime i ∧
        ρ.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)} → Fin (σ.atOpen k).length,
    (∀ a b, ρ.transitionTime a.1 ≤ ρ.transitionTime b.1 → idx a ≤ idx b) ∧
    (∀ a (act : Fin A.numActions),
      (ρ.edges a.1).action = some act → act ∈ (σ.atOpen k)[idx a]) ∧
    (k = n → ∀ a, (idx a).val ≤ j ∧ (ρ.transitionTime a.1 = ρ.curTime → (idx a).val = j)))

theorem PartialRun.toRun_isCompatible {A : ConcreteTA} {hw : A.WellFormed}
    {σ : SequentialStrategy (Fin A.numActions)} {ρ : PartialRun (A.toTA hw)}
    {n j : ℕ} (hcomp : ρ.IsCompatibleUpTo hw σ n j)
    (hfin : ρ.curConfig.loc ∈ (A.toTA hw).final) :
    (ρ.toRun hfin).IsCompatible σ := by
  rw [Run.isCompatible_iff_exists_monotone]
  refine ⟨hcomp.1, fun k ↦ ?_⟩
  obtain ⟨idx, hmono, hact, _⟩ := hcomp.2 k
  exact ⟨idx, hmono, hact⟩

theorem PartialRun.init_isCompatibleUpTo {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n j : ℕ) :
    (PartialRun.init (A.toTA hw)).IsCompatibleUpTo hw σ n j := by
  refine ⟨fun i ↦ Fin.elim0 i, fun k ↦ ⟨fun a ↦ Fin.elim0 a.1,
    fun a ↦ Fin.elim0 a.1, fun a ↦ Fin.elim0 a.1, fun _ a ↦ Fin.elim0 a.1⟩⟩

theorem PartialRun.extendDelay_isCompatibleUpTo {A : ConcreteTA} {hw : A.WellFormed}
    {σ : SequentialStrategy (Fin A.numActions)} {ρ : PartialRun (A.toTA hw)}
    {n j n' j' : ℕ} (hcomp : ρ.IsCompatibleUpTo hw σ n j)
    (d : ℝ≥0) (hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final)
    (c' : Config (A.toTA hw)) (hdel : DelayStep (A.toTA hw) ρ.curConfig d c')
    (hupd : (n' = n ∧ j ≤ j' ∧ (0 < d ∨ j = j')) ∨ ((n' : ℝ≥0) ≥ ρ.curTime)) :
    (ρ.extendDelay d hnonfin c' hdel).IsCompatibleUpTo hw σ n' j' := by
  refine ⟨hcomp.1, fun k ↦ ?_⟩
  obtain ⟨idx, hmono, hact, hbd⟩ := hcomp.2 k
  refine ⟨idx, hmono, hact, fun hk a ↦ ?_⟩
  subst hk
  let a' : {i : Fin ρ.len //
      (k : ℝ≥0) < ρ.transitionTime i ∧ ρ.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)} :=
    ⟨⟨a.1.val, a.1.isLt⟩, a.2⟩
  rcases hupd with ⟨rfl, hjle, hpos_or_eq⟩ | hge
  · obtain ⟨ha_le, ha_eq⟩ := hbd rfl a'
    refine ⟨le_trans ha_le hjle, fun hteq ↦ ?_⟩
    rw [ρ.extendDelay_curTime d hnonfin c' hdel] at hteq
    have hteq' : ρ.transitionTime a'.1 = ρ.curTime + d := hteq
    rcases hpos_or_eq with hdpos | rfl
    · exfalso
      have hle : ρ.transitionTime a'.1 ≤ ρ.curTime := ρ.transitionTime_le_curTime a'.1
      have hlt : ρ.curTime < ρ.curTime + d := lt_add_of_pos_right _ hdpos
      exact not_lt_of_ge (hteq' ▸ hle) hlt
    · have hd0 : d = 0 := by
        have hle : ρ.transitionTime a'.1 ≤ ρ.curTime := ρ.transitionTime_le_curTime a'.1
        rw [hteq'] at hle
        exact le_antisymm (by
          by_contra hpos; push Not at hpos
          exact not_lt_of_ge hle (lt_add_of_pos_right _ hpos)) zero_le
      rw [hd0, add_zero] at hteq'
      exact ha_eq hteq'
  · exfalso
    exact not_lt_of_ge (le_trans (ρ.transitionTime_le_curTime a'.1) hge) a'.2.1

theorem PartialRun.extendDiscrete_isCompatibleUpTo_nat {A : ConcreteTA} {hw : A.WellFormed}
    {σ : SequentialStrategy (Fin A.numActions)} {ρ : PartialRun (A.toTA hw)}
    {n j : ℕ} (hcomp : ρ.IsCompatibleUpTo hw σ n j)
    (hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final)
    (e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks))
    (c' : Config (A.toTA hw)) (hdisc : DiscreteStep (A.toTA hw) ρ.curConfig e c')
    (ht : ρ.curTime = (n : ℝ≥0))
    (hact_e : ∀ a, e.action = some a → a ∈ σ.atNat n) :
    (ρ.extendDiscrete hnonfin e c' hdisc).IsCompatibleUpTo hw σ n 0 := by
  let ρ' := ρ.extendDiscrete hnonfin e c' hdisc
  refine ⟨?_, ?_⟩
  · intro i act k hact hti
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i hact hti
    · intro hact' hti'
      rw [ρ.extendDiscrete_transitionTime_last hnonfin e c' hdisc, ht] at hti'
      have hkn : n = k := by exact_mod_cast hti'
      subst hkn
      exact hact_e act (by simpa [ρ', PartialRun.extendDiscrete] using hact')
    · intro hact' hti'
      rw [ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc] at hti'
      exact hcomp.1 i' act k (by simpa [ρ', PartialRun.extendDiscrete] using hact') hti'
  · intro k
    obtain ⟨idx, hmono, hact, _⟩ := hcomp.2 k
    let S' := {i : Fin ρ'.len // (k : ℝ≥0) < ρ'.transitionTime i ∧
        ρ'.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)}
    have hnotlast : ∀ a : S', a.1.val ≠ ρ.len := by
      intro a hlast
      have h1 := a.2.1; have h2 := a.2.2
      have hfl : a.1 = Fin.last ρ.len := Fin.ext hlast
      rw [hfl, ρ.extendDiscrete_transitionTime_last hnonfin e c' hdisc, ht] at h1 h2
      have hkn1 : k < n := by exact_mod_cast h1
      have hkn2 : n < k + 1 := by exact_mod_cast h2
      omega
    let lift : S' → {i : Fin ρ.len // (k : ℝ≥0) < ρ.transitionTime i ∧
        ρ.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)} := fun a ↦
      let i' : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt)
        (hnotlast a)⟩
      have heq : i'.castSucc = a.1 := Fin.ext rfl
      ⟨i', by
        have ht' := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc i'
        rw [heq] at ht'; rw [← ht']; exact a.2⟩
    have hlift_t : ∀ a : S', ρ.transitionTime (lift a).1 = ρ'.transitionTime a.1 := fun a ↦ by
      have heq : (lift a).1.castSucc = a.1 := Fin.ext rfl
      have ht' := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc (lift a).1
      rw [heq] at ht'; exact ht'.symm
    refine ⟨fun a ↦ idx (lift a), fun a b hab ↦ hmono _ _ (by rw [hlift_t, hlift_t]; exact hab),
      fun a act hacta ↦ ?_, fun hk a ↦ ?_⟩
    · have heq : (lift a).1.castSucc = a.1 := Fin.ext rfl
      refine hact (lift a) act ?_
      rw [← heq] at hacta; simpa [ρ', PartialRun.extendDiscrete] using hacta
    · subst hk
      exfalso
      have hle : ρ'.transitionTime a.1 ≤ ρ'.curTime := ρ'.transitionTime_le_curTime a.1
      rw [ρ.extendDiscrete_curTime hnonfin e c' hdisc, ht] at hle
      exact not_lt_of_ge hle a.2.1

theorem PartialRun.extendDiscrete_isCompatibleUpTo_open {A : ConcreteTA} {hw : A.WellFormed}
    {σ : SequentialStrategy (Fin A.numActions)} {ρ : PartialRun (A.toTA hw)}
    {n j : ℕ} (hj : j < (σ.atOpen n).length)
    (hcomp : ρ.IsCompatibleUpTo hw σ n j)
    (hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final)
    (e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks))
    (c' : Config (A.toTA hw)) (hdisc : DiscreteStep (A.toTA hw) ρ.curConfig e c')
    (ht_lo : (n : ℝ≥0) < ρ.curTime) (ht_hi : ρ.curTime < ((n + 1 : ℕ) : ℝ≥0))
    (hact_e : ∀ a, e.action = some a → a ∈ (σ.atOpen n)[j]) :
    (ρ.extendDiscrete hnonfin e c' hdisc).IsCompatibleUpTo hw σ n j := by
  let ρ' := ρ.extendDiscrete hnonfin e c' hdisc
  refine ⟨?_, ?_⟩
  · intro i act k hact hti
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i hact hti
    · intro _ hti'
      exfalso
      rw [ρ.extendDiscrete_transitionTime_last hnonfin e c' hdisc] at hti'
      rw [hti'] at ht_lo ht_hi
      have h1 : n < k := by exact_mod_cast ht_lo
      have h2 : k < n + 1 := by exact_mod_cast ht_hi
      omega
    · intro hact' hti'
      rw [ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc] at hti'
      exact hcomp.1 i' act k (by simpa [ρ', PartialRun.extendDiscrete] using hact') hti'
  · intro k
    obtain ⟨idx, hmono, hact, hbd⟩ := hcomp.2 k
    let S' := {i : Fin ρ'.len // (k : ℝ≥0) < ρ'.transitionTime i ∧
        ρ'.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)}
    by_cases hkn : k = n
    · subst hkn
      let idx' : S' → Fin (σ.atOpen k).length := fun a ↦
        if hlast : a.1.val = ρ.len then ⟨j, hj⟩
        else
          let i' : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) hlast⟩
          have heq : i'.castSucc = a.1 := Fin.ext rfl
          idx ⟨i', by
            have ht' := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc i'
            rw [heq] at ht'; rw [← ht']; exact a.2⟩
      refine ⟨idx', ?_, ?_, fun _ a ↦ ?_⟩
      · intro a b hab
        simp only [idx']
        split_ifs with ha hb hb
        · exact le_rfl
        · let bi : Fin ρ.len := ⟨b.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.1.isLt) hb⟩
          have hbeq : bi.castSucc = b.1 := Fin.ext rfl
          have htb : ρ.transitionTime bi = ρ'.transitionTime b.1 := by
            have := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc bi
            rw [hbeq] at this; exact this.symm
          have hta : ρ'.transitionTime a.1 = ρ.curTime := by
            have hfl : a.1 = Fin.last ρ.len := Fin.ext ha
            rw [hfl]; exact ρ.extendDiscrete_transitionTime_last hnonfin e c' hdisc
          have htbeq : ρ.transitionTime bi = ρ.curTime :=
            le_antisymm (ρ.transitionTime_le_curTime bi) (by rw [htb, ← hta]; exact hab)
          have hjeq := (hbd rfl ⟨bi, by rw [htb]; exact b.2⟩).2 htbeq
          exact Fin.mk_le_mk.mpr hjeq.ge
        · let ai : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) ha⟩
          have haeq : ai.castSucc = a.1 := Fin.ext rfl
          have hta : ρ.transitionTime ai = ρ'.transitionTime a.1 := by
            have := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc ai
            rw [haeq] at this; exact this.symm
          exact Fin.mk_le_mk.mpr (hbd rfl ⟨ai, by rw [hta]; exact a.2⟩).1
        · let ai : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) ha⟩
          let bi : Fin ρ.len := ⟨b.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.1.isLt) hb⟩
          have hta : ρ.transitionTime ai = ρ'.transitionTime a.1 := by
            have := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc ai
            have haeq : ai.castSucc = a.1 := Fin.ext rfl
            rw [haeq] at this; exact this.symm
          have htb : ρ.transitionTime bi = ρ'.transitionTime b.1 := by
            have := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc bi
            have hbeq : bi.castSucc = b.1 := Fin.ext rfl
            rw [hbeq] at this; exact this.symm
          exact hmono _ _ (by rw [hta, htb]; exact hab)
      · intro a act hacta
        simp only [idx']
        split_ifs with ha
        · have hfl : a.1 = Fin.last ρ.len := Fin.ext ha
          rw [hfl] at hacta
          exact hact_e act (by simpa [ρ', PartialRun.extendDiscrete] using hacta)
        · let ai : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) ha⟩
          have haeq : ai.castSucc = a.1 := Fin.ext rfl
          refine hact ⟨ai, ?_⟩ act ?_
          rw [← haeq] at hacta; simpa [ρ', PartialRun.extendDiscrete] using hacta
      · simp only [idx']
        split_ifs with ha
        · exact ⟨le_rfl, fun _ ↦ rfl⟩
        · let ai : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) ha⟩
          have haeq : ai.castSucc = a.1 := Fin.ext rfl
          have hta : ρ.transitionTime ai = ρ'.transitionTime a.1 := by
            have := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc ai
            rw [haeq] at this; exact this.symm
          have hct : ρ'.curTime = ρ.curTime := ρ.extendDiscrete_curTime hnonfin e c' hdisc
          have h := hbd rfl ⟨ai, by rw [hta]; exact a.2⟩
          exact ⟨h.1, fun hteq ↦ h.2 (by rw [hta, hteq, hct])⟩
    · have hnotlast : ∀ a : S', a.1.val ≠ ρ.len := by
        intro a hlast
        have h1 := a.2.1; have h2 := a.2.2
        have hfl : a.1 = Fin.last ρ.len := Fin.ext hlast
        rw [hfl, ρ.extendDiscrete_transitionTime_last hnonfin e c' hdisc] at h1 h2
        have hlt1 : k < n + 1 := by exact_mod_cast lt_trans h1 ht_hi
        have hlt2 : n < k + 1 := by exact_mod_cast lt_trans ht_lo h2
        omega
      let lift : S' → {i : Fin ρ.len // (k : ℝ≥0) < ρ.transitionTime i ∧
          ρ.transitionTime i < ((k + 1 : ℕ) : ℝ≥0)} := fun a ↦
        let i' : Fin ρ.len := ⟨a.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt)
          (hnotlast a)⟩
        have heq : i'.castSucc = a.1 := Fin.ext rfl
        ⟨i', by
          have ht' := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc i'
          rw [heq] at ht'; rw [← ht']; exact a.2⟩
      have hlift_t : ∀ a : S', ρ.transitionTime (lift a).1 = ρ'.transitionTime a.1 := fun a ↦ by
        have heq : (lift a).1.castSucc = a.1 := Fin.ext rfl
        have ht' := ρ.extendDiscrete_transitionTime_castSucc hnonfin e c' hdisc (lift a).1
        rw [heq] at ht'; exact ht'.symm
      refine ⟨fun a ↦ idx (lift a), fun a b hab ↦ hmono _ _ (by rw [hlift_t, hlift_t]; exact hab),
        fun a act hacta ↦ ?_, fun hk ↦ (hkn hk).elim⟩
      have heq : (lift a).1.castSucc = a.1 := Fin.ext rfl
      refine hact (lift a) act ?_
      rw [← heq] at hacta; simpa [ρ', PartialRun.extendDiscrete] using hacta

/-! ### Soundness of strategy-driven region sets -/

private lemma actSetToPred_true_iff {A : ConcreteTA} (B : Set (Fin A.numActions))
    (a : Fin A.numActions) : actSetToPred B a.val = true ↔ a ∈ B := by
  classical
  simp [actSetToPred_def, a.isLt]

private lemma open_bounds_of_floor_and_not_isInt {K C : ℕ} {μ : Fin C → ℝ≥0} {t : ℝ≥0} {n : ℕ}
    (hfl : Nat.floor t = n) (hni : (regionOf K μ t).isInt = false) :
    (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) := by
  have hle : (n : ℝ≥0) ≤ t := hfl ▸ Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t)
  have hlt_hi : t < ((n + 1 : ℕ) : ℝ≥0) := by
    have := Nat.lt_floor_add_one t
    rw [hfl] at this; exact_mod_cast this
  have hne : t ≠ (n : ℝ≥0) := by
    intro heq
    have h0 : nnFract t = 0 := by rw [heq, nnFract_eq_zero_iff, Nat.floor_natCast]
    have ht := (regionOf_isInt_iff K μ t).mpr h0
    rw [hni] at ht; cases ht
  exact ⟨lt_of_le_of_ne hle hne.symm, hlt_hi⟩

private lemma eq_nat_of_floor_and_isInt {K C : ℕ} {μ : Fin C → ℝ≥0} {t : ℝ≥0} {n : ℕ}
    (hfl : Nat.floor t = n) (hint : (regionOf K μ t).isInt = true) : t = (n : ℝ≥0) := by
  have h0 : nnFract t = 0 := (regionOf_isInt_iff K μ t).mp hint
  have := (nnFract_eq_zero_iff t).mp h0
  rw [hfl] at this; exact this

/-- **Soundness of `stratPreSet`, `stratPostSet`, and `stratOpenStage`**: every state in any of
these sets is realized by an actual `σ`-compatible `PartialRun (A.toTA hw)` at the corresponding
integer or open-interval time. -/
theorem stratSets_sound {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    (∀ u, stratPreSet A hw σ n u = true →
      ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (n : ℝ≥0) ∧
        ρ.IsCompatibleUpTo hw σ n 0 ∧ ρ.curConfig.loc = u.loc ∧
        regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
        (u.sp = true ↔ ρ.isPrivate)) ∧
    (∀ u, stratPostSet A hw σ n u = true →
      ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (n : ℝ≥0) ∧
        ρ.IsCompatibleUpTo hw σ n 0 ∧ ρ.curConfig.loc = u.loc ∧
        regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
        (u.sp = true ↔ ρ.isPrivate)) ∧
    (∀ j < (σ.atOpen n).length, ∀ u, stratOpenStage A hw σ n j u = true →
      ∃ ρ : PartialRun (A.toTA hw),
        (n : ℝ≥0) < ρ.curTime ∧ ρ.curTime < ((n + 1 : ℕ) : ℝ≥0) ∧
        ρ.IsCompatibleUpTo hw σ n j ∧ ρ.curConfig.loc = u.loc ∧
        regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
        (u.sp = true ↔ ρ.isPrivate)) := by
  have hL := numLocs_pos_of_wellFormed hw
  -- Helper proving `stratPostSet` and `stratOpenStage` from `stratPreSet` at a fixed `n`.
  have hfrom_pre : ∀ m,
      (∀ u, stratPreSet A hw σ m u = true →
        ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (m : ℝ≥0) ∧
          ρ.IsCompatibleUpTo hw σ m 0 ∧ ρ.curConfig.loc = u.loc ∧
          regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
          (u.sp = true ↔ ρ.isPrivate)) →
      (∀ u, stratPostSet A hw σ m u = true →
        ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (m : ℝ≥0) ∧
          ρ.IsCompatibleUpTo hw σ m 0 ∧ ρ.curConfig.loc = u.loc ∧
          regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
          (u.sp = true ↔ ρ.isPrivate)) ∧
      (∀ j < (σ.atOpen m).length, ∀ u, stratOpenStage A hw σ m j u = true →
        ∃ ρ : PartialRun (A.toTA hw),
          (m : ℝ≥0) < ρ.curTime ∧ ρ.curTime < ((m + 1 : ℕ) : ℝ≥0) ∧
          ρ.IsCompatibleUpTo hw σ m j ∧ ρ.curConfig.loc = u.loc ∧
          regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
          (u.sp = true ↔ ρ.isPrivate)) := by
    intro m hpre
    have hpost : ∀ u, stratPostSet A hw σ m u = true →
        ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (m : ℝ≥0) ∧
          ρ.IsCompatibleUpTo hw σ m 0 ∧ ρ.curConfig.loc = u.loc ∧
          regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
          (u.sp = true ↔ ρ.isPrivate) := by
      refine closeDiscrete_ind hL (actSetToPred (σ.atNat m)) (stratPreSet A hw σ m) _ hpre ?_
      intro u v ⟨ρ, htm, hcomp, hloc, hreg, hsp⟩ hedge
      have hedge' : discreteEdge A (actSetToPred (σ.atNat m))
          ⟨u.sp, ρ.curConfig.loc, regionOf A.maxConst ρ.curConfig.val ρ.curTime⟩ v = true := by
        simpa [hloc, hreg] using hedge
      obtain ⟨hnonfin, e, s₂, hdisc, hact, hs₂_loc, hs₂_reg, hv_sp⟩ :=
        edge_to_concrete_discrete hw _ hedge'
      let ρ' := ρ.extendDiscrete hnonfin e s₂ hdisc
      have hact' : ∀ a, e.action = some a → a ∈ σ.atNat m := fun a ha ↦
        (actSetToPred_true_iff (σ.atNat m) a).mp (hact a ha)
      refine ⟨ρ', by rw [ρ.extendDiscrete_curTime]; exact htm,
        ρ.extendDiscrete_isCompatibleUpTo_nat hcomp hnonfin e s₂ hdisc htm hact', hs₂_loc,
        by rw [ρ.extendDiscrete_curTime]; exact hs₂_reg, ?_⟩
      rw [hv_sp, Bool.or_eq_true, hsp, ρ.extendDiscrete_isPrivate, List.contains_eq_mem,
        decide_eq_true_eq]
      rfl
    refine ⟨hpost, ?_⟩
    -- Helper: `closeOpen` preserves the open-interval soundness property for any stage `j`.
    have hcloseOpen : ∀ (j : ℕ) (hj : j < (σ.atOpen m).length) (S : RegionState A → Bool),
        (∀ u, S u = true →
          ∃ ρ : PartialRun (A.toTA hw),
            (m : ℝ≥0) < ρ.curTime ∧ ρ.curTime < ((m + 1 : ℕ) : ℝ≥0) ∧
            ρ.IsCompatibleUpTo hw σ m j ∧ ρ.curConfig.loc = u.loc ∧
            regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
            (u.sp = true ↔ ρ.isPrivate)) →
        ∀ u, closeOpen A hL (actSetToPred ((σ.atOpen m).getD j ∅)) S u = true →
          ∃ ρ : PartialRun (A.toTA hw),
            (m : ℝ≥0) < ρ.curTime ∧ ρ.curTime < ((m + 1 : ℕ) : ℝ≥0) ∧
            ρ.IsCompatibleUpTo hw σ m j ∧ ρ.curConfig.loc = u.loc ∧
            regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
            (u.sp = true ↔ ρ.isPrivate) := by
      intro j hj S hbase
      refine closeOpen_ind hL _ S _ hbase ?_ ?_
      · intro u v ⟨ρ, hlo, hhi, hcomp, hloc, hreg, hsp⟩ hedge
        have hedge' : discreteEdge A (actSetToPred ((σ.atOpen m).getD j ∅))
            ⟨u.sp, ρ.curConfig.loc, regionOf A.maxConst ρ.curConfig.val ρ.curTime⟩ v = true := by
          simpa [hloc, hreg] using hedge
        obtain ⟨hnonfin, e, s₂, hdisc, hact, hs₂_loc, hs₂_reg, hv_sp⟩ :=
          edge_to_concrete_discrete hw _ hedge'
        have hget : (σ.atOpen m).getD j ∅ = (σ.atOpen m)[j] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hact' : ∀ a, e.action = some a → a ∈ (σ.atOpen m)[j] := fun a ha ↦ by
          rw [← hget]; exact (actSetToPred_true_iff _ a).mp (hact a ha)
        refine ⟨ρ.extendDiscrete hnonfin e s₂ hdisc,
          by rw [ρ.extendDiscrete_curTime]; exact hlo,
          by rw [ρ.extendDiscrete_curTime]; exact hhi,
          ρ.extendDiscrete_isCompatibleUpTo_open hj hcomp hnonfin e s₂ hdisc hlo hhi hact',
          hs₂_loc, by rw [ρ.extendDiscrete_curTime]; exact hs₂_reg, ?_⟩
        rw [hv_sp, Bool.or_eq_true, hsp, ρ.extendDiscrete_isPrivate, List.contains_eq_mem,
          decide_eq_true_eq]
        rfl
      · intro u v ⟨ρ, hlo, hhi, hcomp, hloc, hreg, hsp⟩ hdel_e
        simp only [openDelayEdge_def, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hdel_e
        obtain ⟨⟨⟨⟨⟨⟨hnf, hni⟩, hnt⟩, hv_sp⟩, hv_loc⟩, hv_reg⟩, hv_inv⟩ := hdel_e
        have hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final := by
          rw [hloc]; simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
        obtain ⟨d, hd0, hd_reg, hd_fl⟩ := exists_delay_timeSucc A.maxConst ρ.curConfig.val ρ.curTime
        rw [hreg, hnt] at hd_fl
        have hfl_t : Nat.floor ρ.curTime = m := by
          rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ ρ.curTime)]
          exact ⟨hlo.le, by exact_mod_cast hhi⟩
        have hfl_new : Nat.floor (ρ.curTime + d) = m := by simpa [hfl_t] using hd_fl
        have hreg_new : regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d) =
            v.reg := by rw [hd_reg, hreg, hv_reg]
        have hni_new : (regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d)).isInt =
            false := by rw [hd_reg, hreg]; exact timeSucc_isInt_false_of_not_tick u.reg hni hnt
        obtain ⟨hlo', hhi'⟩ := open_bounds_of_floor_and_not_isInt hfl_new hni_new
        have hinv_new : satisfies (shiftVal ρ.curConfig.val d)
            ((A.toTA hw).invariant ρ.curConfig.loc) := by
          have hle : ∀ a ∈ (A.toTA hw).invariant ρ.curConfig.loc, a.bound ≤ A.maxConst :=
            fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw _ ha
          rw [← regionConstraintSat_iff A.maxConst _ (ρ.curTime + d) _ hle,
            hreg_new, hloc, ← hv_loc]
          exact hv_inv
        let c' : Config (A.toTA hw) := ⟨ρ.curConfig.loc, shiftVal ρ.curConfig.val d, hinv_new⟩
        have hstep_d : DelayStep (A.toTA hw) ρ.curConfig d c' := delayStep_iff.mpr ⟨rfl, rfl⟩
        refine ⟨ρ.extendDelay d hnonfin c' hstep_d,
          by rw [ρ.extendDelay_curTime]; exact hlo',
          by rw [ρ.extendDelay_curTime]; exact hhi',
          ρ.extendDelay_isCompatibleUpTo hcomp d hnonfin c' hstep_d
            (Or.inl ⟨rfl, le_rfl, Or.inl hd0⟩),
          by simpa [c', PartialRun.extendDelay, hloc] using hv_loc.symm,
          by rw [ρ.extendDelay_curTime]; exact hreg_new,
          by rw [hv_sp]; exact hsp⟩
    -- Now induct on `j < (σ.atOpen m).length`.
    intro j hj
    induction j with
    | zero =>
      refine hcloseOpen 0 hj (enterOpen A hL (stratPostSet A hw σ m)) ?_
      intro v hv
      simp only [enterOpen_def, List.any_eq_true, Bool.and_eq_true] at hv
      obtain ⟨u, _, hu, he⟩ := hv
      obtain ⟨ρ, htm, hcomp, hloc, hreg, hsp⟩ := hpost u hu
      simp only [enterOpenEdge_def, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨⟨hnf, hint⟩, hv_sp⟩, hv_loc⟩, hv_reg⟩, hv_inv⟩ := he
      have hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final := by
        rw [hloc]; simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
      obtain ⟨d, hd0, hd_reg, hd_fl⟩ := exists_delay_timeSucc A.maxConst ρ.curConfig.val ρ.curTime
      have hnt : tick u.reg = false := by
        have h0 : (u.reg.fracRank (Fin.last A.numClocks)).val = 0 := by
          simpa [RegionCode.isInt_def] using hint
        have hz : u.reg.hasActiveZero = true := by
          simp only [RegionCode.hasActiveZero_def, List.any_eq_true, List.mem_finRange, true_and]
          exact ⟨Fin.last A.numClocks, by simp [RegionCode.isActiveZero_def, h0]⟩
        simp [tick_def, hz]
      rw [hreg, hnt, htm, Nat.floor_natCast] at hd_fl
      have hfl_new : Nat.floor (ρ.curTime + d) = m := by simpa [htm] using hd_fl
      have hreg_new : regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d) = v.reg := by
        rw [hd_reg, hreg, hv_reg]
      have hni_new : (regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d)).isInt =
          false := by rw [hd_reg, hreg]; exact timeSucc_isInt_false_of_isInt u.reg hint
      obtain ⟨hlo', hhi'⟩ := open_bounds_of_floor_and_not_isInt hfl_new hni_new
      have hinv_new : satisfies (shiftVal ρ.curConfig.val d)
          ((A.toTA hw).invariant ρ.curConfig.loc) := by
        have hle : ∀ a ∈ (A.toTA hw).invariant ρ.curConfig.loc, a.bound ≤ A.maxConst :=
          fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw _ ha
        rw [← regionConstraintSat_iff A.maxConst _ (ρ.curTime + d) _ hle, hreg_new, hloc, ← hv_loc]
        exact hv_inv
      let c' : Config (A.toTA hw) := ⟨ρ.curConfig.loc, shiftVal ρ.curConfig.val d, hinv_new⟩
      have hstep_d : DelayStep (A.toTA hw) ρ.curConfig d c' := delayStep_iff.mpr ⟨rfl, rfl⟩
      exact ⟨ρ.extendDelay d hnonfin c' hstep_d,
        by rw [ρ.extendDelay_curTime]; exact hlo',
        by rw [ρ.extendDelay_curTime]; exact hhi',
        ρ.extendDelay_isCompatibleUpTo hcomp d hnonfin c' hstep_d
          (Or.inl ⟨rfl, le_rfl, Or.inl hd0⟩),
        by simpa [c', PartialRun.extendDelay, hloc] using hv_loc.symm,
        by rw [ρ.extendDelay_curTime]; exact hreg_new,
        by rw [hv_sp]; exact hsp⟩
    | succ j ih =>
      refine hcloseOpen (j + 1) hj (advancePos A hL (stratOpenStage A hw σ m j)) ?_
      intro v hv
      simp only [advancePos_def, List.any_eq_true, Bool.and_eq_true] at hv
      obtain ⟨u, _, hu, he⟩ := hv
      obtain ⟨ρ, hlo, hhi, hcomp, hloc, hreg, hsp⟩ := ih (Nat.lt_of_succ_lt hj) u hu
      have hfl_t : Nat.floor ρ.curTime = m := by
        rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ ρ.curTime)]
        exact ⟨hlo.le, by exact_mod_cast hhi⟩
      cases hz : u.reg.hasActiveZero with
      | false =>
        simp only [advancePosEdge_def, hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hnf, hni⟩, hv_sp⟩, hv_loc⟩, hv_reg⟩ := he
        have hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final := by
          rw [hloc]; simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
        obtain ⟨d, hd0, hd_reg, hd_fl⟩ :=
          exists_pos_delay_same_region A.maxConst ρ.curConfig.val ρ.curTime (by rw [hreg]; exact hz)
        have hfl_new : Nat.floor (ρ.curTime + d) = m := by rw [hd_fl, hfl_t]
        have hreg_new : regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d) =
            v.reg := by rw [hd_reg, hreg, hv_reg]
        have hni_new : (regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d)).isInt =
            false := by rw [hd_reg, hreg]; exact hni
        obtain ⟨hlo', hhi'⟩ := open_bounds_of_floor_and_not_isInt hfl_new hni_new
        have hinv_new : satisfies (shiftVal ρ.curConfig.val d)
            ((A.toTA hw).invariant ρ.curConfig.loc) := by
          have hle : ∀ a ∈ (A.toTA hw).invariant ρ.curConfig.loc, a.bound ≤ A.maxConst :=
            fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw _ ha
          rw [← regionConstraintSat_iff A.maxConst _ (ρ.curTime + d) _ hle, hd_reg,
            regionConstraintSat_iff A.maxConst _ ρ.curTime _ hle]
          exact ρ.curConfig.inv
        let c' : Config (A.toTA hw) := ⟨ρ.curConfig.loc, shiftVal ρ.curConfig.val d, hinv_new⟩
        have hstep_d : DelayStep (A.toTA hw) ρ.curConfig d c' := delayStep_iff.mpr ⟨rfl, rfl⟩
        exact ⟨ρ.extendDelay d hnonfin c' hstep_d,
          by rw [ρ.extendDelay_curTime]; exact hlo',
          by rw [ρ.extendDelay_curTime]; exact hhi',
          ρ.extendDelay_isCompatibleUpTo hcomp d hnonfin c' hstep_d
            (Or.inl ⟨rfl, Nat.le_succ j, Or.inl hd0⟩),
          by simpa [c', PartialRun.extendDelay, hloc] using hv_loc.symm,
          by rw [ρ.extendDelay_curTime]; exact hreg_new,
          by rw [hv_sp]; exact hsp⟩
      | true =>
        simp only [advancePosEdge_def, hz, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hnf, hni⟩, hv_sp⟩, hv_loc⟩, hv_reg, hv_inv⟩ := he
        have hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final := by
          rw [hloc]; simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
        obtain ⟨d, hd0, hd_reg, hd_fl⟩ := exists_delay_timeSucc A.maxConst ρ.curConfig.val ρ.curTime
        have hnt : tick u.reg = false := by simp [tick_def, hz]
        rw [hreg, hnt] at hd_fl
        have hfl_new : Nat.floor (ρ.curTime + d) = m := by simpa [hfl_t] using hd_fl
        have hreg_new : regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d) =
            v.reg := by rw [hd_reg, hreg, hv_reg]
        have hni_new : (regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d)).isInt =
            false := by rw [hd_reg, hreg]; exact timeSucc_isInt_false_of_not_tick u.reg hni hnt
        obtain ⟨hlo', hhi'⟩ := open_bounds_of_floor_and_not_isInt hfl_new hni_new
        have hinv_new : satisfies (shiftVal ρ.curConfig.val d)
            ((A.toTA hw).invariant ρ.curConfig.loc) := by
          have hle : ∀ a ∈ (A.toTA hw).invariant ρ.curConfig.loc, a.bound ≤ A.maxConst :=
            fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw _ ha
          rw [← regionConstraintSat_iff A.maxConst _ (ρ.curTime + d) _ hle,
            hreg_new, hloc, ← hv_loc]
          exact hv_inv
        let c' : Config (A.toTA hw) := ⟨ρ.curConfig.loc, shiftVal ρ.curConfig.val d, hinv_new⟩
        have hstep_d : DelayStep (A.toTA hw) ρ.curConfig d c' := delayStep_iff.mpr ⟨rfl, rfl⟩
        exact ⟨ρ.extendDelay d hnonfin c' hstep_d,
          by rw [ρ.extendDelay_curTime]; exact hlo',
          by rw [ρ.extendDelay_curTime]; exact hhi',
          ρ.extendDelay_isCompatibleUpTo hcomp d hnonfin c' hstep_d
            (Or.inl ⟨rfl, Nat.le_succ j, Or.inl hd0⟩),
          by simpa [c', PartialRun.extendDelay, hloc] using hv_loc.symm,
          by rw [ρ.extendDelay_curTime]; exact hreg_new,
          by rw [hv_sp]; exact hsp⟩
  -- Induct on `n` to establish `stratPreSet` at every `n`.
  have hpre_all : ∀ n, ∀ u, stratPreSet A hw σ n u = true →
      ∃ ρ : PartialRun (A.toTA hw), ρ.curTime = (n : ℝ≥0) ∧
        ρ.IsCompatibleUpTo hw σ n 0 ∧ ρ.curConfig.loc = u.loc ∧
        regionOf A.maxConst ρ.curConfig.val ρ.curTime = u.reg ∧
        (u.sp = true ↔ ρ.isPrivate) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [stratPreSet_zero, initSet_def, decide_eq_true_eq] at hu
      subst hu
      refine ⟨PartialRun.init (A.toTA hw), by simp [PartialRun.init, PartialRun.curTime],
        PartialRun.init_isCompatibleUpTo hw σ 0 0, rfl, ?_, ?_⟩
      · have h0 : (PartialRun.init (A.toTA hw)).curTime = 0 := by
          simp [PartialRun.init, PartialRun.curTime]
        rw [h0]
        exact regionOf_zero A.maxConst A.numClocks
      · simp [PartialRun.init, PartialRun.isPrivate, initRegionState_def,
          TimedAutomaton.initConfig_def,
          ConcreteTA.toTA_def]
    | succ n ih =>
      obtain ⟨_, hopen⟩ := hfrom_pre n ih
      intro v hv
      have hlast_lt : (σ.atOpen n).length - 1 < (σ.atOpen n).length :=
        Nat.sub_lt (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) Nat.zero_lt_one
      have hrun_eq := (runOpenList_stratOpenStage_spec hw σ n).1
      change leaveOpen A hL (runOpenList A hL (enterOpen A hL (stratPostSet A hw σ n))
        ((σ.atOpen n).map actSetToPred)).1 v = true at hv
      rw [hrun_eq] at hv
      simp only [leaveOpen_def, List.any_eq_true, Bool.and_eq_true] at hv
      obtain ⟨u, _, hu, he⟩ := hv
      obtain ⟨ρ, hlo, hhi, hcomp, hloc, hreg, hsp⟩ := hopen _ hlast_lt u hu
      simp only [leaveOpenEdge_def, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨⟨⟨hnf, _⟩, htk⟩, hv_sp⟩, hv_loc⟩, hv_reg⟩, hv_inv⟩ := he
      have hnonfin : ρ.curConfig.loc ∉ (A.toTA hw).final := by
        rw [hloc]; simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
      obtain ⟨d, hd0, hd_reg, hd_fl⟩ := exists_delay_timeSucc A.maxConst ρ.curConfig.val ρ.curTime
      have hfl_t : Nat.floor ρ.curTime = n := by
        rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ ρ.curTime)]
        exact ⟨hlo.le, by exact_mod_cast hhi⟩
      rw [hreg, htk, hfl_t] at hd_fl
      have hfl_new : Nat.floor (ρ.curTime + d) = n + 1 := by simpa using hd_fl
      have hint_new : (regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d)).isInt =
          true := by rw [hd_reg, hreg]; exact timeSucc_isInt_true_of_tick u.reg htk
      have htm_new : ρ.curTime + d = ((n + 1 : ℕ) : ℝ≥0) :=
        eq_nat_of_floor_and_isInt hfl_new hint_new
      have hreg_new : regionOf A.maxConst (shiftVal ρ.curConfig.val d) (ρ.curTime + d) = v.reg := by
        rw [hd_reg, hreg, hv_reg]
      have hinv_new : satisfies (shiftVal ρ.curConfig.val d)
          ((A.toTA hw).invariant ρ.curConfig.loc) := by
        have hle : ∀ a ∈ (A.toTA hw).invariant ρ.curConfig.loc, a.bound ≤ A.maxConst :=
          fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw _ ha
        rw [← regionConstraintSat_iff A.maxConst _ (ρ.curTime + d) _ hle, hreg_new, hloc, ← hv_loc]
        exact hv_inv
      let c' : Config (A.toTA hw) := ⟨ρ.curConfig.loc, shiftVal ρ.curConfig.val d, hinv_new⟩
      have hstep_d : DelayStep (A.toTA hw) ρ.curConfig d c' := delayStep_iff.mpr ⟨rfl, rfl⟩
      exact ⟨ρ.extendDelay d hnonfin c' hstep_d,
        by rw [ρ.extendDelay_curTime]; exact htm_new,
        ρ.extendDelay_isCompatibleUpTo hcomp d hnonfin c' hstep_d (Or.inr hhi.le),
        by simpa [c', PartialRun.extendDelay, hloc] using hv_loc.symm,
        by rw [ρ.extendDelay_curTime]; exact hreg_new,
        by rw [hv_sp]; exact hsp⟩
  exact ⟨hpre_all n, hfrom_pre n (hpre_all n)⟩

/-! ### Completeness of strategy-driven region sets -/

/-- Helper: delaying by `d > 0` within `(n, n + 1)` from `stratOpenStage n j` reaches
`stratOpenStage n j'` for any `j ≤ j'`. -/
private lemma delay_open_stage_mono {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) {sp : Bool} {loc : Fin A.numLocs}
    (hnonfin : loc ∉ (A.toTA hw).final) {n : ℕ} {j j' : ℕ} (hjj' : j ≤ j') :
    ∀ {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0},
      stratOpenStage A hw σ n j ⟨sp, loc, regionOf A.maxConst μ t⟩ = true →
      (n : ℝ≥0) < t → t + d < ((n + 1 : ℕ) : ℝ≥0) → (0 < d ∨ j = j') →
      (∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) →
      stratOpenStage A hw σ n j'
        ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) (t + d)⟩ = true := by
  induction hjj' with
  | refl =>
    intro μ t d hS hlo hhi _ hinv
    have hfl_t : Nat.floor t = n := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t)]
      exact ⟨hlo.le, by exact_mod_cast lt_of_le_of_lt le_self_add hhi⟩
    have hfl_td : Nat.floor (t + d) = n := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t + d)]
      exact ⟨le_trans hlo.le le_self_add, by exact_mod_cast hhi⟩
    have hni : (regionOf A.maxConst μ t).isInt = false := by
      rw [Bool.eq_false_iff, ne_eq, regionOf_isInt_iff, nnFract_eq_zero_iff, hfl_t]
      exact hlo.ne'
    cases j with
    | zero =>
      exact delay_inside_open_to_region hw _ _ hnonfin hS hni (hfl_td.trans hfl_t.symm) hinv
    | succ j =>
      exact delay_inside_open_to_region hw _ _ hnonfin hS hni (hfl_td.trans hfl_t.symm) hinv
  | @step k hjk ih =>
    intro μ t d hS hlo hhi hpos_or_eq hinv
    have hd0 : 0 < d := by
      rcases hpos_or_eq with hd0 | heq
      · exact hd0
      · have : j ≤ k := hjk; omega
    let d₁ : ℝ≥0 := d / 2
    have hd₁_pos : 0 < d₁ := half_pos hd0
    have hd₁_add : d₁ + d₁ = d := add_halves d
    have hmid_hi : t + d₁ < ((n + 1 : ℕ) : ℝ≥0) := by
      have : t + d₁ ≤ t + d := add_le_add le_rfl (half_le_self zero_le)
      exact lt_of_le_of_lt this hhi
    have hinv₁ : ∀ d' ≤ d₁, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc) :=
      fun d' hd' ↦ hinv d' (le_trans hd' (half_le_self zero_le))
    have hS_mid := ih hS hlo hmid_hi (Or.inl hd₁_pos) hinv₁
    have hfl_mid : Nat.floor (t + d₁) = n := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t + d₁)]
      exact ⟨le_trans hlo.le le_self_add, by exact_mod_cast hmid_hi⟩
    have hfl_end : Nat.floor ((t + d₁) + d₁) = n := by
      rw [add_assoc, hd₁_add, Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t + d)]
      exact ⟨le_trans hlo.le le_self_add, by exact_mod_cast hhi⟩
    have hni_mid : (regionOf A.maxConst (shiftVal μ d₁) (t + d₁)).isInt = false := by
      rw [Bool.eq_false_iff, ne_eq, regionOf_isInt_iff, nnFract_eq_zero_iff, hfl_mid]
      exact (lt_of_lt_of_le hlo le_self_add).ne'
    have hinv₂ : ∀ d' ≤ d₁,
        satisfies (shiftVal (shiftVal μ d₁) d') ((A.toTA hw).invariant loc) := by
      intro d' hd'
      have hsh : shiftVal (shiftVal μ d₁) d' = shiftVal μ (d₁ + d') := by
        funext c; simp [shiftVal_def, add_assoc]
      rw [hsh]
      exact hinv (d₁ + d') (by rw [← hd₁_add]; exact add_le_add le_rfl hd')
    have hres := delay_advancePos_to_region hw (actSetToPred ((σ.atOpen n).getD (k + 1) ∅))
      (stratOpenStage A hw σ n k) hnonfin hS_mid hni_mid hd₁_pos
      (hfl_end.trans hfl_mid.symm) hinv₂
    have hsh_eq : shiftVal (shiftVal μ d₁) d₁ = shiftVal μ d := by
      funext c; simp only [shiftVal_def, add_assoc, hd₁_add]
    have ht_eq : (t + d₁) + d₁ = t + d := by rw [add_assoc, hd₁_add]
    rw [hsh_eq, ht_eq] at hres
    exact hres

/-- Helper: delaying from integer time `n` by `0 < d < 1` reaches `stratOpenStage n j` for any
`j`. -/
private lemma delay_nat_to_open_stage {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) {sp : Bool} {loc : Fin A.numLocs}
    (hnonfin : loc ∉ (A.toTA hw).final) {n j : ℕ} {μ : Fin A.numClocks → ℝ≥0} {d : ℝ≥0}
    (hS : stratPostSet A hw σ n ⟨sp, loc, regionOf A.maxConst μ n⟩ = true)
    (hd0 : 0 < d) (hd1 : d < 1)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    stratOpenStage A hw σ n j ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) ((n : ℝ≥0) + d)⟩ =
      true := by
  let d₁ : ℝ≥0 := d / 2
  have hd₁_pos : 0 < d₁ := half_pos hd0
  have hd₁_lt1 : d₁ < 1 := lt_of_le_of_lt (half_le_self zero_le) hd1
  have hd₁_add : d₁ + d₁ = d := add_halves d
  have hS0 : stratOpenStage A hw σ n 0
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d₁) ((n : ℝ≥0) + d₁)⟩ = true :=
    delay_enter_open_to_region hw _ _ hnonfin hS hd₁_pos hd₁_lt1
      (fun d' hd' ↦ hinv d' (le_trans hd' (half_le_self zero_le)))
  have hres := delay_open_stage_mono hw σ hnonfin (Nat.zero_le j) hS0
    (lt_add_of_pos_right (n : ℝ≥0) hd₁_pos)
    (by
      rw [add_assoc, hd₁_add]; push_cast
      exact add_lt_add_of_le_of_lt le_rfl hd1)
    (Or.inl hd₁_pos)
    (fun d' hd' ↦ by
      have hsh : shiftVal (shiftVal μ d₁) d' = shiftVal μ (d₁ + d') := by
        funext c; simp [shiftVal_def, add_assoc]
      rw [hsh]; exact hinv (d₁ + d') (by rw [← hd₁_add]; exact add_le_add le_rfl hd'))
  have hsh_eq : shiftVal (shiftVal μ d₁) d₁ = shiftVal μ d := by
    funext c; simp only [shiftVal_def, add_assoc, hd₁_add]
  have ht_eq : ((n : ℝ≥0) + d₁) + d₁ = (n : ℝ≥0) + d := by rw [add_assoc, hd₁_add]
  rw [hsh_eq, ht_eq] at hres
  exact hres

/-- Delaying from `t ∈ (n, n + 1)` to integer time `n + 1` reaches `stratPostSet (n + 1)`. -/
private lemma delay_open_to_next_nat {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) {sp : Bool} {loc : Fin A.numLocs}
    (hnonfin : loc ∉ (A.toTA hw).final) {n j : ℕ}
    (hj : j < (σ.atOpen n).length) {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0}
    (hS : stratOpenStage A hw σ n j ⟨sp, loc, regionOf A.maxConst μ t⟩ = true)
    (hlo : (n : ℝ≥0) < t) (hhi : t < ((n + 1 : ℕ) : ℝ≥0)) (htd : t + d = ((n + 1 : ℕ) : ℝ≥0))
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    stratPostSet A hw σ (n + 1)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) ((n + 1 : ℕ) : ℝ≥0)⟩ = true := by
  have hL := numLocs_pos_of_wellFormed hw
  have hd0 : 0 < d := by
    by_contra h0; push Not at h0
    have hd_eq : d = 0 := le_antisymm h0 zero_le
    rw [hd_eq, add_zero] at htd
    exact hhi.ne htd
  let d₁ : ℝ≥0 := d / 2
  have hd₁_pos : 0 < d₁ := half_pos hd0
  have hd₁_add : d₁ + d₁ = d := add_halves d
  have hmid_hi : t + d₁ < ((n + 1 : ℕ) : ℝ≥0) := by
    rw [← htd, ← hd₁_add, ← add_assoc]
    exact lt_add_of_pos_right _ hd₁_pos
  have hlast_le : j ≤ (σ.atOpen n).length - 1 := by omega
  have hS_last := delay_open_stage_mono hw σ hnonfin hlast_le hS hlo hmid_hi (Or.inl hd₁_pos)
    (fun d' hd' ↦ hinv d' (le_trans hd' (half_le_self zero_le)))
  have hinv₂ : ∀ d' ≤ d₁,
      satisfies (shiftVal (shiftVal μ d₁) d') ((A.toTA hw).invariant loc) := by
    intro d' hd'
    have hsh : shiftVal (shiftVal μ d₁) d' = shiftVal μ (d₁ + d') := by
      funext c; simp [shiftVal_def, add_assoc]
    rw [hsh]; exact hinv (d₁ + d') (by rw [← hd₁_add]; exact add_le_add le_rfl hd')
  have hleave : leaveOpen A hL (stratOpenStage A hw σ n ((σ.atOpen n).length - 1))
      ⟨sp, loc, regionOf A.maxConst (shiftVal (shiftVal μ d₁) d₁) ((n + 1 : ℕ) : ℝ≥0)⟩ = true := by
    cases hk : (σ.atOpen n).length - 1 with
    | zero =>
      rw [hk] at hS_last
      exact delay_leave_open_to_region hw _ _ hnonfin hS_last
        (lt_of_lt_of_le hlo le_self_add) hmid_hi (by rw [add_assoc, hd₁_add]; exact htd) hinv₂
    | succ k' =>
      rw [hk] at hS_last
      exact delay_leave_open_to_region hw _ _ hnonfin hS_last
        (lt_of_lt_of_le hlo le_self_add) hmid_hi (by rw [add_assoc, hd₁_add]; exact htd) hinv₂
  have hsh_eq : shiftVal (shiftVal μ d₁) d₁ = shiftVal μ d := by
    funext c; simp only [shiftVal_def, add_assoc, hd₁_add]
  rw [hsh_eq] at hleave
  have hrun_eq := (runOpenList_stratOpenStage_spec hw σ n).1
  have hpre : stratPreSet A hw σ (n + 1)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) ((n + 1 : ℕ) : ℝ≥0)⟩ = true := by
    change leaveOpen A hL (runOpenList A hL (enterOpen A hL (stratPostSet A hw σ n))
      ((σ.atOpen n).map actSetToPred)).1 _ = true
    rw [hrun_eq]; exact hleave
  exact closeDiscrete_refl hL _ _ hpre

/-- Helper: delaying by `1` from integer time `n` reaches `stratPostSet (n + 1)`. -/
private lemma delay_nat_to_next_nat {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) {sp : Bool} {loc : Fin A.numLocs}
    (hnonfin : loc ∉ (A.toTA hw).final) {n : ℕ} {μ : Fin A.numClocks → ℝ≥0}
    (hS : stratPostSet A hw σ n ⟨sp, loc, regionOf A.maxConst μ n⟩ = true)
    (hinv : ∀ d' ≤ (1 : ℝ≥0), satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    stratPostSet A hw σ (n + 1)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ 1) ((n + 1 : ℕ) : ℝ≥0)⟩ = true := by
  have hhalf_pos : (0 : ℝ≥0) < (1 : ℝ≥0) / 2 := half_pos one_pos
  have hhalf_lt1 : (1 : ℝ≥0) / 2 < 1 := half_lt_self one_pos
  have hhalf_add : (1 : ℝ≥0) / 2 + (1 : ℝ≥0) / 2 = 1 := add_halves 1
  have hS0 := delay_nat_to_open_stage hw σ hnonfin (j := 0) hS hhalf_pos hhalf_lt1
    (fun d' hd' ↦ hinv d' (le_trans hd' (half_le_self zero_le)))
  have h0lt : 0 < (σ.atOpen n).length := List.length_pos_of_ne_nil (σ.atOpen_nonempty n)
  have hres := delay_open_to_next_nat hw σ hnonfin h0lt hS0
    (lt_add_of_pos_right (n : ℝ≥0) hhalf_pos)
    (by push_cast; exact add_lt_add_of_le_of_lt le_rfl hhalf_lt1)
    (by rw [add_assoc, hhalf_add]; push_cast; rfl)
    (fun d' hd' ↦ by
      have hsh : shiftVal (shiftVal μ ((1 : ℝ≥0) / 2)) d' = shiftVal μ ((1 : ℝ≥0) / 2 + d') := by
        funext c; simp [shiftVal_def, add_assoc]
      rw [hsh]
      exact hinv _ (le_trans (add_le_add le_rfl hd') hhalf_add.le))
  have hsh_eq : shiftVal (shiftVal μ ((1 : ℝ≥0) / 2)) ((1 : ℝ≥0) / 2) = shiftVal μ 1 := by
    funext c; dsimp only [shiftVal_def]; rw [add_assoc, hhalf_add]
  rw [hsh_eq] at hres
  exact hres

/-- Unified membership predicate at time `t` with optional open-interval stage `j`. -/
private def inStratAt {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (t : ℝ≥0) (j : ℕ) (u : RegionState A) : Prop :=
  (∀ n : ℕ, t = (n : ℝ≥0) → stratPostSet A hw σ n u = true) ∧
  (∀ n : ℕ, (n : ℝ≥0) < t → t < ((n + 1 : ℕ) : ℝ≥0) →
    j < (σ.atOpen n).length → stratOpenStage A hw σ n j u = true)

/-- Any valid concrete delay from a non-final state in `inStratAt t j` lands in
`inStratAt (t + d) j'` whenever `⌊t + d⌋ > ⌊t⌋`, `t ∈ ℕ`, or `j ≤ j'` with `0 < d ∨ j = j'`. -/
private lemma stratSets_delay_closed {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) {sp : Bool} {loc : Fin A.numLocs}
    (hnonfin : loc ∉ (A.toTA hw).final) :
    ∀ (gap : ℕ) {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0} {j j' : ℕ},
      Nat.floor (t + d) - Nat.floor t = gap →
      (∀ m : ℕ, (m : ℝ≥0) < t → t < ((m + 1 : ℕ) : ℝ≥0) → j < (σ.atOpen m).length) →
      inStratAt hw σ t j ⟨sp, loc, regionOf A.maxConst μ t⟩ →
      (Nat.floor t < Nat.floor (t + d) ∨ t = (Nat.floor t : ℝ≥0) ∨
        (j ≤ j' ∧ (0 < d ∨ j = j'))) →
      (∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) →
      inStratAt hw σ (t + d) j' ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) (t + d)⟩ := by
  intro gap
  induction gap with
  | zero =>
    intro μ t d j j' hgap _ hS hcond hinv
    have hfl_le : Nat.floor t ≤ Nat.floor (t + d) := Nat.floor_mono le_self_add
    have hfl_eq : Nat.floor (t + d) = Nat.floor t := by omega
    set n := Nat.floor t
    have hle_t : (n : ℝ≥0) ≤ t := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t)
    have hlt_td : t + d < ((n + 1 : ℕ) : ℝ≥0) := by
      have := Nat.lt_floor_add_one (t + d)
      rw [hfl_eq] at this; exact_mod_cast this
    constructor
    · intro m hm
      have hmn : m = n := by
        have := congrArg Nat.floor hm; rw [Nat.floor_natCast] at this; omega
      subst hmn
      have hd0 : d = 0 := by
        have h1 : t + d = (n : ℝ≥0) := hm
        have h2 : (n : ℝ≥0) ≤ t := hle_t
        have : d ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact not_lt_of_ge h2 (lt_of_lt_of_le (lt_add_of_pos_right t hpos) h1.le)
        exact le_antisymm this zero_le
      have ht_eq : t = (n : ℝ≥0) := by simpa [hd0] using hm
      have hsh0 : shiftVal μ d = μ := by funext c; simp [shiftVal_def, hd0]
      rw [hsh0, hd0, add_zero]
      exact hS.1 n ht_eq
    · intro m hlo hhi hj'
      have hmn : m = n := by
        have hfl_m : Nat.floor (t + d) = m := by
          rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t + d)]
          exact ⟨hlo.le, by exact_mod_cast hhi⟩
        omega
      subst hmn
      rcases eq_or_lt_of_le hle_t with ht_eq | ht_lt
      · have hd0 : 0 < d := by
          by_contra h0; push Not at h0
          have hd_eq : d = 0 := le_antisymm h0 zero_le
          rw [hd_eq, add_zero, ← ht_eq] at hlo
          exact lt_irrefl _ hlo
        have hd1 : d < 1 := by
          rw [← ht_eq] at hhi; push_cast at hhi
          exact lt_of_add_lt_add_left hhi
        have hS_n : stratPostSet A hw σ n ⟨sp, loc, regionOf A.maxConst μ n⟩ = true := by
          rw [ht_eq]; exact hS.1 n ht_eq.symm
        have hres := delay_nat_to_open_stage hw σ hnonfin (j := j') hS_n hd0 hd1 hinv
        simpa [← ht_eq] using hres
      · have hjj' : j ≤ j' ∧ (0 < d ∨ j = j') := by
          rcases hcond with hgt | heq | hok
          · omega
          · exact absurd heq ht_lt.ne'
          · exact hok
        have hj_lt : j < (σ.atOpen n).length := lt_of_le_of_lt hjj'.1 hj'
        exact delay_open_stage_mono hw σ hnonfin hjj'.1
          (hS.2 n ht_lt (lt_of_le_of_lt le_self_add hhi) hj_lt) ht_lt hhi hjj'.2 hinv
  | succ gap ih =>
    intro μ t d j j' hgap hj_bd hS _ hinv
    set n := Nat.floor t
    have hfl_gt : n + 1 ≤ Nat.floor (t + d) := by omega
    have hle_t : (n : ℝ≥0) ≤ t := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t)
    have hlt_t : t < ((n + 1 : ℕ) : ℝ≥0) := by
      have := Nat.lt_floor_add_one t; exact_mod_cast this
    have hle_td : ((n + 1 : ℕ) : ℝ≥0) ≤ t + d :=
      le_trans (by exact_mod_cast hfl_gt) (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t + d))
    let d₁ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) - t
    let d₂ : ℝ≥0 := (t + d) - ((n + 1 : ℕ) : ℝ≥0)
    have hd₁_eq : t + d₁ = ((n + 1 : ℕ) : ℝ≥0) := add_tsub_cancel_of_le hlt_t.le
    have hd_split : d₁ + d₂ = d := by
      have h1 : t + (d₁ + d₂) = t + d := by
        rw [← add_assoc, hd₁_eq, add_tsub_cancel_of_le hle_td]
      exact add_left_cancel h1
    have hd₁_le : d₁ ≤ d := by rw [← hd_split]; exact le_self_add
    have hinv₁ : ∀ d' ≤ d₁, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc) :=
      fun d' hd' ↦ hinv d' (le_trans hd' hd₁_le)
    have hpost_next : stratPostSet A hw σ (n + 1)
        ⟨sp, loc, regionOf A.maxConst (shiftVal μ d₁) ((n + 1 : ℕ) : ℝ≥0)⟩ = true := by
      rcases eq_or_lt_of_le hle_t with ht_eq | ht_lt
      · have hd₁_one : d₁ = 1 := by
          have : (n : ℝ≥0) + d₁ = (n : ℝ≥0) + 1 := by simpa [ht_eq, Nat.cast_succ] using hd₁_eq
          exact add_left_cancel this
        rw [hd₁_one]
        have hS_n : stratPostSet A hw σ n ⟨sp, loc, regionOf A.maxConst μ (n : ℝ≥0)⟩ = true := by
          rw [ht_eq]; exact hS.1 n ht_eq.symm
        exact delay_nat_to_next_nat hw σ hnonfin hS_n
          (fun d' hd' ↦ hinv₁ d' (by rw [hd₁_one]; exact hd'))
      · have hj_lt : j < (σ.atOpen n).length := hj_bd n ht_lt hlt_t
        exact delay_open_to_next_nat hw σ hnonfin hj_lt (hS.2 n ht_lt hlt_t hj_lt)
          ht_lt hlt_t hd₁_eq hinv₁
    have hnext_in : inStratAt hw σ ((n + 1 : ℕ) : ℝ≥0) 0
        ⟨sp, loc, regionOf A.maxConst (shiftVal μ d₁) ((n + 1 : ℕ) : ℝ≥0)⟩ := by
      refine ⟨fun m hm ↦ ?_, fun m hlo hhi _ ↦ ?_⟩
      · have hmn : n + 1 = m := by exact_mod_cast hm
        subst hmn; exact hpost_next
      · exfalso
        have h1 : m < n + 1 := by exact_mod_cast hlo
        have h2 : n + 1 < m + 1 := by exact_mod_cast hhi
        omega
    have hnext_bd : ∀ m : ℕ, (m : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) →
        ((n + 1 : ℕ) : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) → 0 < (σ.atOpen m).length := by
      intro m hlo hhi; exfalso
      have h1 : m < n + 1 := by exact_mod_cast hlo
      have h2 : n + 1 < m + 1 := by exact_mod_cast hhi
      omega
    have hfl_next : Nat.floor (((n + 1 : ℕ) : ℝ≥0) + d₂) -
        Nat.floor ((n + 1 : ℕ) : ℝ≥0) = gap := by
      rw [Nat.floor_natCast, ← hd₁_eq, add_assoc, hd_split]; omega
    have hinv₂ : ∀ d' ≤ d₂,
        satisfies (shiftVal (shiftVal μ d₁) d') ((A.toTA hw).invariant loc) := by
      intro d' hd'
      have hsh : shiftVal (shiftVal μ d₁) d' = shiftVal μ (d₁ + d') := by
        funext c; simp [shiftVal_def, add_assoc]
      rw [hsh]; exact hinv (d₁ + d') (by rw [← hd_split]; exact add_le_add le_rfl hd')
    have hres := ih (j' := j') hfl_next hnext_bd hnext_in
      (Or.inr (Or.inl (by rw [Nat.floor_natCast]))) hinv₂
    have hsh_eq : shiftVal (shiftVal μ d₁) d₂ = shiftVal μ d := by
      funext c; simp only [shiftVal_def, add_assoc, hd_split]
    have ht_eq : ((n + 1 : ℕ) : ℝ≥0) + d₂ = t + d := by rw [← hd₁_eq, add_assoc, hd_split]
    rw [hsh_eq, ht_eq] at hres
    exact hres

/-- **Completeness of `stratPostSet` and `stratOpenStage`**: every `σ`-compatible run `ρ` of
`A.toTA hw` reaches a final state in `stratPostSet A hw σ n` (if `ρ.duration = n`) or in
`stratOpenStage A hw σ n j` for some `j < (σ.atOpen n).length` (if `ρ.duration ∈ (n, n + 1)`). -/
theorem stratSets_complete {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (ρ : Run (A.toTA hw))
    (hcomp : ρ.IsCompatible σ) :
    (∀ n : ℕ, ρ.duration = (n : ℝ≥0) →
      ∃ u : RegionState A, stratPostSet A hw σ n u = true ∧
        u.loc = (ρ.configs (Fin.last ρ.len)).loc ∧
        (u.sp = true ↔ ρ.isPrivate)) ∧
    (∀ n : ℕ, (n : ℝ≥0) < ρ.duration → ρ.duration < ((n + 1 : ℕ) : ℝ≥0) →
      ∃ j < (σ.atOpen n).length, ∃ u : RegionState A,
        stratOpenStage A hw σ n j u = true ∧
        u.loc = (ρ.configs (Fin.last ρ.len)).loc ∧
        (u.sp = true ↔ ρ.isPrivate)) := by
  classical
  have hL := numLocs_pos_of_wellFormed hw
  obtain ⟨hnat, hopen⟩ := (Run.isCompatible_iff_exists_monotone σ ρ).mp hcomp
  choose idx hidx_mono hidx_act using hopen
  let T : ∀ k ≤ ρ.len, ℝ≥0 := fun k _ ↦
    ∑ i : Fin ρ.len, if i.val < k then ρ.delays i else 0
  let P : ∀ k ≤ ρ.len, Bool := fun k _ ↦
    decide (∃ i : Fin (ρ.len + 1), i.val ≤ k ∧ (ρ.configs i).loc ∈ (A.toTA hw).priv)
  have hT_last : T ρ.len le_rfl = ρ.duration := by
    simp only [T, Run.duration_def]
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  have hT_succ : ∀ (k : ℕ) (hk : k < ρ.len),
      T (k + 1) hk = T k (Nat.le_of_lt hk) + ρ.delays ⟨k, hk⟩ := by
    intro k hk
    have hsplit : ∀ i : Fin ρ.len,
        (if i.val < k + 1 then ρ.delays i else 0) =
        (if i.val < k then ρ.delays i else 0) + (if i = ⟨k, hk⟩ then ρ.delays i else 0) := by
      intro i
      by_cases hlt : i.val < k
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : i.val = k
        · have hfeq : i = ⟨k, hk⟩ := Fin.ext heq
          simp [hfeq]
        · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
          have hnot : ¬ i.val < k + 1 := by omega
          simp [hlt, hnot, hne]
    simp only [T]
    rw [Finset.sum_congr rfl (fun i _ ↦ hsplit i), Finset.sum_add_distrib]
    simp
  have hT_eq_trans : ∀ (k : ℕ) (hk : k < ρ.len),
      T (k + 1) hk = ρ.transitionTime ⟨k, hk⟩ := by
    intro k hk
    simp only [T, Run.transitionTime_def]
    apply Finset.sum_congr rfl; intro i _; simp
  have hT_mono : ∀ (i : Fin ρ.len) (k : ℕ) (hk : k ≤ ρ.len),
      i.val < k → ρ.transitionTime i ≤ T k hk := by
    intro i k hk hik
    simp only [Run.transitionTime_def, T]
    apply Finset.sum_le_sum; intro m _
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  have hind : ∀ (k : ℕ) (hk : k ≤ ρ.len),
      ∃ j : ℕ,
        (∀ m : ℕ, (m : ℝ≥0) < T k hk → T k hk < ((m + 1 : ℕ) : ℝ≥0) →
          j < (σ.atOpen m).length) ∧
        inStratAt hw σ (T k hk) j
          ⟨P k hk, (ρ.configs ⟨k, Nat.lt_succ_of_le hk⟩).loc,
            regionOf A.maxConst (ρ.configs ⟨k, Nat.lt_succ_of_le hk⟩).val (T k hk)⟩ ∧
        (∀ (m : ℕ) (i : Fin ρ.len), i.val < k →
          ∀ (hlo : (m : ℝ≥0) < ρ.transitionTime i)
            (hhi : ρ.transitionTime i < ((m + 1 : ℕ) : ℝ≥0)),
            (m : ℝ≥0) < T k hk → T k hk < ((m + 1 : ℕ) : ℝ≥0) →
            (idx m ⟨i, hlo, hhi⟩).val ≤ j ∧
            (ρ.transitionTime i = T k hk → (idx m ⟨i, hlo, hhi⟩).val = j)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hT0 : T 0 hk = 0 := by simp [T]
      refine ⟨0, ?_, ?_, fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      · intro m hlo; rw [hT0] at hlo; exfalso; exact not_lt_of_ge zero_le hlo
      · constructor
        · intro m hm
          rw [hT0] at hm
          have hm0 : m = 0 := by exact_mod_cast hm.symm
          subst hm0
          have hc0 : ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩ = (A.toTA hw).initConfig := ρ.init_eq
          have hP0 : P 0 hk = A.privLocs.contains A.initLoc := by
            apply Bool.eq_iff_iff.mpr
            simp only [P, decide_eq_true_eq, List.contains_eq_mem]
            constructor
            · rintro ⟨i, hi, hpriv⟩
              have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
              subst hi0; rw [ρ.init_eq] at hpriv; exact hpriv
            · intro hpriv
              exact ⟨0, le_rfl, by rw [ρ.init_eq]; exact hpriv⟩
          have hinit : stratPreSet A hw σ 0
              ⟨P 0 hk, (ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩).loc,
                regionOf A.maxConst (ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩).val (T 0 hk)⟩ = true := by
            simp only [stratPreSet_zero, initSet_def, decide_eq_true_eq]
            refine RegionState.ext hP0 ?_ ?_
            · rw [hc0]; rfl
            · rw [hc0, hT0]; exact regionOf_zero A.maxConst A.numClocks
          exact closeDiscrete_refl hL _ _ hinit
        · intro m hlo; rw [hT0] at hlo; exfalso; exact not_lt_of_ge zero_le hlo
    | succ k ih =>
      intro hk
      have hk_lt : k < ρ.len := hk
      have hk_le : k ≤ ρ.len := Nat.le_of_lt hk_lt
      obtain ⟨j_prev, hj_prev_lt, hS_prev, hidx_prev⟩ := ih hk_le
      have hstep := ρ.steps ⟨k, hk_lt⟩
      obtain ⟨c_mid, hdel, hdisc⟩ := hstep
      have hnonfin : (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).loc ∉ (A.toTA hw).final :=
        ρ.nonfinal_init ⟨k, hk_lt⟩
      have hT_eq : T (k + 1) hk = T k hk_le + ρ.delays ⟨k, hk_lt⟩ := hT_succ k hk_lt
      have hT_tr : T (k + 1) hk = ρ.transitionTime ⟨k, hk_lt⟩ := hT_eq_trans k hk_lt
      -- Determine the target slot `j_next` at `T (k + 1)`:
      -- if `T (k + 1) ∈ (m, m + 1)`, set `j_next := (idx m ⟨⟨k, hk_lt⟩, hlo, hhi⟩).val`; else `0`.
      let m_cur : ℕ := Nat.floor (T (k + 1) hk)
      by_cases hopen_now : (m_cur : ℝ≥0) < T (k + 1) hk ∧ T (k + 1) hk < ((m_cur + 1 : ℕ) : ℝ≥0)
      · let j_next : ℕ := (idx m_cur ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩).val
        have hj_next_lt : j_next < (σ.atOpen m_cur).length := (idx m_cur _).isLt
        -- Check delay condition for `stratSets_delay_closed`:
        have hdel_cond : Nat.floor (T k hk_le) < Nat.floor (T k hk_le + ρ.delays ⟨k, hk_lt⟩) ∨
            T k hk_le = (Nat.floor (T k hk_le) : ℝ≥0) ∨
            (j_prev ≤ j_next ∧ (0 < ρ.delays ⟨k, hk_lt⟩ ∨ j_prev = j_next)) := by
          by_cases hfl_lt : Nat.floor (T k hk_le) < Nat.floor (T k hk_le + ρ.delays ⟨k, hk_lt⟩)
          · exact Or.inl hfl_lt
          · have hfl_eq : Nat.floor (T k hk_le) = m_cur := by
              have hle := Nat.floor_mono (le_self_add : T k hk_le ≤ T k hk_le + ρ.delays ⟨k, hk_lt⟩)
              rw [← hT_eq] at hfl_lt hle; omega
            by_cases hnat_prev : T k hk_le = (Nat.floor (T k hk_le) : ℝ≥0)
            · exact Or.inr (Or.inl hnat_prev)
            · right; right
              have hlo_prev : (m_cur : ℝ≥0) < T k hk_le := by
                have hle := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ T k hk_le)
                rw [hfl_eq] at hle hnat_prev
                exact lt_of_le_of_ne hle (Ne.symm hnat_prev)
              have hhi_prev : T k hk_le < ((m_cur + 1 : ℕ) : ℝ≥0) := by
                have := Nat.lt_floor_add_one (T k hk_le)
                rw [hfl_eq] at this; exact_mod_cast this
              -- Notice `k > 0` because `T 0 = 0 < m_cur` or `0 = 0` contradicts `hlo_prev`!
              have hk_pos : 0 < k := by
                by_contra hk0; push Not at hk0
                have hkeq : k = 0 := Nat.eq_zero_of_le_zero hk0
                subst hkeq; simp [T] at hlo_prev
              -- Wait: what if `j_prev` came from a transition at time `≤ T k`?
              -- Actually `j_prev` could be strictly greater than `j_next` ONLY IF no transition had
              -- time `T k`? NO! Look at how `j_prev` is chosen in our `succ` step:
              -- every `k > 0` has `T k = ρ.transitionTime ⟨k - 1, _⟩`!
              have hprev_tr : ρ.transitionTime ⟨k - 1, by omega⟩ = T k hk_le := by
                have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
                have := hT_eq_trans (k - 1) (by omega)
                simpa [hsub] using this.symm
              have hprev_eq := (hidx_prev m_cur ⟨k - 1, by omega⟩ (by dsimp; omega)
                (hprev_tr.symm ▸ hlo_prev) (hprev_tr.symm ▸ hhi_prev) hlo_prev hhi_prev).2 hprev_tr
              have hle_j : j_prev ≤ j_next := by
                rw [← hprev_eq]
                exact hidx_mono m_cur
                  ⟨⟨k - 1, by omega⟩, hprev_tr.symm ▸ hlo_prev, hprev_tr.symm ▸ hhi_prev⟩
                  ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩
                  (by rw [hprev_tr, ← hT_tr, hT_eq]; exact le_self_add)
              refine ⟨hle_j, ?_⟩
              by_cases hd0 : 0 < ρ.delays ⟨k, hk_lt⟩
              · exact Or.inl hd0
              · right
                have hd_eq : ρ.delays ⟨k, hk_lt⟩ = 0 :=
                  le_antisymm (not_lt.mp hd0) zero_le
                have hteq : ρ.transitionTime ⟨k, hk_lt⟩ = ρ.transitionTime ⟨k - 1, by omega⟩ := by
                  rw [← hT_tr, hT_eq, hd_eq, add_zero, hprev_tr]
                have hge_j : j_next ≤ j_prev := by
                  rw [← hprev_eq]
                  exact hidx_mono m_cur
                    ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩
                    ⟨⟨k - 1, by omega⟩, hprev_tr.symm ▸ hlo_prev, hprev_tr.symm ▸ hhi_prev⟩
                    hteq.le
                exact le_antisymm hle_j hge_j
        have hmid_in :=
          stratSets_delay_closed hw σ hnonfin _ rfl hj_prev_lt hS_prev hdel_cond hdel.2.2
        have hmid_eq : regionOf A.maxConst c_mid.val (T (k + 1) hk) =
            regionOf A.maxConst (shiftVal (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val
              (ρ.delays ⟨k, hk_lt⟩)) (T k hk_le + ρ.delays ⟨k, hk_lt⟩) := by
          rw [hdel.2.1, hT_eq]; rfl
        have hmid_loc : c_mid.loc = (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).loc := hdel.1
        have hS_mid : stratOpenStage A hw σ m_cur j_next
            ⟨P k hk_le, c_mid.loc, regionOf A.maxConst c_mid.val (T (k + 1) hk)⟩ = true := by
          rw [hmid_loc, hmid_eq]
          exact hmid_in.2 m_cur (hT_eq ▸ hopen_now.1) (hT_eq ▸ hopen_now.2) hj_next_lt
        have hact_edge : ∀ a, (ρ.edges ⟨k, hk_lt⟩).action = some a →
            actSetToPred ((σ.atOpen m_cur).getD j_next ∅) a.val = true := by
          intro a ha
          have hget : (σ.atOpen m_cur).getD j_next ∅ = (σ.atOpen m_cur)[j_next] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_next_lt]
          rw [hget, actSetToPred_true_iff]
          exact hidx_act m_cur ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩ a ha
        have hde := concrete_discrete_to_edge hw (actSetToPred ((σ.atOpen m_cur).getD j_next ∅))
          (t := T (k + 1) hk) (sp₁ := P k hk_le) (by rw [hmid_loc]; exact hnonfin) hdisc hact_edge
        have hP_next : P (k + 1) hk = (P k hk_le ||
            A.privLocs.contains (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc.val) := by
          apply Bool.eq_iff_iff.mpr
          simp only [P, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem]
          constructor
          · rintro ⟨i, hi, hpriv⟩
            rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · right
              have hfi : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
              rw [← hfi]; exact hpriv
            · left; exact ⟨i, Nat.lt_succ_iff.mp hlt, hpriv⟩
          · rintro (⟨i, hi, hpriv⟩ | hpriv)
            · exact ⟨i, Nat.le_succ_of_le hi, hpriv⟩
            · exact ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, le_rfl, hpriv⟩
        have hstep_open : stratOpenStage A hw σ m_cur j_next
            ⟨P (k + 1) hk, (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc,
              regionOf A.maxConst (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (T (k + 1) hk)⟩ =
            true := by
          rw [hP_next]
          cases hj0 : j_next with
          | zero =>
            rw [hj0] at hS_mid hde
            exact closeOpen_step_discrete hL _ _ hS_mid hde
          | succ j' =>
            rw [hj0] at hS_mid hde
            exact closeOpen_step_discrete hL _ _ hS_mid hde
        refine ⟨j_next, ?_, ?_, ?_⟩
        · intro m hlo hhi
          have hmn : m = m_cur := by
            have h1 : m < m_cur + 1 := by exact_mod_cast lt_trans hlo hopen_now.2
            have h2 : m_cur < m + 1 := by exact_mod_cast lt_trans hopen_now.1 hhi
            omega
          subst hmn; exact hj_next_lt
        · constructor
          · intro m hm
            exfalso
            rw [hm] at hopen_now
            have h1 : m_cur < m := by exact_mod_cast hopen_now.1
            have h2 : m < m_cur + 1 := by exact_mod_cast hopen_now.2
            omega
          · intro m hlo hhi _
            have hmn : m = m_cur := by
              have h1 : m < m_cur + 1 := by exact_mod_cast lt_trans hlo hopen_now.2
              have h2 : m_cur < m + 1 := by exact_mod_cast lt_trans hopen_now.1 hhi
              omega
            subst hmn; exact hstep_open
        · intro m i hi hlo hhi hloT hhiT
          have hmn : m = m_cur := by
            have h1 : m < m_cur + 1 := by exact_mod_cast lt_trans hloT hopen_now.2
            have h2 : m_cur < m + 1 := by exact_mod_cast lt_trans hopen_now.1 hhiT
            omega
          subst hmn
          have hle_t : ρ.transitionTime i ≤ ρ.transitionTime ⟨k, hk_lt⟩ := by
            rw [← hT_tr]; exact hT_mono i (k + 1) hk hi
          have hle_idx : (idx m_cur ⟨i, hlo, hhi⟩).val ≤ j_next :=
            hidx_mono m_cur ⟨i, hlo, hhi⟩
              ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩ hle_t
          refine ⟨hle_idx, fun hteq ↦ ?_⟩
          have hge_idx : j_next ≤ (idx m_cur ⟨i, hlo, hhi⟩).val :=
            hidx_mono m_cur ⟨⟨k, hk_lt⟩, hT_tr ▸ hopen_now.1, hT_tr ▸ hopen_now.2⟩
              ⟨i, hlo, hhi⟩ (by rw [← hT_tr, hteq])
          exact le_antisymm hle_idx hge_idx
      · -- Integer time: `T (k + 1) hk = m_cur`!
        have hnat_now : T (k + 1) hk = (m_cur : ℝ≥0) := by
          have hle := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ T (k + 1) hk)
          have hlt : T (k + 1) hk < ((m_cur + 1 : ℕ) : ℝ≥0) := by
            have := Nat.lt_floor_add_one (T (k + 1) hk); exact_mod_cast this
          rcases eq_or_lt_of_le hle with heq | hgt
          · exact heq.symm
          · exact (hopen_now ⟨hgt, hlt⟩).elim
        have hdel_cond : Nat.floor (T k hk_le) < Nat.floor (T k hk_le + ρ.delays ⟨k, hk_lt⟩) ∨
            T k hk_le = (Nat.floor (T k hk_le) : ℝ≥0) ∨
            (j_prev ≤ 0 ∧ (0 < ρ.delays ⟨k, hk_lt⟩ ∨ j_prev = 0)) := by
          by_cases hfl_lt : Nat.floor (T k hk_le) < Nat.floor (T k hk_le + ρ.delays ⟨k, hk_lt⟩)
          · exact Or.inl hfl_lt
          · right; left
            have hfl_eq : Nat.floor (T k hk_le) = m_cur := by
              have hle := Nat.floor_mono (le_self_add : T k hk_le ≤ T k hk_le + ρ.delays ⟨k, hk_lt⟩)
              rw [← hT_eq] at hfl_lt hle; omega
            have hle1 : (m_cur : ℝ≥0) ≤ T k hk_le := hfl_eq ▸ Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ _)
            have hle2 : T k hk_le ≤ (m_cur : ℝ≥0) := by
              rw [← hnat_now, hT_eq]; exact le_self_add
            rw [hfl_eq]; exact le_antisymm hle2 hle1
        have hmid_in :=
          stratSets_delay_closed hw σ hnonfin _ rfl hj_prev_lt hS_prev hdel_cond hdel.2.2
        have hmid_eq : regionOf A.maxConst c_mid.val (T (k + 1) hk) =
            regionOf A.maxConst (shiftVal (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val
              (ρ.delays ⟨k, hk_lt⟩)) (T k hk_le + ρ.delays ⟨k, hk_lt⟩) := by
          rw [hdel.2.1, hT_eq]; rfl
        have hmid_loc : c_mid.loc = (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).loc := hdel.1
        have hS_mid : stratPostSet A hw σ m_cur
            ⟨P k hk_le, c_mid.loc, regionOf A.maxConst c_mid.val (T (k + 1) hk)⟩ = true := by
          rw [hmid_loc, hmid_eq]
          exact hmid_in.1 m_cur (hT_eq.symm.trans hnat_now)
        have hact_edge : ∀ a, (ρ.edges ⟨k, hk_lt⟩).action = some a →
            actSetToPred (σ.atNat m_cur) a.val = true := fun a ha ↦
          (actSetToPred_true_iff _ a).mpr (hnat ⟨k, hk_lt⟩ a m_cur ha (by rw [← hT_tr, hnat_now]))
        have hde := concrete_discrete_to_edge hw (actSetToPred (σ.atNat m_cur))
          (t := T (k + 1) hk) (sp₁ := P k hk_le) (by rw [hmid_loc]; exact hnonfin) hdisc hact_edge
        have hP_next : P (k + 1) hk = (P k hk_le ||
            A.privLocs.contains (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc.val) := by
          apply Bool.eq_iff_iff.mpr
          simp only [P, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem]
          constructor
          · rintro ⟨i, hi, hpriv⟩
            rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · right
              have hfi : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
              rw [← hfi]; exact hpriv
            · left; exact ⟨i, Nat.lt_succ_iff.mp hlt, hpriv⟩
          · rintro (⟨i, hi, hpriv⟩ | hpriv)
            · exact ⟨i, Nat.le_succ_of_le hi, hpriv⟩
            · exact ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, le_rfl, hpriv⟩
        have hstep_nat : stratPostSet A hw σ m_cur
            ⟨P (k + 1) hk, (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc,
              regionOf A.maxConst (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (T (k + 1) hk)⟩ =
            true := by
          rw [hP_next]; exact closeDiscrete_step hL _ _ hS_mid hde
        have hnot_open : ∀ m : ℕ,
          (m : ℝ≥0) < T (k + 1) hk → T (k + 1) hk < (m + 1 : ℕ) → False := by
          intro m hlo hhi; rw [hnat_now] at hlo hhi
          have h1 : m < m_cur := by exact_mod_cast hlo
          have h2 : m_cur < m + 1 := by exact_mod_cast hhi
          omega
        refine ⟨0, fun m hlo hhi ↦ (hnot_open m hlo hhi).elim,
          ⟨fun m hm ↦ ?_, fun m hlo hhi ↦ (hnot_open m hlo hhi).elim⟩,
          fun m _ _ _ _ hloT hhiT ↦ (hnot_open m hloT hhiT).elim⟩
        rw [hnat_now] at hm; have hmn : m_cur = m := by exact_mod_cast hm
        subst hmn; exact hstep_nat
  -- Specialize `hind` to `k = ρ.len`!
  obtain ⟨j, hj_lt, hS_end, _⟩ := hind ρ.len le_rfl
  have hP_end : P ρ.len le_rfl = true ↔ ρ.isPrivate := by
    simp only [P, Run.isPrivate_def, decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, hpriv⟩; exact ⟨i, hpriv⟩
    · rintro ⟨i, hpriv⟩; exact ⟨i, Nat.lt_succ_iff.mp i.isLt, hpriv⟩
  refine ⟨fun n hn ↦ ?_, fun n hlo hhi ↦ ?_⟩
  · refine ⟨⟨P ρ.len le_rfl, (ρ.configs (Fin.last ρ.len)).loc,
        regionOf A.maxConst (ρ.configs (Fin.last ρ.len)).val (T ρ.len le_rfl)⟩,
      hS_end.1 n (hT_last.trans hn), rfl, hP_end⟩
  · have hj' := hj_lt n (hT_last.symm ▸ hlo) (hT_last.symm ▸ hhi)
    refine ⟨j, hj', ⟨P ρ.len le_rfl, (ρ.configs (Fin.last ρ.len)).loc,
        regionOf A.maxConst (ρ.configs (Fin.last ρ.len)).val (T ρ.len le_rfl)⟩,
      hS_end.2 n (hT_last.symm ▸ hlo) (hT_last.symm ▸ hhi) hj', rfl, hP_end⟩

section PartialRunAPI
variable {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
theorem PartialRun.curTime_def (ρ : PartialRun A) :
    ρ.curTime = (∑ k : Fin ρ.len, ρ.delays k) + ρ.pending := rfl
theorem PartialRun.init_len (A : TimedAutomaton Act Loc Clock) : (PartialRun.init A).len = 0 := rfl
theorem PartialRun.init_pending (A : TimedAutomaton Act Loc Clock) :
    (PartialRun.init A).pending = 0 := rfl
theorem PartialRun.init_curConfig (A : TimedAutomaton Act Loc Clock) :
    (PartialRun.init A).curConfig = A.initConfig := rfl
theorem PartialRun.init_configs (A : TimedAutomaton Act Loc Clock) (i : Fin 1) :
    (PartialRun.init A).configs i = A.initConfig := rfl
variable (ρ : PartialRun A) (h : ρ.curConfig.loc ∉ A.final) (e : Edge Act Loc Clock)
  (c' : Config A) (hd : DiscreteStep A ρ.curConfig e c')
theorem PartialRun.extendDiscrete_len : (ρ.extendDiscrete h e c' hd).len = ρ.len + 1 := rfl
theorem PartialRun.extendDiscrete_configs :
    (ρ.extendDiscrete h e c' hd).configs = Fin.snoc ρ.configs c' := rfl
theorem PartialRun.extendDiscrete_delays :
    (ρ.extendDiscrete h e c' hd).delays = Fin.snoc ρ.delays ρ.pending := rfl
theorem PartialRun.extendDiscrete_pending : (ρ.extendDiscrete h e c' hd).pending = 0 := rfl
theorem PartialRun.extendDiscrete_curConfig : (ρ.extendDiscrete h e c' hd).curConfig = c' := rfl
end PartialRunAPI

end Papers.arxiv_2610_15478
