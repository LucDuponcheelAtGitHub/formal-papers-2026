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

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Papers.arxiv_2610_15478.RegExpSq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Broadcasted-Summary Turing Machine Histories for Stockmeyer–Meyer Reduction

This module provides the local-window encoding of multi-tape deterministic Turing machine
computation histories used by `Papers.arxiv_2610_15478.RegExpHardness` to prove
`EXPSPACE`-hardness of `RegExpDNFNonUniversal`:

- `OutView`, `InZone`, `TMSummary`, `TMCell`: finite cell alphabet (independent of input length)
  broadcasting the current control summary to every cell in a configuration row.
- `TMCell.consistent`, `validLocalStep`, `cfgCell`, `cfgCell_consistent`, `validLocalStep_cfgCell`,
  `validLocalStep_unique_row`: local 3-to-1 transition semantics and row uniqueness.
- `histExp`, `cellCode`, `decodeOptCell`, `initCell*`, `invalidHistRegex`, `historyWord`, and
  branch-matching / formatting lemmas (`format_blocks_of_no_fmt`).
-/

open Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Broadcasted-Summary Configuration Cells and Local Transition Semantics -/

/-- Abstract view of the write-only output tape, tracking whether output equals `[true]`. -/
inductive OutView where
  /-- Empty output `[]`. -/
  | empty
  /-- Exact accepting output `[true]`. -/
  | gotTrue
  /-- Exact rejecting output `[false]`. -/
  | gotFalse
  /-- Any output of length `≥ 2`. -/
  | other
  deriving DecidableEq, Repr

/-- Project a concrete output word to `OutView`. -/
@[expose] def OutView.ofList : List Bool → OutView
  | [] => .empty
  | [true] => .gotTrue
  | [false] => .gotFalse
  | _ => .other

/-- Update `OutView` upon appending an optional output bit. -/
@[expose] def OutView.append (o : OutView) : Option Bool → OutView
  | none => o
  | some b =>
    match o with
    | .empty => if b then .gotTrue else .gotFalse
    | _ => .other

/-- `OutView.ofList` commutes with appending an optional output bit. -/
lemma OutView.ofList_append (l : List Bool) (a : Option Bool) :
    OutView.ofList (l ++ a.toList) = OutView.append (OutView.ofList l) a := by
  cases a with
  | none => simp [OutView.append]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> rfl
      | cons y ys => simp [OutView.ofList, OutView.append]

/-- `OutView.ofList l = .gotTrue` iff `l = [true]`. -/
lemma OutView.ofList_eq_gotTrue_iff (l : List Bool) :
    OutView.ofList l = .gotTrue ↔ l = [true] := by
  cases l with
  | nil => simp [OutView.ofList]
  | cons x xs =>
    cases xs with
    | nil => cases x <;> simp [OutView.ofList]
    | cons y ys => simp [OutView.ofList]

/-- Input-tape boundary classification stored read-only in each cell of a row. -/
inductive InZone where
  /-- Left blank sentinel at index `0`. -/
  | leftEnd
  /-- Interior input cell at index `1 ≤ j ≤ n`. -/
  | inside
  /-- Right blank sentinel at index `n + 1`. -/
  | rightEnd
  /-- Cell beyond the input tape (`j > n + 1`). -/
  | beyond
  deriving DecidableEq, Repr

/-- Classify column index `j` relative to input length `n`. -/
@[expose] def InZone.ofIdx (n j : ℕ) : InZone :=
  if j = 0 then .leftEnd
  else if j ≤ n then .inside
  else if j = n + 1 then .rightEnd
  else .beyond

instance : Fintype OutView where
  elems := {.empty, .gotTrue, .gotFalse, .other}
  complete x := by cases x <;> simp

instance : Fintype InZone where
  elems := {.leftEnd, .inside, .rightEnd, .beyond}
  complete x := by cases x <;> simp

/-- Global control summary broadcasted to every cell in a configuration row. -/
structure TMSummary (k : ℕ) (State : Type) where
  /-- Current control state (`none` when halted). -/
  state : Option State
  /-- Symbol currently under the input head. -/
  inSym : Option Bool
  /-- Input-tape boundary zone of the input head. -/
  inZone : InZone
  /-- Symbols currently under each of the `k` work-tape heads. -/
  workSym : Fin k → Option Bool
  /-- Abstract view of the write-only output tape. -/
  out : OutView
  deriving DecidableEq

/-- Single tape-column cell of a configuration row. -/
structure TMCell (k : ℕ) (State : Type) where
  /-- Broadcasted global control summary of the row. -/
  summary : TMSummary k State
  /-- Read-only input-tape zone for this column. -/
  inZone : InZone
  /-- Read-only input-tape symbol at this column. -/
  inTape : Option Bool
  /-- Whether the input head currently sits at this column. -/
  inHead : Bool
  /-- Work-tape symbols stored at this column across all `k` work tapes. -/
  workTape : Fin k → Option Bool
  /-- Whether each work-tape head currently sits at this column. -/
  workHead : Fin k → Bool
  deriving DecidableEq

/-- Equivalence unpacking `TMSummary` into a product type for `Fintype`. -/
@[expose] def tmSummaryEquiv (k : ℕ) (State : Type) :
    TMSummary k State ≃
      Option State × Option Bool × InZone × (Fin k → Option Bool) × OutView where
  toFun s := (s.state, s.inSym, s.inZone, s.workSym, s.out)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence unpacking `TMCell` into a product type for `Fintype`. -/
@[expose] def tmCellEquiv (k : ℕ) (State : Type) :
    TMCell k State ≃
      TMSummary k State × InZone × Option Bool × Bool × (Fin k → Option Bool) × (Fin k → Bool) where
  toFun c := (c.summary, c.inZone, c.inTape, c.inHead, c.workTape, c.workHead)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeTMSummary (k : ℕ) (State : Type) [Fintype State] :
    Fintype (TMSummary k State) :=
  Fintype.ofEquiv _ (tmSummaryEquiv k State).symm

noncomputable instance instFintypeTMCell (k : ℕ) (State : Type) [Fintype State] :
    Fintype (TMCell k State) :=
  Fintype.ofEquiv _ (tmCellEquiv k State).symm

/-- Local head-to-summary consistency check on a single cell. -/
@[expose] def TMCell.consistent {k : ℕ} {State : Type} (c : TMCell k State) : Bool :=
  (if c.inHead then decide (c.summary.inSym = c.inTape ∧ c.summary.inZone = c.inZone) else true) &&
    (List.finRange k).all fun i ↦
      if c.workHead i then decide (c.summary.workSym i = c.workTape i) else true

/-- Characterization of `TMCell.consistent = true`. -/
lemma TMCell.consistent_iff {k : ℕ} {State : Type} (c : TMCell k State) :
    c.consistent = true ↔
      (c.inHead = true → c.summary.inSym = c.inTape ∧ c.summary.inZone = c.inZone) ∧
      (∀ i : Fin k, c.workHead i = true → c.summary.workSym i = c.workTape i) := by
  simp only [TMCell.consistent, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hin ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [hin] using h1
    · simpa [hi] using h2 i
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · cases hin : c.inHead <;> simp [h1, hin]
    · cases hi : c.workHead i <;> simp [h2 i, hi]

/-- Next input-head presence at `cM` given neighbors `(cL, cM, cR)` and input move `m`. -/
@[expose] def nextInHead {k : ℕ} {State : Type}
    (cL : Option (TMCell k State)) (cM : TMCell k State) (cR : Option (TMCell k State))
    (m : SignType) : Bool :=
  match m with
  | .zero => cM.inHead
  | .neg =>
    (cM.inHead && decide (cM.inZone = .leftEnd)) ||
      match cR with
      | some r => r.inHead && decide (r.inZone ≠ .leftEnd)
      | none => false
  | .pos =>
    (cM.inHead && decide (cM.inZone = .rightEnd)) ||
      match cL with
      | some l => l.inHead && decide (l.inZone ≠ .rightEnd)
      | none => false

/-- Next work-head presence for tape `i` at `cM` given neighbors `(cL, cM, cR)` and move `m`. -/
@[expose] def nextWorkHead {k : ℕ} {State : Type} (i : Fin k)
    (cL : Option (TMCell k State)) (cM : TMCell k State) (cR : Option (TMCell k State))
    (m : SignType) : Bool :=
  match m with
  | .zero => cM.workHead i
  | .neg => match cR with | some r => r.workHead i | none => false
  | .pos => match cL with | some l => l.workHead i | none => false

/-- Next work-tape symbol for tape `i` at `cM` given write action `w : Option (Option Bool)`. -/
@[expose] def nextWorkSym {k : ℕ} {State : Type} (i : Fin k) (cM : TMCell k State)
    (w : Option (Option Bool)) : Option Bool :=
  if cM.workHead i then
    match w with
    | none => cM.workTape i
    | some s => s
  else cM.workTape i

/-- Local 3-to-1 transition validity predicate from `(cL, cM, cR)` to `cM'`. -/
@[expose] noncomputable def validLocalStep {k : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State)
    (cL : Option (TMCell k State)) (cM : TMCell k State) (cR : Option (TMCell k State))
    (cM' : TMCell k State) : Bool :=
  match cM.summary.state with
  | none => decide (cM' = cM)
  | some q =>
    let act := tm.tr q cM.summary.inSym cM.summary.workSym
    decide (cM'.inZone = cM.inZone) &&
    decide (cM'.inTape = cM.inTape) &&
    decide (cM'.summary.state = act.state) &&
    decide (cM'.summary.out = OutView.append cM.summary.out act.output) &&
    decide (cM'.inHead = nextInHead cL cM cR act.inputTape) &&
    (List.finRange k).all fun i ↦
      decide (cM'.workTape i = nextWorkSym i cM (act.workTapes i).1) &&
      decide (cM'.workHead i = nextWorkHead i cL cM cR (act.workTapes i).2)

/-- Extract the broadcasted summary of a TM configuration `cfg`. -/
@[expose] def cfgSummary {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Cfg k Bool State input) : TMSummary k State where
  state := cfg.state
  inSym := cfg.inputSymbol
  inZone := InZone.ofIdx input.length cfg.inputPos.val
  workSym := cfg.workTapeSymbols
  out := OutView.ofList cfg.output

/-- Extract column `j` (representing work-tape integer `(j : ℤ) - S`) of `cfg`. -/
@[expose] def cfgCell {k : ℕ} {State : Type} {input : List Bool}
    (S : ℕ) (cfg : Cfg k Bool State input) (j : ℕ) : TMCell k State where
  summary := cfgSummary cfg
  inZone := InZone.ofIdx input.length j
  inTape := if j = 0 then none else input[j - 1]?
  inHead := decide (cfg.inputPos.val = j)
  workTape i := cfg.workTapes i ((j : ℤ) - (S : ℤ))
  workHead i := decide (cfg.workTapePos i = (j : ℤ) - (S : ℤ))

/-- Every cell extracted from a configuration `cfg` is locally consistent. -/
lemma cfgCell_consistent {k : ℕ} {State : Type} {input : List Bool}
    (S : ℕ) (cfg : Cfg k Bool State input) (j : ℕ) :
    (cfgCell S cfg j).consistent = true := by
  rw [TMCell.consistent_iff]
  refine ⟨fun hin ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [cfgCell, decide_eq_true_eq] at hin
    refine ⟨?_, by simp [cfgCell, cfgSummary, hin]⟩
    dsimp only [cfgCell, cfgSummary]
    have hlt := cfg.inputPos.isLt
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      exact inputSymbol_eq_none_of_boundary (Or.inl (hin.trans hj0))
    · rw [ite_eq_right hj0]
      by_cases hjR : j = input.length + 1
      · rw [List.getElem?_eq_none (by omega)]
        exact inputSymbol_eq_none_of_boundary (Or.inr (hin.trans hjR))
      · have hjlt : j - 1 < input.length := by omega
        rw [List.getElem?_eq_getElem hjlt]
        exact inputSymbolInner (j - 1) (by omega) hjlt
  · simp only [cfgCell, decide_eq_true_eq] at hi
    have hws : cfg.workTapeSymbols i = cfg.workTapes i (cfg.workTapePos i) := rfl
    simp [cfgCell, cfgSummary, hws, hi]

private lemma nextInHead_cfgCell {k : ℕ} {State : Type} {input : List Bool}
    {S L : ℕ} (hL : input.length + 2 ≤ L) (cfg : Cfg k Bool State input)
    (m : SignType) {j : ℕ} (hj : j < L) :
    nextInHead
      (if j = 0 then none else some (cfgCell S cfg (j - 1)))
      (cfgCell S cfg j)
      (if j + 1 < L then some (cfgCell S cfg (j + 1)) else none)
      m = decide ((moveInputPos cfg.inputPos m).val = j) := by
  have hpos := cfg.inputPos.isLt
  have hmv := val_moveInputPos_eq cfg.inputPos m
  rw [Bool.eq_iff_iff]
  cases m with
  | zero =>
    simp [nextInHead, cfgCell]
  | neg =>
    have hmc : ((SignType.neg : SignType).cast : ℤ) = -1 := rfl
    rw [hmc] at hmv
    simp only [nextInHead, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hR : j + 1 < L
    · rw [ite_eq_left hR]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      simp only [cfgCell, InZone.ofIdx, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · have hj0 : j = 0 := by by_contra hne; split_ifs at h2
          omega
        · omega
      · intro heq
        by_cases h0 : cfg.inputPos.val = 0
        · left
          have hj0 : j = 0 := by omega
          exact ⟨by omega, by simp [hj0]⟩
        · right
          refine ⟨by omega, ?_⟩
          have hne : j + 1 ≠ 0 := by omega
          split_ifs <;> simp_all
    · rw [ite_eq_right hR]
      simp only [Bool.false_eq_true, or_false, cfgCell, InZone.ofIdx]
      constructor
      · rintro ⟨h1, h2⟩
        have hj0 : j = 0 := by by_contra hne; split_ifs at h2
        omega
      · intro heq; omega
  | pos =>
    have hmc : ((SignType.pos : SignType).cast : ℤ) = 1 := rfl
    rw [hmc] at hmv
    simp only [nextInHead, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hL0 : j = 0
    · subst hL0
      simp only [↓reduceIte, Bool.false_eq_true, or_false, cfgCell, InZone.ofIdx]
      constructor
      · rintro ⟨_, h2⟩; simp at h2
      · intro heq; omega
    · rw [ite_eq_right hL0]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      simp only [cfgCell, InZone.ofIdx, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hjR : j = input.length + 1 := by
            by_contra hne
            rw [ite_eq_right hL0] at h2
            by_cases hle : j ≤ input.length
            · rw [ite_eq_left hle] at h2; simp at h2
            · rw [ite_eq_right hle, ite_eq_right hne] at h2; simp at h2
          omega
        · have hneR : j - 1 ≠ input.length + 1 := by
            intro heq; apply h2
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left heq]
          omega
      · intro heq
        by_cases hR : cfg.inputPos.val = input.length + 1
        · left
          have hjR : j = input.length + 1 := by omega
          refine ⟨by omega, ?_⟩
          rw [ite_eq_right hL0, ite_eq_right (by omega), ite_eq_left hjR]
        · right
          refine ⟨by omega, ?_⟩
          have hjne : j - 1 ≠ input.length + 1 := by omega
          split_ifs <;> simp_all

/-- `validLocalStep` holds between consecutive `cfgCell` rows whenever all work heads stay strictly
within `[-(S - 2), S - 2]`. -/
lemma validLocalStep_cfgCell {k : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {input : List Bool}
    {S : ℕ} (hS_in : input.length + 2 ≤ 2 * S)
    (cfg : Cfg k Bool State input)
    (hhead : ∀ i : Fin k, (cfg.workTapePos i).natAbs + 1 < S)
    {j : ℕ} (hj : j < 2 * S) :
    validLocalStep tm
      (if j = 0 then none else some (cfgCell S cfg (j - 1)))
      (cfgCell S cfg j)
      (if j + 1 < 2 * S then some (cfgCell S cfg (j + 1)) else none)
      (cfgCell S (tm.step cfg) j) = true := by
  cases hst : cfg.state with
  | none =>
    have hq : (cfgCell S cfg j).summary.state = none := hst
    unfold validLocalStep
    rw [hq, tm.step_of_halt hst]
    simp
  | some q =>
    have hq : (cfgCell S cfg j).summary.state = some q := hst
    have hsym_in : (cfgCell S cfg j).summary.inSym = cfg.inputSymbol := rfl
    have hsym_w : (cfgCell S cfg j).summary.workSym = cfg.workTapeSymbols := rfl
    unfold validLocalStep
    rw [hq, hsym_in, hsym_w]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies]
    have hstep := tm.step_of_state hst
    refine ⟨⟨⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · simp only [cfgCell, cfgSummary, hstep]; rfl
    · simp only [cfgCell, cfgSummary, hstep]
      exact OutView.ofList_append _ _
    · rw [nextInHead_cfgCell hS_in cfg _ hj]
      simp only [cfgCell, hstep]; rfl
    · dsimp only [nextWorkSym, cfgCell]
      rw [hstep, Action.apply_workTapes]
      dsimp only
      cases hw : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols |>.workTapes i).1 with
      | none => simp
      | some s =>
        by_cases heq : cfg.workTapePos i = (j : ℤ) - (S : ℤ)
        · simp [heq]
        · simp [heq, Function.update_of_ne (Ne.symm heq)]
    · have hhi := hhead i
      dsimp only [nextWorkHead, cfgCell]
      rw [hstep, Action.apply_workTapePos]
      dsimp only
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      cases hm : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols |>.workTapes i).2 with
      | zero => simp [SignType.cast]
      | neg =>
        have hmc : ((SignType.neg : SignType).cast : ℤ) = -1 := rfl
        rw [hmc]
        by_cases hR : j + 1 < 2 * S
        · simp only [hR, ↓reduceIte, decide_eq_true_eq]; omega
        · simp only [hR, ↓reduceIte, Bool.false_eq_true, iff_false]; omega
      | pos =>
        have hmc : ((SignType.pos : SignType).cast : ℤ) = 1 := rfl
        rw [hmc]
        by_cases hL0 : j = 0
        · simp only [hL0, ↓reduceIte, Bool.false_eq_true, iff_false]; omega
        · simp only [hL0, ↓reduceIte, decide_eq_true_eq]; omega

/-- Uniqueness of the next row: if row `r` equals `cfgCell S cfg`, and row `r + 1` satisfies
`validLocalStep`, `consistent`, and constant `summary`, then row `r + 1` equals
`cfgCell S (tm.step cfg)`. -/
lemma validLocalStep_unique_row {k : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {input : List Bool}
    {S : ℕ} (hS_in : input.length + 2 ≤ 2 * S)
    (cfg : Cfg k Bool State input)
    (hhead : ∀ i : Fin k, (cfg.workTapePos i).natAbs + 1 < S)
    (row' : Fin (2 * S) → TMCell k State)
    (hcons : ∀ j, (row' j).consistent = true)
    (hsum : ∀ j₁ j₂, (row' j₁).summary = (row' j₂).summary)
    (hstep : ∀ j : Fin (2 * S),
      validLocalStep tm
        (if j.val = 0 then none else some (cfgCell S cfg (j.val - 1)))
        (cfgCell S cfg j.val)
        (if j.val + 1 < 2 * S then some (cfgCell S cfg (j.val + 1)) else none)
        (row' j) = true) :
    ∀ j : Fin (2 * S), row' j = cfgCell S (tm.step cfg) j.val := by
  have hvalid : ∀ j : Fin (2 * S),
      validLocalStep tm
        (if j.val = 0 then none else some (cfgCell S cfg (j.val - 1)))
        (cfgCell S cfg j.val)
        (if j.val + 1 < 2 * S then some (cfgCell S cfg (j.val + 1)) else none)
        (cfgCell S (tm.step cfg) j.val) = true :=
    fun j ↦ validLocalStep_cfgCell tm hS_in cfg hhead j.isLt
  cases hst : cfg.state with
  | none =>
    intro j
    have h1 := hstep j
    unfold validLocalStep at h1
    simp only [cfgCell, cfgSummary, hst, decide_eq_true_eq] at h1
    rw [tm.step_of_halt hst]
    simpa [cfgCell, cfgSummary, hst] using h1
  | some q =>
    have hfields : ∀ j : Fin (2 * S),
        (row' j).inZone = (cfgCell S (tm.step cfg) j.val).inZone ∧
        (row' j).inTape = (cfgCell S (tm.step cfg) j.val).inTape ∧
        (row' j).inHead = (cfgCell S (tm.step cfg) j.val).inHead ∧
        (row' j).workTape = (cfgCell S (tm.step cfg) j.val).workTape ∧
        (row' j).workHead = (cfgCell S (tm.step cfg) j.val).workHead ∧
        (row' j).summary.state = (cfgSummary (tm.step cfg)).state ∧
        (row' j).summary.out = (cfgSummary (tm.step cfg)).out := by
      intro j
      have h1 := hstep j
      have h2 := hvalid j
      have hq : (cfgCell S cfg j.val).summary.state = some q := hst
      unfold validLocalStep at h1 h2
      rw [hq] at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies] at h1 h2
      refine ⟨h1.1.1.1.1.1.trans h2.1.1.1.1.1.symm, h1.1.1.1.1.2.trans h2.1.1.1.1.2.symm,
        h1.1.2.trans h2.1.2.symm, funext fun i ↦ (h1.2 i).1.trans (h2.2 i).1.symm,
        funext fun i ↦ (h1.2 i).2.trans (h2.2 i).2.symm,
        h1.1.1.1.2.trans h2.1.1.1.2.symm, h1.1.1.2.trans h2.1.1.2.symm⟩
    have hsum_eq : ∀ j : Fin (2 * S), (row' j).summary = cfgSummary (tm.step cfg) := by
      intro j
      have hpos_lt : (tm.step cfg).inputPos.val < 2 * S :=
        lt_of_lt_of_le (tm.step cfg).inputPos.isLt hS_in
      let jIn : Fin (2 * S) := ⟨(tm.step cfg).inputPos.val, hpos_lt⟩
      have hinHead : (row' jIn).inHead = true := by
        rw [(hfields jIn).2.2.1]; simp [cfgCell, jIn]
      have hconsIn := ((TMCell.consistent_iff (row' jIn)).mp (hcons jIn)).1 hinHead
      have hconsIn' := ((TMCell.consistent_iff (cfgCell S (tm.step cfg) jIn.val)).mp
        (cfgCell_consistent S (tm.step cfg) jIn.val)).1 (by simp [cfgCell, jIn])
      have hinSym : (row' j).summary.inSym = (cfgSummary (tm.step cfg)).inSym := by
        rw [hsum j jIn, hconsIn.1, (hfields jIn).2.1]
        exact hconsIn'.1.symm
      have hinZone : (row' j).summary.inZone = (cfgSummary (tm.step cfg)).inZone := by
        rw [hsum j jIn, hconsIn.2, (hfields jIn).1]
        exact hconsIn'.2.symm
      have hworkSym : (row' j).summary.workSym = (cfgSummary (tm.step cfg)).workSym := by
        funext i
        have hstep_pos := tm.step_workTapePos_of_state hst i
        have hhi := hhead i
        have hm_bounds : -1 ≤ (((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2.cast :
            ℤ) ∧ (((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2.cast : ℤ) ≤ 1 := by
          cases ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 <;>
            simp [SignType.cast]
        have hz_lo : 0 ≤ (tm.step cfg).workTapePos i + (S : ℤ) := by
          rw [hstep_pos]; omega
        have hz_hi : ((tm.step cfg).workTapePos i + (S : ℤ)).toNat < 2 * S := by
          rw [hstep_pos]; omega
        let jW : Fin (2 * S) := ⟨((tm.step cfg).workTapePos i + (S : ℤ)).toNat, hz_hi⟩
        have hw_eq : (tm.step cfg).workTapePos i = (jW.val : ℤ) - (S : ℤ) := by
          dsimp only [jW]; omega
        have hwHead : (row' jW).workHead i = true := by
          rw [(hfields jW).2.2.2.2.1]; simp [cfgCell, hw_eq]
        have hconsW := ((TMCell.consistent_iff (row' jW)).mp (hcons jW)).2 i hwHead
        have hconsW' := ((TMCell.consistent_iff (cfgCell S (tm.step cfg) jW.val)).mp
          (cfgCell_consistent S (tm.step cfg) jW.val)).2 i (by simp [cfgCell, hw_eq])
        rw [hsum j jW, hconsW, (hfields jW).2.2.2.1]
        exact hconsW'.symm
      have hfj := hfields j
      cases h1 : (row' j).summary
      cases h2 : cfgSummary (tm.step cfg)
      simp only [h1, h2] at hinSym hinZone hworkSym hfj
      simp only [hfj.2.2.2.2.2.1, hinSym, hinZone, hworkSym, hfj.2.2.2.2.2.2]
    intro j
    have hfj := hfields j
    have hsj := hsum_eq j
    rcases hr : row' j with ⟨s1, z1, t1, h1, w1, wh1⟩
    rcases hc : cfgCell S (tm.step cfg) j.val with ⟨s2, z2, t2, h2, w2, wh2⟩
    simp only [hr, hc] at hfj hsj
    have hsj' : s1 = s2 := by
      have hcc : s2 = cfgSummary (tm.step cfg) := by
        simpa [cfgCell] using congrArg TMCell.summary hc.symm
      exact hsj.trans hcc.symm
    simp only [hsj', hfj.1, hfj.2.1, hfj.2.2.1, hfj.2.2.2.1, hfj.2.2.2.2.1]

/-! ### Part 2: Encoding Accepting Histories and Constructing `invalidHistRegex` -/

/-- Space exponent `M(n) = n ^ k₀ + n + (c₁ + c₂ + 3)`. -/
@[expose] def histExp (c1 c2 k0 n : ℕ) : ℕ :=
  n ^ k0 + n + (c1 + c2 + 3)

/-- The space bound plus one is strictly less than `2 ^ histExp c1 c2 k0 n`. -/
lemma space_lt_two_pow_histExp (c1 c2 k0 n : ℕ) :
    (c1 * 2 ^ (n ^ k0) + c2) + 1 < 2 ^ histExp c1 c2 k0 n := by
  unfold histExp
  have h1 : c1 + c2 + 2 < 2 ^ (c1 + c2 + 3) := by
    have := Nat.lt_two_pow_self (n := c1 + c2 + 2)
    rw [pow_succ]; omega
  have h2 : 1 ≤ 2 ^ (n ^ k0) := Nat.one_le_two_pow
  have h3 : (c1 * 2 ^ (n ^ k0) + c2) + 1 ≤ (c1 + c2 + 2) * 2 ^ (n ^ k0) := by nlinarith
  have h4 : (c1 + c2 + 2) * 2 ^ (n ^ k0) < 2 ^ (c1 + c2 + 3) * 2 ^ (n ^ k0) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h5 : 2 ^ (c1 + c2 + 3) * 2 ^ (n ^ k0) = 2 ^ (n ^ k0 + (c1 + c2 + 3)) := by
    rw [← pow_add, Nat.add_comm]
  have h6 : 2 ^ (n ^ k0 + (c1 + c2 + 3)) ≤ 2 ^ (n ^ k0 + n + (c1 + c2 + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `n + 2` is strictly less than `2 ^ histExp c1 c2 k0 n`. -/
lemma input_add_two_lt_two_pow_histExp (c1 c2 k0 n : ℕ) :
    n + 2 < 2 ^ histExp c1 c2 k0 n := by
  unfold histExp
  have h1 : n + 2 < 2 ^ (n + 3) := by
    have := Nat.lt_two_pow_self (n := n + 2)
    rw [pow_succ]; omega
  have h2 : 2 ^ (n + 3) ≤ 2 ^ (n ^ k0 + n + (c1 + c2 + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Cell alphabet coding: `0` is `#`, and `1 + eCell c` encodes `c : TMCell k State`. -/
@[expose] def cellCode {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (c : TMCell k State) : ℕ :=
  1 + (eCell c).val

/-- Decode an alphabet symbol `a ∈ {0, ..., F}` into `none` (`#`) or `some c`. -/
@[expose] def decodeOptCell {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (a : ℕ) : Option (TMCell k State) :=
  if h : 1 ≤ a ∧ a < F + 1 then some (eCell.symm ⟨a - 1, by omega⟩) else none

/-- Symbol `0` decodes to `none`. -/
lemma decodeOptCell_zero {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F) :
    decodeOptCell eCell 0 = none := by simp [decodeOptCell]

/-- `decodeOptCell` is left inverse to `cellCode`. -/
lemma decodeOptCell_cellCode {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (c : TMCell k State) :
    decodeOptCell eCell (cellCode eCell c) = some c := by
  have hlt := (eCell c).isLt
  simp [decodeOptCell, cellCode, show 1 ≤ 1 + (eCell c).val ∧ 1 + (eCell c).val < F + 1 by omega]

/-- Every cell code lies below `F + 1`. -/
lemma cellCode_lt {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (c : TMCell k State) : cellCode eCell c < F + 1 := by
  have := (eCell c).isLt; dsimp [cellCode]; omega

/-- Cell codes are never `0`. -/
lemma cellCode_ne_zero {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (c : TMCell k State) : cellCode eCell c ≠ 0 := by
  dsimp [cellCode]; omega

/-- `cellCode` is injective. -/
lemma cellCode_inj {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    {c₁ c₂ : TMCell k State} (h : cellCode eCell c₁ = cellCode eCell c₂) : c₁ = c₂ := by
  have hv : (eCell c₁).val = (eCell c₂).val := by dsimp [cellCode] at h; omega
  exact eCell.injective (Fin.ext hv)

/-- Initial summary determined solely by `input.head? : Option Bool`. -/
@[expose] def initSummaryOfHead {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) : TMSummary k State where
  state := some tm.q₀
  inSym := hd
  inZone := match hd with | none => .rightEnd | some _ => .inside
  workSym := fun _ ↦ none
  out := .empty

private lemma cfgSummary_init_eq {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) :
    cfgSummary (tm.initCfg input) = initSummaryOfHead tm input.head? := by
  cases input with
  | nil =>
    dsimp only [cfgSummary, initSummaryOfHead, MultiTapeNTM.initCfg, List.head?_nil]
    congr 1
  | cons b bs =>
    have hpos1 : (Cfg.init tm.q₀ (b :: bs) : Cfg k Bool State (b :: bs)).inputPos.val = 1 :=
      Nat.mod_eq_of_lt (by simp)
    have hsym : (Cfg.init tm.q₀ (b :: bs) : Cfg k Bool State (b :: bs)).inputSymbol = some b :=
      inputSymbolInner (cfg := (Cfg.init tm.q₀ (b :: bs) : Cfg k Bool State (b :: bs)))
        0 hpos1 (by simp)
    dsimp only [cfgSummary, initSummaryOfHead, MultiTapeNTM.initCfg, List.head?_cons]
    congr 1

/-- Initial cell at `j = 0` (left input boundary). -/
@[expose] def initCellLeft {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) : TMCell k State where
  summary := initSummaryOfHead tm hd
  inZone := .leftEnd
  inTape := none
  inHead := false
  workTape := fun _ ↦ none
  workHead := fun _ ↦ false

/-- Initial cell at `1 ≤ j ≤ n` carrying input bit `b` and head flag `isFirst` (`j = 1`). -/
@[expose] def initCellInside {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) (b : Bool) (isFirst : Bool) : TMCell k State where
  summary := initSummaryOfHead tm hd
  inZone := .inside
  inTape := some b
  inHead := isFirst
  workTape := fun _ ↦ none
  workHead := fun _ ↦ false

/-- Initial cell at `j = n + 1` (right input boundary); has input head iff `input = []`. -/
@[expose] def initCellRight {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) : TMCell k State where
  summary := initSummaryOfHead tm hd
  inZone := .rightEnd
  inTape := none
  inHead := hd.isNone
  workTape := fun _ ↦ none
  workHead := fun _ ↦ false

/-- Initial cell at `j = S` (all work-tape heads start at position `0`). -/
@[expose] def initCellOrigin {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) : TMCell k State where
  summary := initSummaryOfHead tm hd
  inZone := .beyond
  inTape := none
  inHead := false
  workTape := fun _ ↦ none
  workHead := fun _ ↦ true

/-- Initial cell at `n + 2 ≤ j < 2 * S`, `j ≠ S` (blank beyond input, no heads). -/
@[expose] def initCellBlank {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (hd : Option Bool) : TMCell k State where
  summary := initSummaryOfHead tm hd
  inZone := .beyond
  inTape := none
  inHead := false
  workTape := fun _ ↦ none
  workHead := fun _ ↦ false

/-- Explicit piecewise formula for every column of the initial configuration row. -/
lemma cfgCell_init_eq {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) {S : ℕ} (hS : input.length + 2 < S) (j : ℕ) :
    cfgCell S (tm.initCfg input) j =
      if hj0 : j = 0 then initCellLeft tm input.head?
      else if h : j ≤ input.length then
        initCellInside tm input.head? (input[j - 1]'(by omega)) (decide (j = 1))
      else if j = input.length + 1 then initCellRight tm input.head?
      else if j = S then initCellOrigin tm input.head?
      else initCellBlank tm input.head? := by
  have hpos1 : (tm.initCfg input).inputPos.val = 1 :=
    Nat.mod_eq_of_lt (by omega : 1 < input.length + 2)
  have hwt : ∀ i z, (tm.initCfg input).workTapes i z = none := fun _ _ ↦ rfl
  have hwp : ∀ i, (tm.initCfg input).workTapePos i = 0 := fun _ ↦ rfl
  have hsum := cfgSummary_init_eq tm input
  by_cases hj0 : j = 0
  · subst hj0
    rw [dite_eq_left rfl]
    dsimp only [cfgCell, initCellLeft]
    rw [hsum, hpos1]
    simp only [InZone.ofIdx, ↓reduceIte, one_ne_zero, decide_false, hwt, hwp,
      CharP.cast_eq_zero, zero_sub, zero_eq_neg, Int.natCast_eq_zero, TMCell.mk.injEq, true_and]
    funext i; simp [show S ≠ 0 by omega]
  · rw [dite_eq_right hj0]
    by_cases hle : j ≤ input.length
    · rw [dite_eq_left hle]
      have hlt : j - 1 < input.length := by omega
      have hneS : ¬ (0 : ℤ) = (j : ℤ) - (S : ℤ) := by omega
      dsimp only [cfgCell, initCellInside]
      rw [hsum, hpos1, ite_eq_right hj0, List.getElem?_eq_getElem hlt]
      simp [InZone.ofIdx, hj0, hle, hneS, eq_comm]
    · rw [dite_eq_right hle]
      have hnone : input[j - 1]? = none := List.getElem?_eq_none (by omega)
      by_cases hR : j = input.length + 1
      · rw [ite_eq_left hR]
        have hhd : decide (1 = j) = input.head?.isNone := by
          rw [hR]; cases input <;> simp
        have hzone : InZone.ofIdx input.length j = .rightEnd := by
          simp [InZone.ofIdx, hR]
        dsimp only [cfgCell, initCellRight]
        rw [hsum, hpos1, ite_eq_right hj0, hnone, hhd, hzone]
        simp only [hwt, hwp, TMCell.mk.injEq, true_and]
        funext i; simp [show (0 : ℤ) ≠ (j : ℤ) - (S : ℤ) by omega]
      · rw [ite_eq_right hR]
        have hne1 : ¬ (1 : ℕ) = j := by omega
        by_cases hjS : j = S
        · rw [ite_eq_left hjS]
          have heqS : (0 : ℤ) = (j : ℤ) - (S : ℤ) := by omega
          dsimp only [cfgCell, initCellOrigin]
          rw [hsum, hpos1, ite_eq_right hj0, hnone]
          simp [InZone.ofIdx, hj0, hle, hR, hne1, heqS]
        · rw [ite_eq_right hjS]
          have hneS : ¬ (0 : ℤ) = (j : ℤ) - (S : ℤ) := by omega
          dsimp only [cfgCell, initCellBlank]
          rw [hsum, hpos1, ite_eq_right hj0, hnone]
          simp [InZone.ofIdx, hj0, hle, hR, hne1, hneS]

/-- Constant list of all invalid local-step quadruples `(aL, aM, aR, aM')` in `{0, ..., F}`. -/
@[expose] noncomputable def badStepQuads {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (F + 1)).flatMap fun aL ↦
  (List.finRange F).flatMap fun iM ↦
  (List.range (F + 1)).flatMap fun aR ↦
  (List.finRange F).filterMap fun iM' ↦
    if validLocalStep tm (decodeOptCell eCell aL) (eCell.symm iM)
        (decodeOptCell eCell aR) (eCell.symm iM') = false
    then some (aL, 1 + iM.val, aR, 1 + iM'.val)
    else none

/-- Constant list of branches rejecting any locally inconsistent cell. -/
@[expose] def badCellBranches {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F) :
    List (List RegexTerm) :=
  (List.finRange F).filterMap fun i ↦
    if (eCell.symm i).consistent = false then
      some [.anyStar, .char (1 + i.val), .anyStar]
    else none

/-- Constant list of branches rejecting adjacent cells with differing broadcasted summaries. -/
@[expose] def badAdjBranches {k F : ℕ} {State : Type} [DecidableEq State]
    (eCell : TMCell k State ≃ Fin F) : List (List RegexTerm) :=
  (List.finRange F).flatMap fun i₁ ↦
  (List.finRange F).filterMap fun i₂ ↦
    if decide ((eCell.symm i₁).summary ≠ (eCell.symm i₂).summary) then
      some [.anyStar, .char (1 + i₁.val), .char (1 + i₂.val), .anyStar]
    else none

/-- Constant list of branches rejecting a non-accepting final cell right before the last `#`. -/
@[expose] def badFinalBranches {k F : ℕ} {State : Type}
    (eCell : TMCell k State ≃ Fin F) : List (List RegexTerm) :=
  (List.finRange F).filterMap fun i ↦
    let s := (eCell.symm i).summary
    if decide (¬ (s.state = none ∧ s.out = .gotTrue)) then
      some [.anyStar, .char (1 + i.val), .char 0]
    else none

/-- Formatting branches enforcing `# R₀ # R₁ # ⋯ # R_R #` with every row of length `L`. -/
@[expose] def fmtBranches (L : ℕ) : List (List RegexTerm) :=
  [ [.anyLt 2],
    [.notChar 0, .anyStar],
    [.anyStar, .notChar 0],
    [.anyStar, .char 0, .anyLt L, .char 0, .anyStar],
    [.anyStar, .char 0, .anyPow L, .notChar 0, .anyStar] ]

/-- Initial-row branches enforcing that `w[1 .. 2*S]` equals `cfgCell S (tm.initCfg input)`. -/
@[expose] def initBranches {k F : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (S : ℕ) (input : List Bool) : List (List RegexTerm) :=
  let hd := input.head?
  let n := input.length
  let cLeft := cellCode eCell (initCellLeft tm hd)
  let cRight := cellCode eCell (initCellRight tm hd)
  let cOrigin := cellCode eCell (initCellOrigin tm hd)
  let cBlank := cellCode eCell (initCellBlank tm hd)
  let insideBr : List (List RegexTerm) :=
    (List.range n).map fun i ↦
      [.anyPow (i + 2),
       .notChar (cellCode eCell (initCellInside tm hd (input.getD i false) (decide (i = 0)))),
       .anyStar]
  [ [.anyPow 1, .notChar cLeft, .anyStar],
    [.anyPow (n + 2), .notChar cRight, .anyStar],
    [.anyPow (n + 3), .anyLt (S - (n + 2)), .notChar cBlank, .anyStar],
    [.anyPow (S + 1), .notChar cOrigin, .anyStar],
    [.anyPow (S + 2), .anyLt (S - 1), .notChar cBlank, .anyStar] ] ++ insideBr

/-- Transition-violation branches at stride `L + 1` (gap `L - 1` after 3-cell window). -/
@[expose] noncomputable def badStepBranches {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F) (L : ℕ) :
    List (List RegexTerm) :=
  (badStepQuads tm eCell).map fun q ↦
    [.anyStar, .char q.1, .char q.2.1, .char q.2.2.1, .anyPow (L - 1), .char q.2.2.2, .anyStar]

/-- The Stockmeyer–Meyer DNF regular expression matching all *invalid* accepting histories of `tm`
on `input` within space `< 2 ^ histExp c1 c2 k0 input.length`. -/
@[expose] noncomputable def invalidHistRegex {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (c1 c2 k0 : ℕ) (input : List Bool) : RegExpDNF :=
  let S := 2 ^ histExp c1 c2 k0 input.length
  let L := 2 * S
  { numChars := F + 1
    branches :=
      fmtBranches L ++
      initBranches tm eCell S input ++
      badCellBranches eCell ++
      badAdjBranches eCell ++
      badFinalBranches eCell ++
      badStepBranches tm eCell L }

/-! ### Part 3: Branch-Matching Lemmas and History Word Encoding -/

private lemma branchMatches_anyStar_singleton {A : ℕ} {w : List ℕ} :
    branchMatches A [.anyStar] w ↔ ∀ b ∈ w, b < A := by
  simp only [branchMatches_def, RegexTerm.matches_def]
  exact ⟨fun ⟨u, v, hw, hu, hv⟩ ↦ by subst hv; simpa [hw] using hu,
    fun h ↦ ⟨w, [], by simp, h, rfl⟩⟩

private lemma branchMatches_drop_star {A : ℕ} {w : List ℕ} (hw : ∀ b ∈ w, b < A) (p : ℕ) :
    branchMatches A [.anyStar] (w.drop p) :=
  branchMatches_anyStar_singleton.mpr fun b hb ↦ hw b (List.mem_of_mem_drop hb)

/-- Matching characterization for `[.anyPow k, .notChar c, .anyStar]`. -/
lemma branchMatches_prefix_notChar_star {A k c : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) :
    branchMatches A [.anyPow k, .notChar c, .anyStar] w ↔
      ∃ hk : k < w.length, w[k] ≠ c := by
  constructor
  · rintro ⟨u, v, rfl, ⟨hu, _⟩, x, y, rfl, ⟨b, _, hne, rfl⟩, _⟩
    refine ⟨by simp [hu], ?_⟩
    have hidx : (u ++ ([b] ++ y))[k]'(by simp [hu]) = b := by
      rw [List.getElem_append_right (by omega)]; simp [hu]
    rw [hidx]; exact hne
  · rintro ⟨hk, hne⟩
    refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm,
      ⟨List.length_take_of_le (by omega), fun b hb ↦ hw b (List.mem_of_mem_take hb)⟩,
      [w[k]], w.drop (k + 1), List.drop_eq_getElem_cons hk,
      ⟨w[k], hw _ (List.getElem_mem hk), hne, rfl⟩, branchMatches_drop_star hw (k + 1)⟩

/-- Matching characterization for `[.anyPow k, .anyLt len, .notChar c, .anyStar]`. -/
lemma branchMatches_range_notChar_star {A k len c : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) :
    branchMatches A [.anyPow k, .anyLt len, .notChar c, .anyStar] w ↔
      ∃ r < len, ∃ h : k + r < w.length, w[k + r] ≠ c := by
  constructor
  · rintro ⟨u, v, rfl, ⟨hu, _⟩, m, v2, rfl, ⟨hm, _⟩, x, y, rfl, ⟨b, _, hne, rfl⟩, _⟩
    refine ⟨m.length, hm, by simp [hu], ?_⟩
    have hidx : (u ++ (m ++ ([b] ++ y)))[k + m.length]'(by simp [hu]) = b := by
      rw [List.getElem_append_right (by omega)]
      simp only [hu, Nat.add_sub_cancel_left]
      rw [List.getElem_append_right le_rfl]; simp
    rw [hidx]; exact hne
  · rintro ⟨r, hr, hlt, hne⟩
    refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm,
      ⟨List.length_take_of_le (by omega), fun b hb ↦ hw b (List.mem_of_mem_take hb)⟩,
      (w.drop k).take r, w.drop (k + r), ?_,
      ⟨by simp only [List.length_take, List.length_drop]; omega,
        fun b hb ↦ hw b (List.mem_of_mem_drop (List.mem_of_mem_take hb))⟩,
      [w[k + r]], w.drop (k + r + 1), List.drop_eq_getElem_cons hlt,
      ⟨w[k + r], hw _ (List.getElem_mem hlt), hne, rfl⟩, branchMatches_drop_star hw (k + r + 1)⟩
    have hdd : (w.drop k).drop r = w.drop (k + r) := by rw [List.drop_drop, Nat.add_comm]
    rw [← hdd]; exact (List.take_append_drop r (w.drop k)).symm

/-- Matching characterization for `[.anyStar, .char c, .anyStar]`. -/
lemma branchMatches_star_char_star {A c : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) (hc : c < A) :
    branchMatches A [.anyStar, .char c, .anyStar] w ↔ ∃ i, ∃ h : i < w.length, w[i] = c := by
  constructor
  · rintro ⟨u, v, rfl, _, x, y, rfl, ⟨_, rfl⟩, _⟩
    exact ⟨u.length, by simp, by simp⟩
  · rintro ⟨i, hi, heq⟩
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [c], w.drop (i + 1), by simpa [heq] using List.drop_eq_getElem_cons hi,
      ⟨hc, rfl⟩, branchMatches_drop_star hw (i + 1)⟩

/-- Matching characterization for `[.anyStar, .char c₁, .char c₂, .anyStar]`. -/
lemma branchMatches_star_char2_star {A c₁ c₂ : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) (hc₁ : c₁ < A) (hc₂ : c₂ < A) :
    branchMatches A [.anyStar, .char c₁, .char c₂, .anyStar] w ↔
      ∃ i, ∃ h : i + 1 < w.length, w[i] = c₁ ∧ w[i + 1] = c₂ := by
  constructor
  · rintro ⟨u, v, rfl, _, x₁, v₁, rfl, ⟨_, rfl⟩, x₂, y, rfl, ⟨_, rfl⟩, _⟩
    refine ⟨u.length, by simp, by simp, ?_⟩
    rw [List.getElem_append_right (by omega)]; simp
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [c₁], w.drop (i + 1), by simpa [h1] using List.drop_eq_getElem_cons (by omega : i < w.length),
      ⟨hc₁, rfl⟩,
      [c₂], w.drop (i + 2), by simpa [h2] using List.drop_eq_getElem_cons hi,
      ⟨hc₂, rfl⟩, branchMatches_drop_star hw (i + 2)⟩

/-- Matching characterization for `[.anyStar, .char c₁, .char c₂]`. -/
lemma branchMatches_star_char2_end {A c₁ c₂ : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) (hc₁ : c₁ < A) (hc₂ : c₂ < A) :
    branchMatches A [.anyStar, .char c₁, .char c₂] w ↔
      ∃ h : 2 ≤ w.length, w[w.length - 2] = c₁ ∧ w[w.length - 1] = c₂ := by
  constructor
  · rintro ⟨u, v, rfl, _, x₁, v₁, rfl, ⟨_, rfl⟩, x₂, y, rfl, ⟨_, rfl⟩, hy⟩
    simp only [branchMatches_def] at hy; subst hy
    refine ⟨by simp, by simp, ?_⟩
    have hidx : ∀ n (hn : n = u.length + 1),
        (u ++ ([c₁] ++ ([c₂] ++ [])))[n]'(by simp; omega) = c₂ := by
      intro n hn; subst hn; rw [List.getElem_append_right (by omega)]; simp
    exact hidx _ (by simp)
  · rintro ⟨h2, h1, h0⟩
    refine ⟨w.take (w.length - 2), w.drop (w.length - 2), (List.take_append_drop _ w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [c₁], [c₂], ?_, ⟨hc₁, rfl⟩, [c₂], [], rfl, ⟨hc₂, rfl⟩, rfl⟩
    have hd1 : w.drop (w.length - 2) = w[w.length - 2] :: w.drop (w.length - 1) := by
      simpa [show w.length - 2 + 1 = w.length - 1 by omega] using
        List.drop_eq_getElem_cons (by omega : w.length - 2 < w.length)
    have hd2 : w.drop (w.length - 1) = [w[w.length - 1]] := by
      simpa [show w.length - 1 + 1 = w.length by omega] using
        List.drop_eq_getElem_cons (by omega : w.length - 1 < w.length)
    rw [hd1, hd2, h1, h0]; rfl

/-- Matching characterization for a 3-to-1 transition-violation branch. -/
lemma branchMatches_stepQuad {A aL aM aR gap aM' : ℕ} {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) (hL : aL < A) (hM : aM < A) (hR : aR < A) (hM' : aM' < A) :
    branchMatches A [.anyStar, .char aL, .char aM, .char aR, .anyPow gap, .char aM', .anyStar] w ↔
      ∃ i, ∃ h : i + gap + 3 < w.length,
        w[i] = aL ∧ w[i + 1] = aM ∧ w[i + 2] = aR ∧ w[i + gap + 3] = aM' := by
  constructor
  · rintro ⟨u, v, rfl, _, xL, v1, rfl, ⟨_, rfl⟩, xM, v2, rfl, ⟨_, rfl⟩,
      xR, v3, rfl, ⟨_, rfl⟩, m, v4, rfl, ⟨hm, _⟩, xM', y, rfl, ⟨_, rfl⟩, _⟩
    refine ⟨u.length, by simp [hm]; omega, by simp, ?_, ?_, ?_⟩
    · rw [List.getElem_append_right (by omega)]; simp
    · rw [List.getElem_append_right (by omega)]; simp
    · rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      have h1 : ([aL] ++ ([aM] ++ ([aR] ++ (m ++ ([aM'] ++ y))))) =
          [aL, aM, aR] ++ (m ++ (aM' :: y)) := by simp
      simp only [h1]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, show gap + 3 - (0 + 1 + 1 + 1) = gap by omega]
      rw [List.getElem_append_right (by omega)]
      simp [hm]
  · rintro ⟨i, hi, h1, h2, h3, h4⟩
    have hdrop : ∀ p (hp : p < w.length), w.drop p = [w[p]] ++ w.drop (p + 1) :=
      fun p hp ↦ List.drop_eq_getElem_cons hp
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [aL], w.drop (i + 1), by rw [← h1]; exact hdrop i (by omega), ⟨hL, rfl⟩,
      [aM], w.drop (i + 2), by rw [← h2]; exact hdrop (i + 1) (by omega), ⟨hM, rfl⟩,
      [aR], w.drop (i + 3), by rw [← h3]; exact hdrop (i + 2) (by omega), ⟨hR, rfl⟩,
      (w.drop (i + 3)).take gap, w.drop (i + gap + 3), ?_,
      ⟨by simp only [List.length_take, List.length_drop]; omega,
        fun b hb ↦ hw b (List.mem_of_mem_drop (List.mem_of_mem_take hb))⟩,
      [aM'], w.drop (i + gap + 4), by rw [← h4]; exact hdrop (i + gap + 3) hi, ⟨hM', rfl⟩,
      branchMatches_drop_star hw (i + gap + 4)⟩
    have hdd : (w.drop (i + 3)).drop gap = w.drop (i + gap + 3) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← hdd]; exact (List.take_append_drop gap (w.drop (i + 3))).symm

/-- Avoiding `fmtBranches L` forces `w` to consist of `R + 1` blocks of length `L` delimited by `0`,
with total length `(R + 1) * (L + 1) + 1` and `w[p] = 0 ↔ (L + 1) ∣ p`. -/
lemma format_blocks_of_no_fmt {A L : ℕ} (hA : 0 < A) (hL : 1 ≤ L) {w : List ℕ}
    (hw : ∀ b ∈ w, b < A) (hnf : ∀ B ∈ fmtBranches L, ¬ branchMatches A B w) :
    ∃ R : ℕ, w.length = (R + 1) * (L + 1) + 1 ∧
      ∀ p (hp : p < w.length), w[p] = 0 ↔ (L + 1) ∣ p := by
  have hlen2 : 2 ≤ w.length := by
    by_contra hlt
    apply hnf [.anyLt 2] (by simp [fmtBranches])
    exact ⟨w, [], by simp, ⟨by omega, hw⟩, rfl⟩
  have hw0 : w[0] = 0 := by
    by_contra hne
    apply hnf [.notChar 0, .anyStar] (by simp [fmtBranches])
    refine ⟨[w[0]], w.drop 1, ?_, ⟨w[0], hw _ (List.getElem_mem (by omega)), hne, rfl⟩,
      branchMatches_drop_star hw 1⟩
    simpa using List.drop_eq_getElem_cons (by omega : 0 < w.length)
  have hwLast : w[w.length - 1] = 0 := by
    by_contra hne
    apply hnf [.anyStar, .notChar 0] (by simp [fmtBranches])
    refine ⟨w.take (w.length - 1), [w[w.length - 1]], ?_,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [w[w.length - 1]], [], by simp,
      ⟨w[w.length - 1], hw _ (List.getElem_mem (by omega)), hne, rfl⟩,
      rfl⟩
    have hd : w.drop (w.length - 1) = [w[w.length - 1]] := by
      simpa [show w.length - 1 + 1 = w.length by omega] using
        List.drop_eq_getElem_cons (by omega : w.length - 1 < w.length)
    rw [← hd]; exact (List.take_append_drop _ w).symm
  have hnoClose : ∀ i j (hj : j < w.length) (hij : i < j), j ≤ i + L →
      w[i]'(by omega) = 0 → w[j] ≠ 0 := by
    intro i j hj hij hle hi0 hj0
    apply hnf [.anyStar, .char 0, .anyLt L, .char 0, .anyStar] (by simp [fmtBranches])
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [0], w.drop (i + 1),
      by simpa [hi0] using List.drop_eq_getElem_cons (by omega : i < w.length),
      ⟨hA, rfl⟩,
      (w.drop (i + 1)).take (j - i - 1), w.drop j, ?_,
      ⟨by simp only [List.length_take, List.length_drop]; omega,
        fun b hb ↦ hw b (List.mem_of_mem_drop (List.mem_of_mem_take hb))⟩,
      [0], w.drop (j + 1), by simpa [hj0] using List.drop_eq_getElem_cons hj, ⟨hA, rfl⟩,
      branchMatches_drop_star hw (j + 1)⟩
    have hdd : (w.drop (i + 1)).drop (j - i - 1) = w.drop j := by
      rw [List.drop_drop]; congr 1; omega
    rw [← hdd]; exact (List.take_append_drop (j - i - 1) (w.drop (i + 1))).symm
  have hnextZero : ∀ i (hi : i + L + 1 < w.length), w[i]'(by omega) = 0 → w[i + L + 1] = 0 := by
    intro i hi hi0
    by_contra hne
    apply hnf [.anyStar, .char 0, .anyPow L, .notChar 0, .anyStar] (by simp [fmtBranches])
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm,
      fun b hb ↦ hw b (List.mem_of_mem_take hb),
      [0], w.drop (i + 1),
      by simpa [hi0] using List.drop_eq_getElem_cons (by omega : i < w.length),
      ⟨hA, rfl⟩,
      (w.drop (i + 1)).take L, w.drop (i + L + 1), ?_,
      ⟨by simp only [List.length_take, List.length_drop]; omega,
        fun b hb ↦ hw b (List.mem_of_mem_drop (List.mem_of_mem_take hb))⟩,
      [w[i + L + 1]], w.drop (i + L + 2), List.drop_eq_getElem_cons hi,
      ⟨w[i + L + 1], hw _ (List.getElem_mem hi), hne, rfl⟩,
      branchMatches_drop_star hw (i + L + 2)⟩
    have hdd : (w.drop (i + 1)).drop L = w.drop (i + L + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← hdd]; exact (List.take_append_drop L (w.drop (i + 1))).symm
  have hmult : ∀ r, ∀ h : r * (L + 1) < w.length, w[r * (L + 1)] = 0 := by
    intro r
    induction r with
    | zero => intro _; simpa using hw0
    | succ r ih =>
      intro hr
      have hr0 : r * (L + 1) < w.length := by nlinarith
      have heq : (r + 1) * (L + 1) = r * (L + 1) + L + 1 := by ring
      simpa [heq] using hnextZero (r * (L + 1)) (by omega) (ih hr0)
  let k := (w.length - 1) / (L + 1)
  have hk_le : k * (L + 1) ≤ w.length - 1 := Nat.div_mul_le_self (w.length - 1) (L + 1)
  have hk_lt : w.length - 1 < k * (L + 1) + (L + 1) :=
    Nat.lt_div_mul_add (a := w.length - 1) (b := L + 1) (by omega)
  have hk_eq : k * (L + 1) = w.length - 1 := by
    by_contra hne
    have hlt : k * (L + 1) < w.length - 1 := by omega
    have hle : w.length - 1 ≤ k * (L + 1) + L := by omega
    exact hnoClose (k * (L + 1)) (w.length - 1) (by omega) hlt hle
      (hmult k (by omega)) hwLast
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq0 : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hk0)
    rw [hkeq0, zero_mul] at hk_eq; omega
  refine ⟨k - 1, by rw [Nat.sub_add_cancel hk_pos]; omega, fun p hp ↦ ?_⟩
  constructor
  · intro hp0
    let r := p / (L + 1)
    have hr_le : r * (L + 1) ≤ p := Nat.div_mul_le_self p (L + 1)
    have hr_lt : p < r * (L + 1) + (L + 1) :=
      Nat.lt_div_mul_add (a := p) (b := L + 1) (by omega)
    have hr_eq : p = r * (L + 1) := by
      by_contra hne
      exact hnoClose (r * (L + 1)) p hp (by omega) (by omega) (hmult r (by omega)) hp0
    exact ⟨r, by rw [hr_eq, Nat.mul_comm]⟩
  · rintro ⟨r, rfl⟩
    simpa [Nat.mul_comm] using hmult r (by simpa [Nat.mul_comm] using hp)

/-- Encode a finite computation prefix `0 .. R` of `tm` on `input` into a history word over
`{0, ..., F}`. -/
@[expose] noncomputable def historyWord {k F : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (S : ℕ) (input : List Bool) (R : ℕ) : List ℕ :=
  (List.range (R + 1)).flatMap (fun r ↦
    0 :: (List.range (2 * S)).map (fun j ↦
      cellCode eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) j)))
  ++ [0]

/-- Exact length of `historyWord`. -/
lemma historyWord_length {k F : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (S : ℕ) (input : List Bool) (R : ℕ) :
    (historyWord tm eCell S input R).length = (R + 1) * (2 * S + 1) + 1 := by
  simp [historyWord, List.length_flatMap]

/-- Element lookup formula for `historyWord`. -/
lemma historyWord_getElem {k F : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (S : ℕ) (input : List Bool) (R : ℕ) {p : ℕ}
    (hp : p < (historyWord tm eCell S input R).length) :
    (historyWord tm eCell S input R)[p] =
      if p = (R + 1) * (2 * S + 1) then 0
      else if p % (2 * S + 1) = 0 then 0
      else cellCode eCell
        (cfgCell S (tm.runFrom (tm.initCfg input) (p / (2 * S + 1))) (p % (2 * S + 1) - 1)) := by
  have hlen := historyWord_length tm eCell S input R
  let block : ℕ → List ℕ := fun r ↦
    0 :: (List.range (2 * S)).map (fun j ↦
      cellCode eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) j))
  have hblen : ∀ r, (block r).length = 2 * S + 1 := fun _ ↦ by simp [block]
  have hflat_len : ∀ m, ((List.range m).flatMap block).length = m * (2 * S + 1) := by
    intro m; simp [List.length_flatMap, hblen]
  have hflat_get : ∀ m p (hp' : p < ((List.range m).flatMap block).length),
      ((List.range m).flatMap block)[p] =
        (block (p / (2 * S + 1)))[p % (2 * S + 1)]'(by
          rw [hblen]; exact Nat.mod_lt _ (by omega)) := by
    intro m
    induction m with
    | zero => intro p hp'; simp at hp'
    | succ m ih =>
      intro p hp'
      have heq_list : (List.range (m + 1)).flatMap block =
          (List.range m).flatMap block ++ block m := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hidx : ((List.range (m + 1)).flatMap block)[p] =
          ((List.range m).flatMap block ++ block m)[p]'(by rw [← heq_list]; exact hp') := by
        simp [heq_list]
      rw [hidx]
      have hm_len : ((List.range m).flatMap block).length = m * (2 * S + 1) := hflat_len m
      by_cases hlt : p < m * (2 * S + 1)
      · rw [List.getElem_append_left (by omega)]
        exact ih p (by omega)
      · rw [List.getElem_append_right (by omega)]
        have hp_lt : p < (m + 1) * (2 * S + 1) := by
          rw [hflat_len (m + 1)] at hp'; exact hp'
        have hdiv : p / (2 * S + 1) = m := by
          have h1 : m * (2 * S + 1) ≤ p := by omega
          have hq : p / (2 * S + 1) * (2 * S + 1) + p % (2 * S + 1) = p :=
            Nat.div_add_mod' p (2 * S + 1)
          have hge : m ≤ p / (2 * S + 1) := by
            have := Nat.div_le_div_right (c := 2 * S + 1) h1
            rwa [Nat.mul_div_cancel m (by omega)] at this
          have hle : p / (2 * S + 1) ≤ m := by
            by_contra hgt
            have hmul : (m + 1) * (2 * S + 1) ≤ p / (2 * S + 1) * (2 * S + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hmod : p % (2 * S + 1) = p - m * (2 * S + 1) := by
          have hq : p / (2 * S + 1) * (2 * S + 1) + p % (2 * S + 1) = p :=
            Nat.div_add_mod' p (2 * S + 1)
          rw [hdiv] at hq; omega
        simp only [hm_len, hdiv, hmod]
  have hgoal : (historyWord tm eCell S input R)[p] =
      (((List.range (R + 1)).flatMap block) ++ [0])[p]'(by simpa [historyWord, block] using hp) :=
    rfl
  rw [hgoal]
  by_cases hlast : p = (R + 1) * (2 * S + 1)
  · simp only [hlast, ↓reduceIte]
    rw [List.getElem_append_right (by rw [hflat_len])]
    simp [hflat_len]
  · simp only [hlast, ↓reduceIte]
    have hlt : p < ((List.range (R + 1)).flatMap block).length := by
      rw [hflat_len]; omega
    rw [List.getElem_append_left hlt, hflat_get (R + 1) p hlt]
    by_cases h0 : p % (2 * S + 1) = 0
    · simp [h0, block]
    · simp only [h0, ↓reduceIte, block]
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hlt' : k' < 2 * S := by
        have := Nat.mod_lt p (by omega : 0 < 2 * S + 1); omega
      simp only [hk', List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        Nat.succ_sub_one]

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem cellCode_def {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F)
    (c : TMCell k State) : cellCode eCell c = 1 + (eCell c).val := rfl

theorem badStepQuads_def {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F) :
    badStepQuads tm eCell =
      ((List.range (F + 1)).flatMap fun aL ↦
      (List.finRange F).flatMap fun iM ↦
      (List.range (F + 1)).flatMap fun aR ↦
      (List.finRange F).filterMap fun iM' ↦
        if validLocalStep tm (decodeOptCell eCell aL) (eCell.symm iM)
            (decodeOptCell eCell aR) (eCell.symm iM') = false
        then some (aL, 1 + iM.val, aR, 1 + iM'.val) else none) := rfl

theorem badCellBranches_def {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F) :
    badCellBranches eCell =
      (List.finRange F).filterMap fun i ↦
        if (eCell.symm i).consistent = false then
          some [.anyStar, .char (1 + i.val), .anyStar]
        else none := rfl

theorem badAdjBranches_def {k F : ℕ} {State : Type} [DecidableEq State]
    (eCell : TMCell k State ≃ Fin F) :
    badAdjBranches eCell =
      ((List.finRange F).flatMap fun i₁ ↦
      (List.finRange F).filterMap fun i₂ ↦
        if decide ((eCell.symm i₁).summary ≠ (eCell.symm i₂).summary) then
          some [.anyStar, .char (1 + i₁.val), .char (1 + i₂.val), .anyStar]
        else none) := rfl

theorem badFinalBranches_def {k F : ℕ} {State : Type} (eCell : TMCell k State ≃ Fin F) :
    badFinalBranches eCell =
      (List.finRange F).filterMap fun i ↦
        let s := (eCell.symm i).summary
        if decide (¬ (s.state = none ∧ s.out = .gotTrue)) then
          some [.anyStar, .char (1 + i.val), .char 0]
        else none := rfl

theorem fmtBranches_def (L : ℕ) :
    fmtBranches L =
      [ [.anyLt 2], [.notChar 0, .anyStar], [.anyStar, .notChar 0],
        [.anyStar, .char 0, .anyLt L, .char 0, .anyStar],
        [.anyStar, .char 0, .anyPow L, .notChar 0, .anyStar] ] := rfl

theorem initBranches_def {k F : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (S : ℕ) (input : List Bool) :
    initBranches tm eCell S input =
      (let hd := input.head?; let n := input.length
       let cLeft := cellCode eCell (initCellLeft tm hd)
       let cRight := cellCode eCell (initCellRight tm hd)
       let cOrigin := cellCode eCell (initCellOrigin tm hd)
       let cBlank := cellCode eCell (initCellBlank tm hd)
       let insideBr : List (List RegexTerm) :=
         (List.range n).map fun i ↦
           [.anyPow (i + 2),
            .notChar (cellCode eCell (initCellInside tm hd (input.getD i false) (decide (i = 0)))),
            .anyStar]
       [ [.anyPow 1, .notChar cLeft, .anyStar],
         [.anyPow (n + 2), .notChar cRight, .anyStar],
         [.anyPow (n + 3), .anyLt (S - (n + 2)), .notChar cBlank, .anyStar],
         [.anyPow (S + 1), .notChar cOrigin, .anyStar],
         [.anyPow (S + 2), .anyLt (S - 1), .notChar cBlank, .anyStar] ] ++ insideBr) := rfl

theorem badStepBranches_def {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F) (L : ℕ) :
    badStepBranches tm eCell L =
      (badStepQuads tm eCell).map fun q ↦
        [.anyStar, .char q.1, .char q.2.1, .char q.2.2.1, .anyPow (L - 1),
          .char q.2.2.2, .anyStar] := rfl

theorem invalidHistRegex_def {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (c1 c2 k0 : ℕ) (input : List Bool) :
    invalidHistRegex tm eCell c1 c2 k0 input =
      (let S := 2 ^ histExp c1 c2 k0 input.length; let L := 2 * S
       { numChars := F + 1
         branches :=
           fmtBranches L ++ initBranches tm eCell S input ++
           badCellBranches eCell ++ badAdjBranches eCell ++
           badFinalBranches eCell ++ badStepBranches tm eCell L }) := rfl

end Papers.arxiv_2610_15478
