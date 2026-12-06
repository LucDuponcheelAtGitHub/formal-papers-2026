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

public import Papers.arxiv_2610_15478.PartialRun
import Mathlib.Tactic.Linarith

/-!
# Synchronisation Problem and Timed-Automaton Compilation of `BitProg`

This file introduces:
1. `SyncInstance`, `encSyncInstance`, `Reachable`, and `SyncProblem`: the timed-automaton
   synchronisation problem used in Theorem 1 (`ET-opacity.tex:1347-1484`, citing
   Quaas–Shirmohammadi–Worrell 2017).
2. `BitProg`: a nondeterministic Boolean register machine with a `waitUntil` global-time barrier
   and `markBad` tick-marking instruction.
3. `compileBitProg`: a polynomial-size compiler from `BitProg` to `SyncInstance` using one 2-unit
   tick clock `x`, one global clock `t_glob`, and one bit-clock per Boolean register (`0` for
   `false`, `1` for `true`, refreshed every 2 time units).
4. Well-formedness (`compileBitProg_wellFormed`) and forward simulation
   (`compileBitProg_reach_forward`).
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM

/-! ### Part 1: Timed reachability and the synchronisation problem (`SyncProblem`) -/

/-- Inductive timed reachability relation `(ℓ_0, 0) →*_θ c` for a timed automaton `A`. -/
inductive Reachable {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    ℝ≥0 → Config A → Prop
  | init : Reachable A 0 A.initConfig
  | delay {t d : ℝ≥0} {c c' : Config A} :
      Reachable A t c → DelayStep A c d c' → Reachable A (t + d) c'
  | discrete {t : ℝ≥0} {c c' : Config A} {e : Edge Act Loc Clock} :
      Reachable A t c → DiscreteStep A c e c' → Reachable A t c'

/-- When `A.final = ∅`, inductive timed reachability coincides with `PartialRun A`. -/
theorem reachable_iff_partialRun {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (hfin : A.final = ∅) (θ : ℝ≥0) (c : Config A) :
    Reachable A θ c ↔ ∃ ρ : PartialRun A, ρ.curTime = θ ∧ ρ.curConfig = c := by
  constructor
  · intro h
    induction h with
    | init =>
      refine ⟨PartialRun.init A, ?_, rfl⟩
      rw [PartialRun.curTime_def, PartialRun.init_pending, add_zero]
      exact Finset.sum_eq_zero fun k _ ↦
        (Nat.not_lt_zero k.val (PartialRun.init_len A ▸ k.isLt)).elim
    | delay _ hdel ih =>
      rcases ih with ⟨ρ, rfl, rfl⟩
      exact ⟨ρ.extendDelay _ (by simp [hfin]) _ hdel, PartialRun.extendDelay_curTime .., rfl⟩
    | discrete _ hdisc ih =>
      rcases ih with ⟨ρ, rfl, rfl⟩
      exact ⟨ρ.extendDiscrete (by simp [hfin]) _ _ hdisc,
        PartialRun.extendDiscrete_curTime .., rfl⟩
  · rintro ⟨ρ, rfl, rfl⟩
    have hprefix : ∀ (n : ℕ) (hn : n ≤ ρ.len),
        Reachable A (∑ k : Fin ρ.len, if k.val < n then ρ.delays k else 0)
          (ρ.configs ⟨n, by omega⟩) := by
      intro n
      induction n with
      | zero =>
        intro _
        have hsum : (∑ k : Fin ρ.len, if k.val < 0 then ρ.delays k else 0) = 0 := by simp
        rw [hsum]
        have h0 : ρ.configs ⟨0, by omega⟩ = A.initConfig := ρ.init_eq
        rw [h0]
        exact Reachable.init
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        obtain ⟨c'', hdel, hdisc⟩ := ρ.steps ⟨n, by omega⟩
        have hreach1 := Reachable.delay hprev hdel
        have hreach2 := Reachable.discrete hreach1 hdisc
        have hsum : (∑ k : Fin ρ.len, if k.val < n then ρ.delays k else 0) +
            ρ.delays ⟨n, by omega⟩ =
            ∑ k : Fin ρ.len, if k.val < n + 1 then ρ.delays k else 0 := by
          have hsplit : ∀ k : Fin ρ.len,
              (if k.val < n + 1 then ρ.delays k else 0) =
                (if k.val < n then ρ.delays k else 0) +
                  (if k = ⟨n, by omega⟩ then ρ.delays k else 0) := by
            intro k
            by_cases hkn : k.val < n
            · have hne : k ≠ ⟨n, by omega⟩ := fun h ↦ by simp [h] at hkn
              simp [hkn, hne, show k.val < n + 1 by omega]
            · by_cases hkeq : k.val = n
              · have heq : k = ⟨n, by omega⟩ := Fin.ext hkeq
                simp [heq]
              · have hne : k ≠ ⟨n, by omega⟩ := fun h ↦ hkeq (congrArg Fin.val h)
                have hnot : ¬ k.val < n + 1 := by omega
                simp [hkn, hne, hnot]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [← hsum]
        exact hreach2
    have hlast := hprefix ρ.len le_rfl
    have hsum_all : (∑ k : Fin ρ.len, if k.val < ρ.len then ρ.delays k else 0) =
        ∑ k : Fin ρ.len, ρ.delays k := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hsum_all] at hlast
    exact Reachable.delay hlast ρ.pending_step

/-- An instance `(ta, target)` of the timed-automaton synchronisation problem
(`ET-opacity.tex:1347`). -/
@[ext]
structure SyncInstance where
  /-- Underlying concrete timed automaton. -/
  ta : ConcreteTA
  /-- Target location indices `P`. -/
  target : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SyncInstance`. -/
enc_structure encSyncInstance : SyncInstance where
  ta : encConcreteTA,
  target : encUnaryList

/-- The timed-automaton synchronisation language (`ET-opacity.tex:1347-1349, 1396`):
`ta` is well-formed with `Σ_c = L_priv = L_f = ∅` and there exists `θ : ℝ≥0` such that some
partial run of `ta` at time `θ` is in `target` and every partial run of `ta` at time `θ` is in
`target`. -/
@[expose] def SyncProblem : Set SyncInstance :=
  { inst | ∃ hw : inst.ta.WellFormed,
      inst.ta.numActions = 0 ∧ inst.ta.privLocs = [] ∧ inst.ta.finalLocs = [] ∧
      ∃ θ : ℝ≥0,
        (∃ ρ : PartialRun (inst.ta.toTA hw),
          ρ.curTime = θ ∧ ρ.curConfig.loc.val ∈ inst.target) ∧
        (∀ ρ : PartialRun (inst.ta.toTA hw),
          ρ.curTime = θ → ρ.curConfig.loc.val ∈ inst.target) }

/-! ### Part 2: Boolean register programs (`BitProg`) -/

/-- A single instruction of a Boolean register program (`BitProg`). Each instruction executes in
exactly 1 logical tick (2 time units in the compiled timed automaton). -/
inductive BitInstr where
  /-- Set register `dst := val` and jump to `next`. -/
  | setConst (dst : ℕ) (val : Bool) (next : ℕ)
  /-- Nondeterministically set `dst ∈ {false, true}` and jump to `next`. -/
  | nondet (dst : ℕ) (next : ℕ)
  /-- Set `dst := !(regs[a] && regs[b])` and jump to `next`. -/
  | nand (a b dst next : ℕ)
  /-- If `regs[r] = true` jump to `nextTrue`, else jump to `nextFalse`. -/
  | branch (r nextFalse nextTrue : ℕ)
  /-- If current tick `< targetTick` loop at the same `pc`; if `= targetTick` jump to `next`;
  if `> targetTick` deadlock (no outgoing transition). -/
  | waitUntil (targetTick next : ℕ)
  /-- Mark the current tick as bad (spawning a bad trap run at `2 * t`) and continue to `next`. -/
  | markBad (next : ℕ)
  /-- Halt cleanly (entering a safe sink location). -/
  | halt
  deriving DecidableEq, Repr, Inhabited

/-- A Boolean register program with `numRegs` bit registers and instruction list `instrs`. -/
@[ext]
structure BitProg where
  /-- Number of Boolean registers `R`. -/
  numRegs : ℕ
  /-- Program instructions indexed by `pc ∈ 0..instrs.length - 1`. -/
  instrs : List BitInstr
  /-- Minimum potentially good logical tick (every tick `< minGoodTick` is marked bad). -/
  minGoodTick : ℕ := 0
  deriving DecidableEq, Repr, Inhabited

/-- Every register read/written by an instruction is `< R`. -/
@[expose] def BitInstr.wellFormed (R : ℕ) : BitInstr → Bool
  | .setConst dst _ _ => decide (dst < R)
  | .nondet dst _ => decide (dst < R)
  | .nand a b dst _ => decide (a < R) && decide (b < R) && decide (dst < R)
  | .branch r _ _ => decide (r < R)
  | .waitUntil _ _ => true
  | .markBad _ => true
  | .halt => true

/-- A `BitProg` is well-formed if all register indices in all instructions are `< numRegs`. -/
@[expose] def BitProg.WellFormed (P : BitProg) : Prop :=
  P.instrs.all (BitInstr.wellFormed P.numRegs) = true

/-- One-tick small-step transition relation of `P` from `(t, pc, regs)` to `(t + 1, pc', regs')`. -/
@[expose] def BitProg.Step (P : BitProg) (t pc : ℕ) (regs : List Bool)
    (pc' : ℕ) (regs' : List Bool) : Prop :=
  pc < P.instrs.length ∧
  match P.instrs.getD pc .halt with
  | .setConst dst val next => pc' = next ∧ regs' = regs.set dst val
  | .nondet dst next => pc' = next ∧ (regs' = regs.set dst false ∨ regs' = regs.set dst true)
  | .nand a b dst next =>
      pc' = next ∧ regs' = regs.set dst (!(regs.getD a false && regs.getD b false))
  | .branch r nF nT =>
      regs' = regs ∧ pc' = (if regs.getD r false then nT else nF)
  | .waitUntil T next =>
      regs' = regs ∧ ((t < T ∧ pc' = pc) ∨ (t = T ∧ pc' = next))
  | .markBad next => pc' = next ∧ regs' = regs
  | .halt => False

/-- Reachability of `(t, pc, regs)` in `P` starting from `(0, 0, replicate R false)`. -/
inductive BitProg.Reach (P : BitProg) : ℕ → ℕ → List Bool → Prop
  | init : P.Reach 0 0 (List.replicate P.numRegs false)
  | step {t pc pc' : ℕ} {regs regs' : List Bool} :
      P.Reach t pc regs → P.Step t pc regs pc' regs' → P.Reach (t + 1) pc' regs'

/-- Reachability preserves the register list length `P.numRegs`. -/
lemma BitProg.Reach.length_eq {P : BitProg} {t pc : ℕ} {regs : List Bool}
    (h : P.Reach t pc regs) : regs.length = P.numRegs := by
  induction h with
  | init => simp
  | step _ hstep ih =>
    rcases hstep with ⟨_, hbody⟩
    cases hins : P.instrs.getD _ .halt <;> rw [hins] at hbody
    · rcases hbody with ⟨_, rfl⟩; simp [ih]
    · rcases hbody with ⟨_, rfl | rfl⟩ <;> simp [ih]
    · rcases hbody with ⟨_, rfl⟩; simp [ih]
    · rcases hbody with ⟨rfl, _⟩; exact ih
    · rcases hbody with ⟨rfl, _⟩; exact ih
    · rcases hbody with ⟨_, rfl⟩; exact ih
    · exact hbody.elim

/-- Tick `t` is bad in `P` if `t < P.minGoodTick` or some reachable state at tick `t` is at a
`markBad` instruction. -/
@[expose] def BitProg.BadTick (P : BitProg) (t : ℕ) : Prop :=
  t < P.minGoodTick ∨
    ∃ pc < P.instrs.length, ∃ regs : List Bool, ∃ next : ℕ,
      P.Reach t pc regs ∧ P.instrs.getD pc .halt = .markBad next

/-! ### Part 3: Compiling `BitProg` to `SyncInstance` -/

/-- Number of locations per instruction block (`1` entry + `2` tracks of `2*(R+1)` locations). -/
@[expose] def bpBlockLen (R : ℕ) : ℕ := 4 * R + 5

/-- Entry location of instruction `pc` (or `5 = loc_halt` if `pc ≥ M`). -/
@[expose] def bpPcLoc (R M pc : ℕ) : ℕ :=
  if pc < M then 6 + pc * bpBlockLen R else 5

/-- Phase-1 refresh location `(pc, tr, s)` for `tr ∈ {0, 1}` and `s ∈ 0..R`. -/
@[expose] def bpP1Loc (R pc tr s : ℕ) : ℕ :=
  6 + pc * bpBlockLen R + 1 + tr * (2 * R + 2) + s

/-- Phase-2 refresh location `(pc, tr, s)` for `tr ∈ {0, 1}` and `s ∈ 0..R`. -/
@[expose] def bpP2Loc (R pc tr s : ℕ) : ℕ :=
  6 + pc * bpBlockLen R + 1 + tr * (2 * R + 2) + (R + 1) + s

/-- Invariants for a single instruction block (`4 * R + 5` locations). -/
@[expose] def bpBlockInvs (R : ℕ) : List (List ConcreteAtom) :=
  let x := R
  let inv0 : List ConcreteAtom := [⟨x, .le, 0⟩]
  let inv1 : List ConcreteAtom := [⟨x, .le, 1⟩]
  let inv2 : List ConcreteAtom := [⟨x, .le, 2⟩]
  let trackInvs := List.replicate (R + 1) inv1 ++ List.replicate (R + 1) inv2
  [inv0] ++ trackInvs ++ trackInvs

/-- Edges for one 2-unit refresh track `(pc, tr)` applying optional register override `ov` and
jumping to `nextPc`. -/
@[expose] def bpTrackEdges (R M pc tr : ℕ) (ov : Option (ℕ × Bool)) (nextPc : ℕ) :
    List ConcreteEdge :=
  let x := R
  let p1Step : List ConcreteEdge :=
    (List.range R).flatMap fun i ↦
      let src := bpP1Loc R pc tr i
      let dst := bpP1Loc R pc tr (i + 1)
      match ov with
      | some (d, val) =>
          if d = i then
            if val then [⟨src, [⟨x, .eq, 1⟩], none, [i], dst⟩]
            else [⟨src, [⟨x, .eq, 1⟩], none, [], dst⟩]
          else
            [⟨src, [⟨x, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
             ⟨src, [⟨x, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩]
      | none =>
          [⟨src, [⟨x, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
           ⟨src, [⟨x, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩]
  let p1Done : ConcreteEdge := ⟨bpP1Loc R pc tr R, [⟨x, .eq, 1⟩], none, [], bpP2Loc R pc tr 0⟩
  let p2Step : List ConcreteEdge :=
    (List.range R).flatMap fun i ↦
      let src := bpP2Loc R pc tr i
      let dst := bpP2Loc R pc tr (i + 1)
      [⟨src, [⟨x, .eq, 2⟩, ⟨i, .eq, 1⟩], none, [], dst⟩,
       ⟨src, [⟨x, .eq, 2⟩, ⟨i, .ge, 2⟩], none, [i], dst⟩]
  let p2Done : ConcreteEdge :=
    ⟨bpP2Loc R pc tr R, [⟨x, .eq, 2⟩], none, [x], bpPcLoc R M nextPc⟩
  p1Step ++ [p1Done] ++ p2Step ++ [p2Done]

/-- All edges for instruction `pc` (`ins = instrs[pc]`). -/
@[expose] def bpInstrEdges (R M pc : ℕ) (ins : BitInstr) : List ConcreteEdge :=
  let x := R
  let tg := R + 1
  let entry := 6 + pc * bpBlockLen R
  let t0 := bpP1Loc R pc 0 0
  let t1 := bpP1Loc R pc 1 0
  match ins with
  | .setConst dst val next =>
      [⟨entry, [⟨x, .eq, 0⟩], none, [], t0⟩] ++ bpTrackEdges R M pc 0 (some (dst, val)) next
  | .nondet dst next =>
      [⟨entry, [⟨x, .eq, 0⟩], none, [], t0⟩,
       ⟨entry, [⟨x, .eq, 0⟩], none, [], t1⟩] ++
      bpTrackEdges R M pc 0 (some (dst, false)) next ++
      bpTrackEdges R M pc 1 (some (dst, true)) next
  | .nand a b dst next =>
      [⟨entry, [⟨x, .eq, 0⟩, ⟨a, .eq, 1⟩, ⟨b, .eq, 1⟩], none, [], t0⟩,
       ⟨entry, [⟨x, .eq, 0⟩, ⟨a, .eq, 0⟩], none, [], t1⟩,
       ⟨entry, [⟨x, .eq, 0⟩, ⟨b, .eq, 0⟩], none, [], t1⟩] ++
      bpTrackEdges R M pc 0 (some (dst, false)) next ++
      bpTrackEdges R M pc 1 (some (dst, true)) next
  | .branch r nF nT =>
      [⟨entry, [⟨x, .eq, 0⟩, ⟨r, .eq, 0⟩], none, [], t0⟩,
       ⟨entry, [⟨x, .eq, 0⟩, ⟨r, .eq, 1⟩], none, [], t1⟩] ++
      bpTrackEdges R M pc 0 none nF ++
      bpTrackEdges R M pc 1 none nT
  | .waitUntil T next =>
      [⟨entry, [⟨x, .eq, 0⟩, ⟨tg, .lt, 2 * T⟩], none, [], t0⟩,
       ⟨entry, [⟨x, .eq, 0⟩, ⟨tg, .eq, 2 * T⟩], none, [], t1⟩] ++
      bpTrackEdges R M pc 0 none pc ++
      bpTrackEdges R M pc 1 none next
  | .markBad next =>
      [⟨entry, [⟨x, .eq, 0⟩], none, [], 4⟩,
       ⟨entry, [⟨x, .eq, 0⟩], none, [], t0⟩] ++
      bpTrackEdges R M pc 0 none next
  | .halt =>
      [⟨entry, [⟨x, .eq, 0⟩], none, [], 5⟩]

/-- Compile a `BitProg` into a `SyncInstance`. Location layout:
- `0`: initial location (`inv: x ≤ 0`, in `target`)
- `1`: always-alive safe sink (`inv: ⊤`, in `target`)
- `2`: even-time parity loop (`inv: x ≤ 2`, in `target`)
- `3`: non-even-time bad trap (`inv: x < 2`, NOT in `target`)
- `4`: bad-tick trap (`inv: x ≤ 0`, NOT in `target`)
- `5`: program halt sink (`inv: ⊤`, in `target`)
- `6 + pc * (4 * R + 5)`: entry of instruction `pc` (`inv: x ≤ 0`, in `target`). -/
@[expose] def compileBitProg (P : BitProg) : SyncInstance :=
  let R := P.numRegs
  let M := P.instrs.length
  let x := R
  let numLocs := 6 + M * bpBlockLen R
  let baseInvs : List (List ConcreteAtom) :=
    [[⟨x, .le, 0⟩], [], [⟨x, .le, 2⟩], [⟨x, .lt, 2⟩], [⟨x, .le, 0⟩], []]
  let instrInvs := (List.range M).flatMap fun _ ↦ bpBlockInvs R
  let baseEdges : List ConcreteEdge :=
    [⟨0, [⟨x, .eq, 0⟩], none, [], 1⟩,
     ⟨0, [⟨x, .eq, 0⟩], none, [], 2⟩,
     ⟨0, [⟨x, .eq, 0⟩], none, [], bpPcLoc R M 0⟩,
     ⟨2, [⟨x, .eq, 2⟩], none, [x], 2⟩,
     ⟨2, [⟨x, .gt, 0⟩, ⟨x, .lt, 2⟩], none, [], 3⟩,
     ⟨2, [⟨x, .eq, 0⟩, ⟨R + 1, .lt, 2 * P.minGoodTick⟩], none, [], 4⟩]
  let instrEdges :=
    (List.range M).flatMap fun pc ↦ bpInstrEdges R M pc (P.instrs.getD pc .halt)
  let target := [0, 1, 2, 5] ++ (List.range (M * bpBlockLen R)).map (· + 6)
  { ta :=
      { numActions := 0
        numLocs := numLocs
        numClocks := R + 2
        initLoc := 0
        privLocs := []
        finalLocs := []
        invariants := baseInvs ++ instrInvs
        edges := baseEdges ++ instrEdges }
    target := target }

/-! ### Part 4: Well-formedness and helper lemmas -/

/-- Satisfaction of a concrete clock constraint `toConstraint n cs`. -/
lemma satisfies_toConstraint_iff {n : ℕ} {μ : Fin n → ℝ≥0} {cs : List ConcreteAtom} :
    satisfies μ (toConstraint n cs) ↔
      ∀ c ∈ cs, ∀ (h : c.clock < n), c.op.eval (μ ⟨c.clock, h⟩) c.bound := by
  simp only [satisfies_def, mem_toConstraint_iff]
  constructor
  · intro h c hc hlt
    exact h ⟨⟨c.clock, hlt⟩, c.op, c.bound⟩ ⟨c, hc, rfl, rfl, rfl⟩
  · rintro h a ⟨c, hc, hclk, hop, hbd⟩
    have hlt : c.clock < n := hclk ▸ a.clock.isLt
    have heval := h c hc hlt
    have ha : a.clock = ⟨c.clock, hlt⟩ := Fin.ext hclk.symm
    rw [ha, ← hop, ← hbd]
    exact heval

private lemma bpBlockInvs_length (R : ℕ) : (bpBlockInvs R).length = bpBlockLen R := by
  simp [bpBlockInvs, bpBlockLen]; omega

/-- Phase-1 locations are in bounds. -/
lemma bpP1Loc_lt {R M pc tr s : ℕ} (hpc : pc < M) (htr : tr < 2) (hs : s ≤ R) :
    bpP1Loc R pc tr s < 6 + M * bpBlockLen R := by
  simp only [bpP1Loc, bpBlockLen]
  have hmul : (pc + 1) * (4 * R + 5) ≤ M * (4 * R + 5) := Nat.mul_le_mul_right _ hpc
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have htr_le : tr ≤ 1 := by omega
  have htr_mul : tr * (2 * R + 2) ≤ 2 * R + 2 := by nlinarith
  omega

/-- Phase-2 locations are in bounds. -/
lemma bpP2Loc_lt {R M pc tr s : ℕ} (hpc : pc < M) (htr : tr < 2) (hs : s ≤ R) :
    bpP2Loc R pc tr s < 6 + M * bpBlockLen R := by
  simp only [bpP2Loc, bpBlockLen]
  have hmul : (pc + 1) * (4 * R + 5) ≤ M * (4 * R + 5) := Nat.mul_le_mul_right _ hpc
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have htr_le : tr ≤ 1 := by omega
  have htr_mul : tr * (2 * R + 2) ≤ 2 * R + 2 := by nlinarith
  omega

/-- Every instruction entry location is in bounds. -/
lemma bpPcLoc_lt (R M pc : ℕ) : bpPcLoc R M pc < 6 + M * bpBlockLen R := by
  unfold bpPcLoc
  split_ifs with h
  · have hmul : (pc + 1) * bpBlockLen R ≤ M * bpBlockLen R := Nat.mul_le_mul_right _ h
    simp only [bpBlockLen] at hmul ⊢
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · omega

private lemma bpTrackEdges_wf {R M pc tr : ℕ} (hpc : pc < M) (htr : tr < 2)
    (ov : Option (ℕ × Bool)) (nextPc : ℕ) :
    ∀ e ∈ bpTrackEdges R M pc tr ov nextPc,
      ConcreteEdge.wellFormedBool 0 (6 + M * bpBlockLen R) (R + 2) e = true := by
  intro e he
  simp only [bpTrackEdges, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨i, hi, he⟩ | rfl) | ⟨i, hi, he⟩) | rfl
  · have hi_le : i ≤ R := hi.le
    have hi1_le : i + 1 ≤ R := hi
    have hiR : i < R + 2 := by omega
    cases ov with
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
          bpP1Loc_lt hpc htr hi_le, bpP1Loc_lt hpc htr hi1_le, hiR]
    | some dv =>
      rcases dv with ⟨d, val⟩
      dsimp only at he
      split_ifs at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
          bpP1Loc_lt hpc htr hi_le, bpP1Loc_lt hpc htr hi1_le, hiR]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
          bpP1Loc_lt hpc htr hi_le, bpP1Loc_lt hpc htr hi1_le]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
            bpP1Loc_lt hpc htr hi_le, bpP1Loc_lt hpc htr hi1_le, hiR]
  · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
      bpP1Loc_lt hpc htr le_rfl, bpP2Loc_lt hpc htr (Nat.zero_le _)]
  · have hi_le : i ≤ R := hi.le
    have hi1_le : i + 1 ≤ R := hi
    have hiR : i < R + 2 := by omega
    rcases he with rfl | rfl <;>
      simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
        bpP2Loc_lt hpc htr hi_le, bpP2Loc_lt hpc htr hi1_le, hiR]
  · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def,
      bpP2Loc_lt hpc htr le_rfl, bpPcLoc_lt R M nextPc]

/-- `compileBitProg P` is a well-formed `ConcreteTA` whenever `P.WellFormed`. -/
theorem compileBitProg_wellFormed {P : BitProg} (hw : P.WellFormed) :
    (compileBitProg P).ta.WellFormed := by
  unfold compileBitProg; simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def]
  set R := P.numRegs
  set M := P.instrs.length
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have h0lt : 0 < 6 + M * bpBlockLen R := by omega
  have h1lt : 1 < 6 + M * bpBlockLen R := by omega
  have h2lt : 2 < 6 + M * bpBlockLen R := by omega
  have h3lt : 3 < 6 + M * bpBlockLen R := by omega
  have h4lt : 4 < 6 + M * bpBlockLen R := by omega
  have h5lt : 5 < 6 + M * bpBlockLen R := by omega
  refine ⟨⟨⟨⟨⟨⟨h0lt, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
      bpBlockInvs_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  · simp
  · simp
  · intro inv hinv atom hatom
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hinv
    rcases hinv with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, hinv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom; subst hatom
      simp [ConcreteAtom.wellFormedBool_def]
    · cases hatom
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom; subst hatom
      simp [ConcreteAtom.wellFormedBool_def]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom; subst hatom
      simp [ConcreteAtom.wellFormedBool_def]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom; subst hatom
      simp [ConcreteAtom.wellFormedBool_def]
    · cases hatom
    · simp only [bpBlockInvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hinv
      rcases hinv with ((rfl | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom; subst hatom;
         simp [ConcreteAtom.wellFormedBool_def])
  · intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc, hpc, he⟩
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h0lt, h1lt]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h0lt, h2lt]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h0lt,
        bpPcLoc_lt R M 0]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h2lt]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h2lt, h3lt]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, h2lt, h4lt]
    · have hpc' : pc < P.instrs.length := hpc
      have hget : P.instrs.getD pc .halt = P.instrs[pc] := by
        simp [List.getD_eq_getElem?_getD, hpc']
      rw [hget] at he
      have hins_wf : (P.instrs[pc]).wellFormed R = true :=
        List.all_eq_true.mp hw _ (List.getElem_mem hpc')
      have hentry_lt : 6 + pc * bpBlockLen R < 6 + M * bpBlockLen R := by
        have := bpPcLoc_lt R M pc; simp [bpPcLoc, hpc] at this; omega
      have ht0_lt : bpP1Loc R pc 0 0 < 6 + M * bpBlockLen R :=
        bpP1Loc_lt hpc (show 0 < 2 by omega) (Nat.zero_le _)
      have ht1_lt : bpP1Loc R pc 1 0 < 6 + M * bpBlockLen R :=
        bpP1Loc_lt hpc (show 1 < 2 by omega) (Nat.zero_le _)
      cases hins : P.instrs[pc] with
      | setConst dst val next =>
        rw [hins] at he
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
      | nondet dst next =>
        rw [hins] at he
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl) | he) | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht1_lt]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
        · exact bpTrackEdges_wf hpc (show 1 < 2 by omega) _ _ e he
      | nand a b dst next =>
        rw [hins] at he hins_wf
        simp only [BitInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hins_wf
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl | rfl) | he) | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt,
            show a < R + 2 by omega, show b < R + 2 by omega]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht1_lt,
            show a < R + 2 by omega]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht1_lt,
            show b < R + 2 by omega]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
        · exact bpTrackEdges_wf hpc (show 1 < 2 by omega) _ _ e he
      | branch r nF nT =>
        rw [hins] at he hins_wf
        simp only [BitInstr.wellFormed, decide_eq_true_eq] at hins_wf
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl) | he) | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt,
            show r < R + 2 by omega]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht1_lt,
            show r < R + 2 by omega]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
        · exact bpTrackEdges_wf hpc (show 1 < 2 by omega) _ _ e he
      | waitUntil T next =>
        rw [hins] at he
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl) | he) | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht1_lt]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
        · exact bpTrackEdges_wf hpc (show 1 < 2 by omega) _ _ e he
      | markBad next =>
        rw [hins] at he
        simp only [bpInstrEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl) | he
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, h4lt]
        · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, ht0_lt]
        · exact bpTrackEdges_wf hpc (show 0 < 2 by omega) _ _ e he
      | halt =>
        rw [hins] at he
        simp only [bpInstrEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, hentry_lt, h5lt]
  · simp [CompOp.evalZero_def]

/-! ### Part 5: Location invariants, valuations, and forward simulation -/

/-- Apply an optional single-register override `ov` to register list `regs`. -/
@[expose] def applyOverride (regs : List Bool) (ov : Option (ℕ × Bool)) : List Bool :=
  match ov with
  | none => regs
  | some (d, val) => regs.set d val

/-- Entry valuation encoding register vector `regs` at tick `t`: `b_i ∈ {0, 1}`, `x = 0`,
`t_glob = 2 * t`. -/
@[expose] def bpEntryVal (R t : ℕ) (regs : List Bool) : Fin (R + 2) → ℝ≥0 :=
  fun c ↦
    if c.val < R then (if regs.getD c.val false then (1 : ℝ≥0) else 0)
    else if c.val = R then 0
    else ((2 * t : ℕ) : ℝ≥0)

/-- Phase-1 valuation after sweeping registers `0 .. s - 1` at `x = 1`, `t_glob = 2 * t + 1`. -/
@[expose] def bpP1Val (R t s : ℕ) (regs regs' : List Bool) : Fin (R + 2) → ℝ≥0 :=
  fun c ↦
    if c.val < s then
      if regs'.getD c.val false then 0
      else (if regs.getD c.val false then (2 : ℝ≥0) else 1)
    else if c.val < R then
      (if regs.getD c.val false then (2 : ℝ≥0) else 1)
    else if c.val = R then 1
    else ((2 * t + 1 : ℕ) : ℝ≥0)

/-- Phase-2 valuation after sweeping registers `0 .. s - 1` at `x = 2`, `t_glob = 2 * t + 2`. -/
@[expose] def bpP2Val (R t s : ℕ) (regs regs' : List Bool) : Fin (R + 2) → ℝ≥0 :=
  fun c ↦
    if c.val < s then
      (if regs'.getD c.val false then (1 : ℝ≥0) else 0)
    else if c.val < R then
      if regs'.getD c.val false then (1 : ℝ≥0)
      else (if regs.getD c.val false then (3 : ℝ≥0) else 2)
    else if c.val = R then 2
    else ((2 * t + 2 : ℕ) : ℝ≥0)

private lemma bpBlockInvs_getD (R idx : ℕ) (hidx : idx < bpBlockLen R) :
    (bpBlockInvs R).getD idx [] =
      if idx = 0 then [⟨R, .le, 0⟩]
      else if idx < R + 2 then [⟨R, .le, 1⟩]
      else if idx < 2 * R + 3 then [⟨R, .le, 2⟩]
      else if idx < 3 * R + 4 then [⟨R, .le, 1⟩]
      else [⟨R, .le, 2⟩] := by
  simp only [bpBlockInvs, List.getD_eq_getElem?_getD]
  have h1 : (List.replicate (R + 1) ([⟨R, CompOp.le, 1⟩] : List ConcreteAtom) ++
      List.replicate (R + 1) ([⟨R, CompOp.le, 2⟩] : List ConcreteAtom)).length = 2 * R + 2 := by
    simp; omega
  rcases idx with _ | idx'
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, List.cons_append, List.getElem?_cons_succ,
      List.nil_append]
    by_cases hA : idx' < 2 * R + 2
    · rw [List.getElem?_append_left (by omega)]
      by_cases hB : idx' < R + 1
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [hB, show idx' + 1 < R + 2 by omega]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_replicate]
        have h1' : ¬ (idx' + 1 < R + 2) := by omega
        have h2' : idx' + 1 < 2 * R + 3 := by omega
        have h3' : idx' - (R + 1) < R + 1 := by omega
        simp [h1', h2', h3']
    · rw [List.getElem?_append_right (by omega), h1]
      have h1' : ¬ (idx' + 1 < R + 2) := by omega
      have h2' : ¬ (idx' + 1 < 2 * R + 3) := by omega
      by_cases hC : idx' - (2 * R + 2) < R + 1
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        have h3' : idx' + 1 < 3 * R + 4 := by omega
        simp [h1', h2', h3', hC]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_replicate]
        have h3' : ¬ (idx' + 1 < 3 * R + 4) := by omega
        have h4' : idx' - (2 * R + 2) - (R + 1) < R + 1 := by
          simp only [bpBlockLen] at hidx; omega
        simp [h1', h2', h3', h4']

/-- Lookup formula for the location invariant at location `l` in `compileBitProg P`. -/
lemma compileBitProg_inv_getD (P : BitProg) (l : ℕ)
    (hl : l < 6 + P.instrs.length * bpBlockLen P.numRegs) :
    (compileBitProg P).ta.invariants.getD l [] =
      if l = 0 then [⟨P.numRegs, .le, 0⟩]
      else if l = 1 then []
      else if l = 2 then [⟨P.numRegs, .le, 2⟩]
      else if l = 3 then [⟨P.numRegs, .lt, 2⟩]
      else if l = 4 then [⟨P.numRegs, .le, 0⟩]
      else if l = 5 then []
      else (bpBlockInvs P.numRegs).getD ((l - 6) % bpBlockLen P.numRegs) [] := by
  set R := P.numRegs
  set M := P.instrs.length
  simp only [compileBitProg, List.getD_eq_getElem?_getD]
  by_cases hl6 : l < 6
  · interval_cases l <;> rfl
  · have hge : 6 ≤ l := by omega
    rw [List.getElem?_append_right (by simp; omega)]
    have h6ne : l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2 ∧ l ≠ 3 ∧ l ≠ 4 ∧ l ≠ 5 := by omega
    simp only [h6ne.1, h6ne.2.1, h6ne.2.2.1, h6ne.2.2.2.1, h6ne.2.2.2.2.1, h6ne.2.2.2.2.2,
      ↓reduceIte, List.length_cons, List.length_nil]
    have hflat : ∀ (n k : ℕ), k < n * bpBlockLen R →
        ((List.range n).flatMap fun _ ↦ bpBlockInvs R)[k]? =
          (bpBlockInvs R)[k % bpBlockLen R]? := by
      intro n
      induction n with
      | zero => intro k hk; omega
      | succ n ih =>
        intro k hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hlen_l : ((List.range n).flatMap fun _ ↦ bpBlockInvs R).length =
            n * bpBlockLen R := by
          simp [List.length_flatMap, bpBlockInvs_length, List.map_const', List.sum_replicate]
        by_cases hkn : k < n * bpBlockLen R
        · rw [List.getElem?_append_left (by omega)]; exact ih k hkn
        · rw [List.getElem?_append_right (by omega), hlen_l]
          have hmod : k % bpBlockLen R = k - n * bpBlockLen R := by
            have hlt : k - n * bpBlockLen R < bpBlockLen R := by
              rw [Nat.add_mul, Nat.one_mul] at hk; omega
            have h1 : k = (k - n * bpBlockLen R) + n * bpBlockLen R := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          rw [hmod]
    have hsub_lt : l - 6 < M * bpBlockLen R := by omega
    rw [show l - (0 + 1 + 1 + 1 + 1 + 1 + 1) = l - 6 by omega, hflat M (l - 6) hsub_lt]

/-- Location invariant at an instruction entry location `6 + pc * bpBlockLen R`. -/
lemma inv_at_pcLoc {P : BitProg} {pc : ℕ} (hpc : pc < P.instrs.length) :
    (compileBitProg P).ta.invariants.getD (6 + pc * bpBlockLen P.numRegs) [] =
      [⟨P.numRegs, .le, 0⟩] := by
  have hlt : 6 + pc * bpBlockLen P.numRegs < 6 + P.instrs.length * bpBlockLen P.numRegs := by
    have := bpPcLoc_lt P.numRegs P.instrs.length pc
    unfold bpPcLoc at this; simp only [hpc, ↓reduceIte] at this; exact this
  rw [compileBitProg_inv_getD P _ hlt]
  have hne : 6 + pc * bpBlockLen P.numRegs ≠ 0 ∧ 6 + pc * bpBlockLen P.numRegs ≠ 1 ∧
      6 + pc * bpBlockLen P.numRegs ≠ 2 ∧ 6 + pc * bpBlockLen P.numRegs ≠ 3 ∧
      6 + pc * bpBlockLen P.numRegs ≠ 4 ∧ 6 + pc * bpBlockLen P.numRegs ≠ 5 := by omega
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.mul_mod_left]
  rw [bpBlockInvs_getD _ 0 (by simp [bpBlockLen])]; simp

/-- Location invariant at a Phase-1 location `bpP1Loc R pc tr s`. -/
lemma inv_at_p1Loc {P : BitProg} {pc tr s : ℕ}
    (hpc : pc < P.instrs.length) (htr : tr < 2) (hs : s ≤ P.numRegs) :
    (compileBitProg P).ta.invariants.getD (bpP1Loc P.numRegs pc tr s) [] =
      [⟨P.numRegs, .le, 1⟩] := by
  set R := P.numRegs
  have hlt := bpP1Loc_lt (M := P.instrs.length) hpc htr hs
  rw [compileBitProg_inv_getD P _ hlt]
  have hge6 : 6 ≤ bpP1Loc R pc tr s := by simp only [bpP1Loc]; omega
  have hne : bpP1Loc R pc tr s ≠ 0 ∧ bpP1Loc R pc tr s ≠ 1 ∧ bpP1Loc R pc tr s ≠ 2 ∧
      bpP1Loc R pc tr s ≠ 3 ∧ bpP1Loc R pc tr s ≠ 4 ∧ bpP1Loc R pc tr s ≠ 5 := by omega
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
  have hsub : bpP1Loc R pc tr s - 6 = (1 + tr * (2 * R + 2) + s) + pc * bpBlockLen R := by
    simp only [bpP1Loc]; omega
  have hrem_lt : 1 + tr * (2 * R + 2) + s < bpBlockLen R := by
    simp only [bpBlockLen]
    have : tr = 0 ∨ tr = 1 := by omega
    rcases this with rfl | rfl <;> omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt, bpBlockInvs_getD R _ hrem_lt]
  have : tr = 0 ∨ tr = 1 := by omega
  rcases this with rfl | rfl
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- Location invariant at a Phase-2 location `bpP2Loc R pc tr s`. -/
lemma inv_at_p2Loc {P : BitProg} {pc tr s : ℕ}
    (hpc : pc < P.instrs.length) (htr : tr < 2) (hs : s ≤ P.numRegs) :
    (compileBitProg P).ta.invariants.getD (bpP2Loc P.numRegs pc tr s) [] =
      [⟨P.numRegs, .le, 2⟩] := by
  set R := P.numRegs
  have hlt := bpP2Loc_lt (M := P.instrs.length) hpc htr hs
  rw [compileBitProg_inv_getD P _ hlt]
  have hge6 : 6 ≤ bpP2Loc R pc tr s := by simp only [bpP2Loc]; omega
  have hne : bpP2Loc R pc tr s ≠ 0 ∧ bpP2Loc R pc tr s ≠ 1 ∧ bpP2Loc R pc tr s ≠ 2 ∧
      bpP2Loc R pc tr s ≠ 3 ∧ bpP2Loc R pc tr s ≠ 4 ∧ bpP2Loc R pc tr s ≠ 5 := by omega
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
  have hsub : bpP2Loc R pc tr s - 6 =
      (1 + tr * (2 * R + 2) + (R + 1) + s) + pc * bpBlockLen R := by
    simp only [bpP2Loc]; omega
  have hrem_lt : 1 + tr * (2 * R + 2) + (R + 1) + s < bpBlockLen R := by
    simp only [bpBlockLen]
    have : tr = 0 ∨ tr = 1 := by omega
    rcases this with rfl | rfl <;> omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt, bpBlockInvs_getD R _ hrem_lt]
  have : tr = 0 ∨ tr = 1 := by omega
  rcases this with rfl | rfl
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- Lift a concrete edge in `(compileBitProg P).ta.edges` to an edge of the semantic TA. -/
lemma concreteEdge_mem_toTA {P : BitProg} (hw : P.WellFormed)
    {ce : ConcreteEdge} (hce : ce ∈ (compileBitProg P).ta.edges)
    (hsrc : ce.src < (compileBitProg P).ta.numLocs)
    (hdst : ce.dst < (compileBitProg P).ta.numLocs)
    (hact : ce.action = none) :
    ({ src := ⟨ce.src, hsrc⟩
       guard := toConstraint (P.numRegs + 2) ce.guard
       action := none
       reset := { c : Fin (P.numRegs + 2) | c.val ∈ ce.reset }
       dst := ⟨ce.dst, hdst⟩ } :
        Edge (Fin 0) (Fin (compileBitProg P).ta.numLocs) (Fin (P.numRegs + 2))) ∈
      ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)).edges := by
  refine ⟨ce, hce, ?_⟩
  simp [ConcreteEdge.toEdge?_def, hsrc, hdst, hact]; rfl

/-- Helper: construct a `Config` for `compileBitProg P` from a location invariant proof. -/
private def mkBPConfig {P : BitProg} (hw : P.WellFormed) (l : ℕ)
    (hl : l < (compileBitProg P).ta.numLocs) (μ : Fin (P.numRegs + 2) → ℝ≥0)
    (hinv : satisfies μ
      (toConstraint (P.numRegs + 2) ((compileBitProg P).ta.invariants.getD l []))) :
    Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)) :=
  ⟨⟨l, hl⟩, μ, hinv⟩

/-- Helper: take a single discrete step via a concrete edge `ce ∈ (compileBitProg P).ta.edges`. -/
private lemma reach_discrete_ce {P : BitProg} (hw : P.WellFormed) {θ : ℝ≥0}
    {c c' : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw))}
    (hr : Reachable _ θ c)
    {ce : ConcreteEdge} (hce : ce ∈ (compileBitProg P).ta.edges) (hact : ce.action = none)
    (hsrc : ce.src = c.loc.val) (hdst : ce.dst = c'.loc.val)
    (hguard : satisfies (c.val : Fin (P.numRegs + 2) → ℝ≥0) (toConstraint (P.numRegs + 2) ce.guard))
    (hrst : IsReset (c.val : Fin (P.numRegs + 2) → ℝ≥0) (c'.val : Fin (P.numRegs + 2) → ℝ≥0)
      { x : Fin (P.numRegs + 2) | x.val ∈ ce.reset }) :
    Reachable _ θ c' := by
  have hsrc_lt : ce.src < (compileBitProg P).ta.numLocs := hsrc ▸ c.loc.isLt
  have hdst_lt : ce.dst < (compileBitProg P).ta.numLocs := hdst ▸ c'.loc.isLt
  refine Reachable.discrete hr ⟨concreteEdge_mem_toTA hw hce hsrc_lt hdst_lt hact,
    Fin.ext hsrc, Fin.ext hdst, hguard, hrst⟩

/-- Forward simulation of one 2-unit refresh track `(pc, tr)` from `bpP1Loc R pc tr 0` at `2 * t`
to `bpPcLoc R M nextPc` at `2 * (t + 1)`. -/
private lemma reach_track_forward {P : BitProg} (hw : P.WellFormed)
    {t pc tr : ℕ} (hpc : pc < P.instrs.length) (htr : tr < 2)
    {ov : Option (ℕ × Bool)} {nextPc : ℕ}
    (htrack : ∀ e ∈ bpTrackEdges P.numRegs P.instrs.length pc tr ov nextPc,
      e ∈ (compileBitProg P).ta.edges)
    {regs : List Bool} (hregs : regs.length = P.numRegs)
    {c0 : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw))}
    (hr0 : Reachable _ ((2 * t : ℕ) : ℝ≥0) c0)
    (hloc0 : c0.loc.val = bpP1Loc P.numRegs pc tr 0)
    (hval0 : (c0.val : Fin (P.numRegs + 2) → ℝ≥0) = bpEntryVal P.numRegs t regs) :
    ∃ c' : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)),
      Reachable _ ((2 * (t + 1) : ℕ) : ℝ≥0) c' ∧
      c'.loc.val = bpPcLoc P.numRegs P.instrs.length nextPc ∧
      (c'.val : Fin (P.numRegs + 2) → ℝ≥0) =
        bpEntryVal P.numRegs (t + 1) (applyOverride regs ov) := by
  set R := P.numRegs
  set M := P.instrs.length
  let A := (compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)
  let regs' := applyOverride regs ov
  -- Step 1: delay 1 at `bpP1Loc R pc tr 0` to reach `bpP1Val R t 0 regs regs'`.
  have hshift1 : shiftVal (bpEntryVal R t regs) 1 = bpP1Val R t 0 regs regs' := by
    funext c
    simp only [shiftVal_def, bpEntryVal, bpP1Val, Nat.not_lt_zero, ↓reduceIte]
    split_ifs <;> norm_num
  have hp1_0_inv : satisfies (bpP1Val R t 0 regs regs')
      (toConstraint (R + 2) ((compileBitProg P).ta.invariants.getD (bpP1Loc R pc tr 0) [])) := by
    rw [inv_at_p1Loc hpc htr (Nat.zero_le _), satisfies_toConstraint_iff]
    rintro c hc hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    simp [CompOp.eval_def, bpP1Val, R]
  let cP1_0 : Config A := mkBPConfig hw (bpP1Loc R pc tr 0)
    (bpP1Loc_lt hpc htr (Nat.zero_le _)) (bpP1Val R t 0 regs regs') hp1_0_inv
  have hrP1_0 : Reachable A ((2 * t + 1 : ℕ) : ℝ≥0) cP1_0 := by
    have hdel : DelayStep A c0 1 cP1_0 :=
      delayStep_iff.mpr ⟨Fin.ext hloc0.symm, by
        change bpP1Val R t 0 regs regs' = shiftVal (c0.val : Fin (R + 2) → ℝ≥0) 1
        rw [show (c0.val : Fin (R + 2) → ℝ≥0) = bpEntryVal R t regs from hval0]
        exact hshift1.symm⟩
    have htime : ((2 * t : ℕ) : ℝ≥0) + 1 = ((2 * t + 1 : ℕ) : ℝ≥0) := by push_cast; ring
    rw [← htime]
    exact Reachable.delay hr0 hdel
  -- Step 2: sweep Phase 1 (`k = 0 .. R`) with zero delay.
  have hp1_sweep : ∀ k ≤ R,
      ∃ ck : Config A,
        Reachable A ((2 * t + 1 : ℕ) : ℝ≥0) ck ∧
        ck.loc.val = bpP1Loc R pc tr k ∧
        (ck.val : Fin (R + 2) → ℝ≥0) = bpP1Val R t k regs regs' := by
    intro k hk
    induction k with
    | zero => exact ⟨cP1_0, hrP1_0, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ck, hrk, hlock, hvalk⟩ := ih (by omega)
      have hkR : k < R := by omega
      have hnew_bit : regs'.getD k false = match ov with
          | none => regs.getD k false
          | some (idx, val) => if idx = k then val else regs.getD k false := by
        cases ov with
        | none => rfl
        | some dv =>
          rcases dv with ⟨idx, val⟩
          dsimp only [regs', applyOverride]
          by_cases h : idx = k
          · subst h
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hregs]; exact hkR)]
            simp
          · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, h]
      let ce : ConcreteEdge :=
        match ov with
        | some (idx, val) =>
            if idx = k then
              if val then ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩], none, [k], bpP1Loc R pc tr (k + 1)⟩
              else ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩], none, [], bpP1Loc R pc tr (k + 1)⟩
            else if regs.getD k false then
              ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩, ⟨k, .eq, 2⟩], none, [k], bpP1Loc R pc tr (k + 1)⟩
            else
              ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩, ⟨k, .eq, 1⟩], none, [], bpP1Loc R pc tr (k + 1)⟩
        | none =>
            if regs.getD k false then
              ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩, ⟨k, .eq, 2⟩], none, [k], bpP1Loc R pc tr (k + 1)⟩
            else
              ⟨bpP1Loc R pc tr k, [⟨R, .eq, 1⟩, ⟨k, .eq, 1⟩], none, [], bpP1Loc R pc tr (k + 1)⟩
      have hce_mem : ce ∈ (compileBitProg P).ta.edges := by
        apply htrack
        simp only [bpTrackEdges, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; refine ⟨k, hkR, ?_⟩
        cases ov with
        | none => dsimp [ce]; split_ifs <;> simp
        | some dv =>
          rcases dv with ⟨idx, val⟩; dsimp [ce]
          by_cases h : idx = k
          · subst h; cases val <;> simp
          · simp only [h, ↓reduceIte]; split_ifs <;> simp
      have hce_act : ce.action = none := by
        cases ov with
        | none => dsimp [ce]; split_ifs <;> rfl
        | some dv => rcases dv with ⟨idx, val⟩; dsimp [ce]; split_ifs <;> rfl
      have hce_src : ce.src = ck.loc.val := by
        rw [hlock]; cases ov with
        | none => dsimp [ce]; split_ifs <;> rfl
        | some dv => rcases dv with ⟨idx, val⟩; dsimp [ce]; split_ifs <;> rfl
      have hce_dst : ce.dst = bpP1Loc R pc tr (k + 1) := by
        cases ov with
        | none => dsimp [ce]; split_ifs <;> rfl
        | some dv => rcases dv with ⟨idx, val⟩; dsimp [ce]; split_ifs <;> rfl
      have hinv_next : satisfies (bpP1Val R t (k + 1) regs regs')
          (toConstraint (R + 2)
            ((compileBitProg P).ta.invariants.getD (bpP1Loc R pc tr (k + 1)) [])) := by
        rw [inv_at_p1Loc hpc htr hk, satisfies_toConstraint_iff]
        rintro c hc hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp [CompOp.eval_def, bpP1Val, R, show ¬ (P.numRegs ≤ k) by omega]
      let ck1 : Config A := mkBPConfig hw (bpP1Loc R pc tr (k + 1))
        (bpP1Loc_lt hpc htr hk) (bpP1Val R t (k + 1) regs regs') hinv_next
      have hguard : satisfies (ck.val : Fin (R + 2) → ℝ≥0) (toConstraint (R + 2) ce.guard) := by
        rw [hvalk]
        change satisfies (bpP1Val R t k regs regs') (toConstraint (R + 2) ce.guard)
        rw [satisfies_toConstraint_iff]
        rintro c hc hlt
        cases ov with
        | none =>
          dsimp [ce] at hc
          cases hbk : regs.getD k false <;> rw [hbk] at hc <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hc <;>
            (rcases hc with rfl | rfl
             · simp [CompOp.eval_def, bpP1Val, show ¬ (R < k) by omega]
             · simp only [CompOp.eval_def, bpP1Val, lt_self_iff_false, hkR, hbk, ↓reduceIte,
                 Bool.false_eq_true, Nat.cast_one, Nat.cast_ofNat])
        | some dv =>
          rcases dv with ⟨idx, val⟩; dsimp [ce] at hc
          by_cases h : idx = k
          · subst idx; cases val <;>
              simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
                List.not_mem_nil, or_false] at hc <;>
              (subst hc; simp [CompOp.eval_def, bpP1Val, show ¬ (R < k) by omega])
          · simp only [h, ↓reduceIte] at hc
            cases hbk : regs.getD k false <;> rw [hbk] at hc <;>
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hc <;>
              (rcases hc with rfl | rfl
               · simp [CompOp.eval_def, bpP1Val, show ¬ (R < k) by omega]
               · simp only [CompOp.eval_def, bpP1Val, lt_self_iff_false, hkR, hbk, ↓reduceIte,
                   Bool.false_eq_true, Nat.cast_one, Nat.cast_ofNat])
      have hrst : IsReset (ck.val : Fin (R + 2) → ℝ≥0) (ck1.val : Fin (R + 2) → ℝ≥0)
          { x : Fin (R + 2) | x.val ∈ ce.reset } := by
        rw [hvalk]
        have hrst_k : ∀ (x : Fin (R + 2)),
            (x.val ∈ ce.reset) ↔ (x.val = k ∧ regs'.getD k false = true) := by
          intro x
          rw [hnew_bit]
          cases ov with
          | none =>
            dsimp [ce]; cases regs.getD k false <;> simp
          | some dv =>
            rcases dv with ⟨idx, val⟩; dsimp [ce]
            by_cases h : idx = k
            · subst h; cases val <;> simp
            · simp only [h, ↓reduceIte]; cases regs.getD k false <;> simp
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hx' := (hrst_k x).mp hx
          simp only [ck1, mkBPConfig, bpP1Val, hx'.1, Nat.lt_succ_self, ↓reduceIte, hx'.2]
        · change ¬ (x.val ∈ ce.reset) at hx
          have hnot : ¬ (x.val = k ∧ regs'.getD k false = true) :=
            fun h ↦ hx ((hrst_k x).mpr h)
          by_cases hxk : x.val = k
          · have hxf : regs'.getD k false = false :=
              Bool.eq_false_iff.mpr fun ht ↦ hnot ⟨hxk, ht⟩
            simp only [ck1, mkBPConfig, bpP1Val, hxk, Nat.lt_succ_self, lt_self_iff_false,
              ↓reduceIte, hxf, Bool.false_eq_true, hkR]
          · simp only [ck1, mkBPConfig, bpP1Val]
            have hlt_iff : x.val < k + 1 ↔ x.val < k := by omega
            simp only [hlt_iff]
      exact ⟨ck1, reach_discrete_ce hw hrk hce_mem hce_act hce_src hce_dst hguard hrst, rfl, rfl⟩
  obtain ⟨cP1_R, hrP1_R, hlocP1_R, hvalP1_R⟩ := hp1_sweep R le_rfl
  -- Step 3: take `p1Done` (`bpP1Loc R pc tr R → bpP2Loc R pc tr 0`) at `x = 1`.
  let ceMid : ConcreteEdge := ⟨bpP1Loc R pc tr R, [⟨R, .eq, 1⟩], none, [], bpP2Loc R pc tr 0⟩
  have hceMid_mem : ceMid ∈ (compileBitProg P).ta.edges :=
    htrack ceMid (by simp [bpTrackEdges, ceMid])
  have hinv_p2_0 : satisfies (bpP1Val R t R regs regs')
      (toConstraint (R + 2) ((compileBitProg P).ta.invariants.getD (bpP2Loc R pc tr 0) [])) := by
    rw [inv_at_p2Loc hpc htr (Nat.zero_le _), satisfies_toConstraint_iff]
    rintro c hc hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    simp [CompOp.eval_def, bpP1Val, R]
  let cP2_0_pre : Config A := mkBPConfig hw (bpP2Loc R pc tr 0)
    (bpP2Loc_lt hpc htr (Nat.zero_le _)) (bpP1Val R t R regs regs') hinv_p2_0
  have hrP2_0_pre : Reachable A ((2 * t + 1 : ℕ) : ℝ≥0) cP2_0_pre :=
    reach_discrete_ce hw hrP1_R hceMid_mem rfl hlocP1_R.symm rfl
      (by
        rw [hvalP1_R]
        change satisfies (bpP1Val R t R regs regs') (toConstraint (R + 2) ceMid.guard)
        rw [satisfies_toConstraint_iff]
        rintro c hc hlt; simp only [ceMid, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; simp [CompOp.eval_def, bpP1Val])
      ⟨fun x hx ↦ (by change x.val ∈ ([] : List ℕ) at hx; cases hx), fun x _ ↦ by
        change bpP1Val R t R regs regs' x = cP1_R.val x; rw [hvalP1_R]⟩
  -- Step 4: delay 1 at `bpP2Loc R pc tr 0` to reach `bpP2Val R t 0 regs regs'`.
  have hshift2 : shiftVal (bpP1Val R t R regs regs') 1 = bpP2Val R t 0 regs regs' := by
    funext c
    simp only [shiftVal_def, bpP1Val, bpP2Val, Nat.not_lt_zero, ↓reduceIte]
    split_ifs <;> first | (norm_num; done) | (push_cast; rw [add_assoc]; norm_num)
  have hinv_p2_0' : satisfies (bpP2Val R t 0 regs regs')
      (toConstraint (R + 2) ((compileBitProg P).ta.invariants.getD (bpP2Loc R pc tr 0) [])) := by
    rw [inv_at_p2Loc hpc htr (Nat.zero_le _), satisfies_toConstraint_iff]
    rintro c hc hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    simp [CompOp.eval_def, bpP2Val, R]
  let cP2_0 : Config A := mkBPConfig hw (bpP2Loc R pc tr 0)
    (bpP2Loc_lt hpc htr (Nat.zero_le _)) (bpP2Val R t 0 regs regs') hinv_p2_0'
  have hrP2_0 : Reachable A ((2 * t + 2 : ℕ) : ℝ≥0) cP2_0 := by
    have hdel : DelayStep A cP2_0_pre 1 cP2_0 :=
      delayStep_iff.mpr ⟨rfl, by exact hshift2.symm⟩
    have htime : ((2 * t + 1 : ℕ) : ℝ≥0) + 1 = ((2 * t + 2 : ℕ) : ℝ≥0) := by push_cast; ring
    rw [← htime]; exact Reachable.delay hrP2_0_pre hdel
  -- Step 5: sweep Phase 2 (`k = 0 .. R`) with zero delay.
  have hp2_sweep : ∀ k ≤ R,
      ∃ ck : Config A,
        Reachable A ((2 * t + 2 : ℕ) : ℝ≥0) ck ∧
        ck.loc.val = bpP2Loc R pc tr k ∧
        (ck.val : Fin (R + 2) → ℝ≥0) = bpP2Val R t k regs regs' := by
    intro k hk
    induction k with
    | zero => exact ⟨cP2_0, hrP2_0, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ck, hrk, hlock, hvalk⟩ := ih (by omega)
      have hkR : k < R := by omega
      let ce : ConcreteEdge :=
        if regs'.getD k false then
          ⟨bpP2Loc R pc tr k, [⟨R, .eq, 2⟩, ⟨k, .eq, 1⟩], none, [], bpP2Loc R pc tr (k + 1)⟩
        else
          ⟨bpP2Loc R pc tr k, [⟨R, .eq, 2⟩, ⟨k, .ge, 2⟩], none, [k], bpP2Loc R pc tr (k + 1)⟩
      have hce_mem : ce ∈ (compileBitProg P).ta.edges := by
        apply htrack
        simp only [bpTrackEdges, List.mem_append, List.mem_flatMap, List.mem_range]
        left; right; refine ⟨k, hkR, ?_⟩
        dsimp [ce]; split_ifs <;> simp
      have hce_act : ce.action = none := by dsimp [ce]; split_ifs <;> rfl
      have hce_src : ce.src = ck.loc.val := by rw [hlock]; dsimp [ce]; split_ifs <;> rfl
      have hce_dst : ce.dst = bpP2Loc R pc tr (k + 1) := by dsimp [ce]; split_ifs <;> rfl
      have hinv_next : satisfies (bpP2Val R t (k + 1) regs regs')
          (toConstraint (R + 2)
            ((compileBitProg P).ta.invariants.getD (bpP2Loc R pc tr (k + 1)) [])) := by
        rw [inv_at_p2Loc hpc htr hk, satisfies_toConstraint_iff]
        rintro c hc hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp [CompOp.eval_def, bpP2Val, R, show ¬ (P.numRegs ≤ k) by omega]
      let ck1 : Config A := mkBPConfig hw (bpP2Loc R pc tr (k + 1))
        (bpP2Loc_lt hpc htr hk) (bpP2Val R t (k + 1) regs regs') hinv_next
      have hguard : satisfies (ck.val : Fin (R + 2) → ℝ≥0) (toConstraint (R + 2) ce.guard) := by
        rw [hvalk]
        change satisfies (bpP2Val R t k regs regs') (toConstraint (R + 2) ce.guard)
        rw [satisfies_toConstraint_iff]
        rintro c hc hlt
        dsimp [ce] at hc
        cases hbk : regs'.getD k false <;> rw [hbk] at hc <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hc
        · rcases hc with rfl | rfl
          · simp [CompOp.eval_def, bpP2Val, show ¬ (R < k) by omega]
          · simp only [CompOp.eval_def, bpP2Val, show ¬ (k < k) by omega, ↓reduceIte, hkR, hbk,
              Bool.false_eq_true]
            split_ifs <;> norm_num
        · rcases hc with rfl | rfl
          · simp [CompOp.eval_def, bpP2Val, show ¬ (R < k) by omega]
          · simp only [CompOp.eval_def, bpP2Val, lt_self_iff_false, hkR, hbk, ↓reduceIte,
              Nat.cast_one]
      have hrst : IsReset (ck.val : Fin (R + 2) → ℝ≥0) (ck1.val : Fin (R + 2) → ℝ≥0)
          { x : Fin (R + 2) | x.val ∈ ce.reset } := by
        rw [hvalk]
        have hrst_k : ∀ (x : Fin (R + 2)),
            (x.val ∈ ce.reset) ↔ (x.val = k ∧ regs'.getD k false = false) := by
          intro x; dsimp [ce]; cases regs'.getD k false <;> simp
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hx' := (hrst_k x).mp hx
          simp only [ck1, mkBPConfig, bpP2Val, hx'.1, Nat.lt_succ_self, ↓reduceIte, hx'.2,
            Bool.false_eq_true]
        · change ¬ (x.val ∈ ce.reset) at hx
          have hnot : ¬ (x.val = k ∧ regs'.getD k false = false) :=
            fun h ↦ hx ((hrst_k x).mpr h)
          by_cases hxk : x.val = k
          · have hxt : regs'.getD k false = true :=
              Bool.eq_true_of_not_eq_false fun hf ↦ hnot ⟨hxk, hf⟩
            simp only [ck1, mkBPConfig, bpP2Val, hxk, Nat.lt_succ_self, lt_self_iff_false,
              ↓reduceIte, hxt, hkR]
          · simp only [ck1, mkBPConfig, bpP2Val]
            have hlt_iff : x.val < k + 1 ↔ x.val < k := by omega
            simp only [hlt_iff]
      exact ⟨ck1, reach_discrete_ce hw hrk hce_mem hce_act hce_src hce_dst hguard hrst, rfl, rfl⟩
  obtain ⟨cP2_R, hrP2_R, hlocP2_R, hvalP2_R⟩ := hp2_sweep R le_rfl
  -- Step 6: take `p2Done` (`bpP2Loc R pc tr R → bpPcLoc R M nextPc`), resetting `x = R`.
  let ceDone : ConcreteEdge :=
    ⟨bpP2Loc R pc tr R, [⟨R, .eq, 2⟩], none, [R], bpPcLoc R M nextPc⟩
  have hceDone_mem : ceDone ∈ (compileBitProg P).ta.edges :=
    htrack ceDone (by simp [bpTrackEdges, ceDone])
  have hinv_end : satisfies (bpEntryVal R (t + 1) regs')
      (toConstraint (R + 2) ((compileBitProg P).ta.invariants.getD (bpPcLoc R M nextPc) [])) := by
    unfold bpPcLoc
    split_ifs with hlt
    · rw [inv_at_pcLoc hlt, satisfies_toConstraint_iff]
      rintro c hc hclt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp [CompOp.eval_def, bpEntryVal, R]
    · rw [compileBitProg_inv_getD P 5 (by omega)]
      simp [satisfies_toConstraint_iff]
  let cEnd : Config A := mkBPConfig hw (bpPcLoc R M nextPc)
    (bpPcLoc_lt R M nextPc) (bpEntryVal R (t + 1) regs') hinv_end
  have hrEnd : Reachable A ((2 * (t + 1) : ℕ) : ℝ≥0) cEnd := by
    have htime : 2 * t + 2 = 2 * (t + 1) := by omega
    rw [← htime]
    refine reach_discrete_ce hw hrP2_R hceDone_mem rfl hlocP2_R.symm rfl ?_ ?_
    · rw [hvalP2_R]
      change satisfies (bpP2Val R t R regs regs') (toConstraint (R + 2) ceDone.guard)
      rw [satisfies_toConstraint_iff]
      rintro c hc hlt; simp only [ceDone, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp [CompOp.eval_def, bpP2Val]
    · rw [hvalP2_R]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change x.val ∈ [R] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp [cEnd, mkBPConfig, bpEntryVal, hx]
      · change ¬ (x.val ∈ [R]) at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [cEnd, mkBPConfig, bpEntryVal, bpP2Val, hx, ↓reduceIte]
        by_cases hlt : x.val < R
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]; exact_mod_cast htime.symm
  exact ⟨cEnd, hrEnd, rfl, rfl⟩

/-- Forward simulation: every reachable `BitProg` state `(t, pc, regs)` is realized by a reachable
configuration of `compileBitProg P` at time `2 * t`. -/
theorem compileBitProg_reach_forward {P : BitProg} (hw : P.WellFormed)
    {t pc : ℕ} {regs : List Bool} (hreach : P.Reach t pc regs) :
    ∃ c : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)),
      Reachable _ ((2 * t : ℕ) : ℝ≥0) c ∧
      c.loc.val = bpPcLoc P.numRegs P.instrs.length pc ∧
      (c.val : Fin (P.numRegs + 2) → ℝ≥0) = bpEntryVal P.numRegs t regs := by
  let R := P.numRegs
  let M := P.instrs.length
  let A := (compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)
  induction hreach with
  | init =>
    have hval0 : (zeroVal : Fin (R + 2) → ℝ≥0) = bpEntryVal R 0 (List.replicate R false) := by
      funext c
      simp only [zeroVal_def, bpEntryVal]
      by_cases h1 : c.val < R
      · have hget : (List.replicate R false).getD c.val false = false := by
          simp [List.getD_eq_getElem?_getD, h1]
        simp only [h1, ↓reduceIte, hget, Bool.false_eq_true]
      · by_cases h2 : c.val = R
        · simp [h2]
        · simp only [h1, h2, ↓reduceIte, mul_zero, Nat.cast_zero]
    let ce0 : ConcreteEdge := ⟨0, [⟨R, .eq, 0⟩], none, [], bpPcLoc R M 0⟩
    have hce0_mem : ce0 ∈ (compileBitProg P).ta.edges := by simp [compileBitProg, ce0, R, M]
    have hinv0 : satisfies (bpEntryVal R 0 (List.replicate R false))
        (toConstraint (R + 2) ((compileBitProg P).ta.invariants.getD (bpPcLoc R M 0) [])) := by
      unfold bpPcLoc
      split_ifs with h0
      · rw [inv_at_pcLoc h0, satisfies_toConstraint_iff]
        rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp [CompOp.eval_def, bpEntryVal, R]
      · rw [compileBitProg_inv_getD P 5 (by omega)]; simp [satisfies_toConstraint_iff]
    let c0 : Config A := mkBPConfig hw (bpPcLoc R M 0) (bpPcLoc_lt R M 0)
      (bpEntryVal R 0 (List.replicate R false)) hinv0
    have hr0 : Reachable A 0 c0 :=
      reach_discrete_ce hw Reachable.init hce0_mem rfl rfl rfl
        (by
          change satisfies (zeroVal : Fin (R + 2) → ℝ≥0) (toConstraint (R + 2) ce0.guard)
          rw [satisfies_toConstraint_iff]
          rintro c hc hlt; simp only [ce0, List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; simp [CompOp.eval_def, zeroVal_def])
        ⟨fun x hx ↦ (by change x.val ∈ ([] : List ℕ) at hx; cases hx), fun x _ ↦ by
          change bpEntryVal R 0 (List.replicate R false) x = zeroVal x
          exact congrFun hval0.symm x⟩
    exact ⟨c0, by simpa using hr0, rfl, rfl⟩
  | @step t pc pc' regs regs' hreach_prev hstep ih =>
    obtain ⟨cprev, hrprev, hlocprev, hvalprev⟩ := ih
    have hregs_len : regs.length = R := hreach_prev.length_eq
    rcases hstep with ⟨hpc, hbody⟩
    have hloc_entry : cprev.loc.val = 6 + pc * bpBlockLen R := by
      rw [hlocprev]; unfold bpPcLoc; dsimp only [R, M]; simp only [hpc, ↓reduceIte]
    have hinstr_sub : ∀ e ∈ bpInstrEdges R M pc (P.instrs.getD pc .halt),
        e ∈ (compileBitProg P).ta.edges := by
      intro e he
      simp only [compileBitProg, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨pc, hpc, he⟩
    have goTrack : ∀ (tr : ℕ) (htr : tr < 2) (ov : Option (ℕ × Bool))
        (gd : List ConcreteAtom),
        (⟨6 + pc * bpBlockLen R, gd, none, [], bpP1Loc R pc tr 0⟩ : ConcreteEdge) ∈
          bpInstrEdges R M pc (P.instrs.getD pc .halt) →
        (∀ e ∈ bpTrackEdges R M pc tr ov pc',
          e ∈ bpInstrEdges R M pc (P.instrs.getD pc .halt)) →
        satisfies (bpEntryVal R t regs) (toConstraint (R + 2) gd) →
        regs' = applyOverride regs ov →
        ∃ c : Config A,
          Reachable A ((2 * (t + 1) : ℕ) : ℝ≥0) c ∧
          c.loc.val = bpPcLoc R M pc' ∧
          (c.val : Fin (R + 2) → ℝ≥0) = bpEntryVal R (t + 1) regs' := by
      intro tr htr ov gd hdisp htr_sub hgd hregs'
      have hinv_p1 : satisfies (bpEntryVal R t regs)
          (toConstraint (R + 2)
            ((compileBitProg P).ta.invariants.getD (bpP1Loc R pc tr 0) [])) := by
        rw [inv_at_p1Loc hpc htr (Nat.zero_le _), satisfies_toConstraint_iff]
        rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp [CompOp.eval_def, bpEntryVal, R]
      let cp1 : Config A := mkBPConfig hw (bpP1Loc R pc tr 0)
        (bpP1Loc_lt hpc htr (Nat.zero_le _)) (bpEntryVal R t regs) hinv_p1
      have hrp1 : Reachable A ((2 * t : ℕ) : ℝ≥0) cp1 :=
        reach_discrete_ce hw hrprev (hinstr_sub _ hdisp) rfl hloc_entry.symm rfl
          (by rw [hvalprev]; exact hgd)
          ⟨fun x hx ↦ (by change x.val ∈ ([] : List ℕ) at hx; cases hx), fun x _ ↦ by
            change bpEntryVal R t regs x = cprev.val x; rw [hvalprev]⟩
      rw [hregs']
      exact reach_track_forward hw hpc htr (fun e he ↦ hinstr_sub e (htr_sub e he))
        hregs_len hrp1 rfl rfl
    have hins_wf : (P.instrs.getD pc .halt).wellFormed R = true := by
      have hget : P.instrs.getD pc .halt = P.instrs[pc] := by
        simp [List.getD_eq_getElem?_getD, hpc]
      rw [hget]
      exact List.all_eq_true.mp hw _ (List.getElem_mem hpc)
    cases hins : P.instrs.getD pc .halt with
    | setConst dst val next =>
      rw [hins] at hbody
      rcases hbody with ⟨rfl, hregs'⟩
      exact goTrack 0 (by omega) (some (dst, val)) [⟨R, .eq, 0⟩]
        (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
        (by
          rw [satisfies_toConstraint_iff]
          rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp [CompOp.eval_def, bpEntryVal])
        hregs'
    | nondet dst next =>
      rw [hins] at hbody
      rcases hbody with ⟨rfl, hregs' | hregs'⟩
      · exact goTrack 0 (by omega) (some (dst, false)) [⟨R, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            simp [CompOp.eval_def, bpEntryVal])
          hregs'
      · exact goTrack 1 (by omega) (some (dst, true)) [⟨R, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            simp [CompOp.eval_def, bpEntryVal])
          hregs'
    | nand a b dst next =>
      rw [hins] at hbody hins_wf
      simp only [BitInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hins_wf
      rcases hbody with ⟨rfl, hregs'⟩
      cases ha : regs.getD a false <;> cases hb : regs.getD b false
      · exact goTrack 1 (by omega) (some (dst, true)) [⟨R, .eq, 0⟩, ⟨a, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, ha, hins_wf.1.1, lt_self_iff_false,
                ↓reduceIte, Bool.false_eq_true, Nat.cast_zero])
          (by rw [ha, hb] at hregs'; exact hregs')
      · exact goTrack 1 (by omega) (some (dst, true)) [⟨R, .eq, 0⟩, ⟨a, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, ha, hins_wf.1.1, lt_self_iff_false,
                ↓reduceIte, Bool.false_eq_true, Nat.cast_zero])
          (by rw [ha, hb] at hregs'; exact hregs')
      · exact goTrack 1 (by omega) (some (dst, true)) [⟨R, .eq, 0⟩, ⟨b, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, hb, hins_wf.1.2, lt_self_iff_false,
                ↓reduceIte, Bool.false_eq_true, Nat.cast_zero])
          (by rw [ha, hb] at hregs'; exact hregs')
      · exact goTrack 0 (by omega) (some (dst, false)) [⟨R, .eq, 0⟩, ⟨a, .eq, 1⟩, ⟨b, .eq, 1⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, ha, hb, hins_wf.1.1, hins_wf.1.2,
                lt_self_iff_false, ↓reduceIte, Nat.cast_zero, Nat.cast_one])
          (by rw [ha, hb] at hregs'; exact hregs')
    | branch r nF nT =>
      rw [hins] at hbody hins_wf
      simp only [BitInstr.wellFormed, decide_eq_true_eq] at hins_wf
      rcases hbody with ⟨hregs', hpc'⟩
      cases hr : regs.getD r false
      · rw [hr] at hpc'; simp only [Bool.false_eq_true, ↓reduceIte] at hpc'; subst hpc'
        exact goTrack 0 (by omega) none [⟨R, .eq, 0⟩, ⟨r, .eq, 0⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, hr, hins_wf, lt_self_iff_false,
                ↓reduceIte, Bool.false_eq_true, Nat.cast_zero])
          hregs'
      · rw [hr] at hpc'; simp only [↓reduceIte] at hpc'; subst hpc'
        exact goTrack 1 (by omega) none [⟨R, .eq, 0⟩, ⟨r, .eq, 1⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp only [CompOp.eval_def, bpEntryVal, hr, hins_wf, lt_self_iff_false,
                ↓reduceIte, Nat.cast_zero, Nat.cast_one])
          hregs'
    | waitUntil T next =>
      rw [hins] at hbody
      rcases hbody with ⟨hregs', ⟨hlt, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact goTrack 0 (by omega) none [⟨R, .eq, 0⟩, ⟨R + 1, .lt, 2 * T⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simp [CompOp.eval_def, bpEntryVal]
            · simp only [CompOp.eval_def, bpEntryVal, show ¬ (R + 1 < R) by omega,
                show ¬ (R + 1 = R) by omega, ↓reduceIte]
              exact_mod_cast (show 2 * t < 2 * T by omega))
          hregs'
      · exact goTrack 1 (by omega) none [⟨R, .eq, 0⟩, ⟨R + 1, .eq, 2 * t⟩]
          (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
          (by
            rw [satisfies_toConstraint_iff]
            rintro c hc hlt'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp [CompOp.eval_def, bpEntryVal, show ¬ (R + 1 < R) by omega])
          hregs'
    | markBad next =>
      rw [hins] at hbody
      rcases hbody with ⟨rfl, hregs'⟩
      exact goTrack 0 (by omega) none [⟨R, .eq, 0⟩]
        (by rw [hins]; simp [bpInstrEdges]) (fun e he ↦ by rw [hins]; simp [bpInstrEdges, he])
        (by
          rw [satisfies_toConstraint_iff]
          rintro c hc hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp [CompOp.eval_def, bpEntryVal])
        hregs'
    | halt => rw [hins] at hbody; exact hbody.elim

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem BitInstr.wellFormed_def (R : ℕ) (ins : BitInstr) :
    ins.wellFormed R = match ins with
      | .setConst dst _ _ => decide (dst < R)
      | .nondet dst _ => decide (dst < R)
      | .nand a b dst _ => decide (a < R) && decide (b < R) && decide (dst < R)
      | .branch r _ _ => decide (r < R)
      | .waitUntil _ _ => true
      | .markBad _ => true
      | .halt => true := by
  cases ins <;> rfl

theorem BitProg.WellFormed_def (P : BitProg) :
    P.WellFormed = (P.instrs.all (BitInstr.wellFormed P.numRegs) = true) := rfl

theorem bpBlockLen_def (R : ℕ) : bpBlockLen R = 4 * R + 5 := rfl

theorem bpPcLoc_def (R M pc : ℕ) :
    bpPcLoc R M pc = if pc < M then 6 + pc * bpBlockLen R else 5 := rfl

theorem bpP1Loc_def (R pc tr s : ℕ) :
    bpP1Loc R pc tr s = 6 + pc * bpBlockLen R + 1 + tr * (2 * R + 2) + s := rfl

theorem bpP2Loc_def (R pc tr s : ℕ) :
    bpP2Loc R pc tr s = 6 + pc * bpBlockLen R + 1 + tr * (2 * R + 2) + (R + 1) + s := rfl

theorem bpBlockInvs_def (R : ℕ) :
    bpBlockInvs R =
      (let trackInvs := List.replicate (R + 1) [⟨R, .le, 1⟩] ++
        List.replicate (R + 1) [⟨R, .le, 2⟩]
       [[⟨R, .le, 0⟩]] ++ trackInvs ++ trackInvs) := rfl

theorem bpTrackEdges_def (R M pc tr : ℕ) (ov : Option (ℕ × Bool)) (nextPc : ℕ) :
    bpTrackEdges R M pc tr ov nextPc =
      ((List.range R).flatMap fun i ↦
        let src := bpP1Loc R pc tr i
        let dst := bpP1Loc R pc tr (i + 1)
        match ov with
        | some (d, val) =>
            if d = i then
              if val then [⟨src, [⟨R, .eq, 1⟩], none, [i], dst⟩]
              else [⟨src, [⟨R, .eq, 1⟩], none, [], dst⟩]
            else
              [⟨src, [⟨R, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
               ⟨src, [⟨R, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩]
        | none =>
            [⟨src, [⟨R, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
             ⟨src, [⟨R, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩]) ++
      [⟨bpP1Loc R pc tr R, [⟨R, .eq, 1⟩], none, [], bpP2Loc R pc tr 0⟩] ++
      ((List.range R).flatMap fun i ↦
        [⟨bpP2Loc R pc tr i, [⟨R, .eq, 2⟩, ⟨i, .eq, 1⟩], none, [], bpP2Loc R pc tr (i + 1)⟩,
         ⟨bpP2Loc R pc tr i, [⟨R, .eq, 2⟩, ⟨i, .ge, 2⟩], none, [i], bpP2Loc R pc tr (i + 1)⟩]) ++
      [⟨bpP2Loc R pc tr R, [⟨R, .eq, 2⟩], none, [R], bpPcLoc R M nextPc⟩] := rfl

theorem bpInstrEdges_def (R M pc : ℕ) (ins : BitInstr) :
    bpInstrEdges R M pc ins =
      (let entry := 6 + pc * bpBlockLen R
       let t0 := bpP1Loc R pc 0 0
       let t1 := bpP1Loc R pc 1 0
       match ins with
       | .setConst dst val next =>
           [⟨entry, [⟨R, .eq, 0⟩], none, [], t0⟩] ++ bpTrackEdges R M pc 0 (some (dst, val)) next
       | .nondet dst next =>
           [⟨entry, [⟨R, .eq, 0⟩], none, [], t0⟩, ⟨entry, [⟨R, .eq, 0⟩], none, [], t1⟩] ++
           bpTrackEdges R M pc 0 (some (dst, false)) next ++
           bpTrackEdges R M pc 1 (some (dst, true)) next
       | .nand a b dst next =>
           [⟨entry, [⟨R, .eq, 0⟩, ⟨a, .eq, 1⟩, ⟨b, .eq, 1⟩], none, [], t0⟩,
            ⟨entry, [⟨R, .eq, 0⟩, ⟨a, .eq, 0⟩], none, [], t1⟩,
            ⟨entry, [⟨R, .eq, 0⟩, ⟨b, .eq, 0⟩], none, [], t1⟩] ++
           bpTrackEdges R M pc 0 (some (dst, false)) next ++
           bpTrackEdges R M pc 1 (some (dst, true)) next
       | .branch r nF nT =>
           [⟨entry, [⟨R, .eq, 0⟩, ⟨r, .eq, 0⟩], none, [], t0⟩,
            ⟨entry, [⟨R, .eq, 0⟩, ⟨r, .eq, 1⟩], none, [], t1⟩] ++
           bpTrackEdges R M pc 0 none nF ++ bpTrackEdges R M pc 1 none nT
       | .waitUntil T next =>
           [⟨entry, [⟨R, .eq, 0⟩, ⟨R + 1, .lt, 2 * T⟩], none, [], t0⟩,
            ⟨entry, [⟨R, .eq, 0⟩, ⟨R + 1, .eq, 2 * T⟩], none, [], t1⟩] ++
           bpTrackEdges R M pc 0 none pc ++ bpTrackEdges R M pc 1 none next
       | .markBad next =>
           [⟨entry, [⟨R, .eq, 0⟩], none, [], 4⟩, ⟨entry, [⟨R, .eq, 0⟩], none, [], t0⟩] ++
           bpTrackEdges R M pc 0 none next
       | .halt => [⟨entry, [⟨R, .eq, 0⟩], none, [], 5⟩]) := by
  cases ins <;> rfl

theorem compileBitProg_def (P : BitProg) :
    compileBitProg P =
      (let R := P.numRegs; let M := P.instrs.length
       { ta :=
           { numActions := 0, numLocs := 6 + M * bpBlockLen R, numClocks := R + 2, initLoc := 0,
             privLocs := [], finalLocs := [],
             invariants := [[⟨R, .le, 0⟩], [], [⟨R, .le, 2⟩], [⟨R, .lt, 2⟩], [⟨R, .le, 0⟩], []] ++
               (List.range M).flatMap (fun _ ↦ bpBlockInvs R),
             edges :=
               [⟨0, [⟨R, .eq, 0⟩], none, [], 1⟩, ⟨0, [⟨R, .eq, 0⟩], none, [], 2⟩,
                ⟨0, [⟨R, .eq, 0⟩], none, [], bpPcLoc R M 0⟩, ⟨2, [⟨R, .eq, 2⟩], none, [R], 2⟩,
                ⟨2, [⟨R, .gt, 0⟩, ⟨R, .lt, 2⟩], none, [], 3⟩,
                ⟨2, [⟨R, .eq, 0⟩, ⟨R + 1, .lt, 2 * P.minGoodTick⟩], none, [], 4⟩] ++
               (List.range M).flatMap (fun pc ↦ bpInstrEdges R M pc (P.instrs.getD pc .halt)) }
         target := [0, 1, 2, 5] ++ (List.range (M * bpBlockLen R)).map (· + 6) }) := rfl

theorem applyOverride_def (regs : List Bool) (ov : Option (ℕ × Bool)) :
    applyOverride regs ov = match ov with | none => regs | some (d, val) => regs.set d val := by
  cases ov <;> rfl

theorem bpEntryVal_def (R t : ℕ) (regs : List Bool) :
    bpEntryVal R t regs = fun c ↦
      if c.val < R then (if regs.getD c.val false then (1 : ℝ≥0) else 0)
      else if c.val = R then 0 else ((2 * t : ℕ) : ℝ≥0) := rfl

theorem bpP1Val_def (R t s : ℕ) (regs regs' : List Bool) :
    bpP1Val R t s regs regs' = fun c ↦
      if c.val < s then
        if regs'.getD c.val false then 0 else (if regs.getD c.val false then (2 : ℝ≥0) else 1)
      else if c.val < R then (if regs.getD c.val false then (2 : ℝ≥0) else 1)
      else if c.val = R then 1 else ((2 * t + 1 : ℕ) : ℝ≥0) := rfl

theorem bpP2Val_def (R t s : ℕ) (regs regs' : List Bool) :
    bpP2Val R t s regs regs' = fun c ↦
      if c.val < s then (if regs'.getD c.val false then (1 : ℝ≥0) else 0)
      else if c.val < R then
        if regs'.getD c.val false then (1 : ℝ≥0)
        else (if regs.getD c.val false then (3 : ℝ≥0) else 2)
      else if c.val = R then 2 else ((2 * t + 2 : ℕ) : ℝ≥0) := rfl

end Papers.arxiv_2610_15478
