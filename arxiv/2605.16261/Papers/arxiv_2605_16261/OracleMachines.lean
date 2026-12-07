module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.Enumeration
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Computability.Primrec.List

/-!
# Effective Enumeration and Simulation of Polynomial-Time Oracle Machines

This module constructs an effective (`Primcodable`) representation `OracleMachineDesc` of
deterministic polynomial-time multi-tape oracle Turing machines with one binary oracle channel,
proves a primitive recursive simulator (`primrec_runOracleDescFuel_of_oracle`), establishes
exact query-length boundedness (`runOracleDescFuel_congr_oracle`), builds an enumeration
`enumOracleDesc : ℕ → OracleMachineDesc` hitting every polynomial-time oracle machine infinitely
often (`exists_enumOracleDesc_of_computableInPolyTimeWithOracle`), and defines the primitive
recursive query decoder `decodeOracleQuery` for `encPair encBits encNat`.

## Main definitions

* `Papers.«arxiv-2605.16261».OracleMachineDesc`: finite table + polynomial clock encoding a
  deterministic multi-tape oracle Turing machine.
* `Papers.«arxiv-2605.16261».runOracleDesc`: clocked deterministic execution against any oracle
  `ans : List Bool → Bool`.
* `Papers.«arxiv-2605.16261».enumOracleDesc`: primitive recursive enumeration containing every
  `OracleMachineDesc` infinitely often.
* `Papers.«arxiv-2605.16261».decodeOracleQuery`: primitive recursive inverse of
  `encPair encBits encNat`.

## Main results

* `Papers.«arxiv-2605.16261».runOracleDescFuel_congr_oracle`: a `fuel`-step run depends only on
  oracle answers on queries of length `< fuel`.
* `Papers.«arxiv-2605.16261».exists_enumOracleDesc_of_computableInPolyTimeWithOracle`: every
  `ComputableInPolyTimeWithOracle A f encUnary encNat` is realized identically on all unary inputs
  by `enumOracleDesc l` for infinitely many `l : ℕ`.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Complexity Cslib.Probability Cslib.Turing Encodable Turing Turing.MultiTapeTM

/-! ### Decoding `encPair encBits encNat` queries -/

/-- Step function for primitive recursive `unframe`/`dropFrame` parsing.
State is `((mode : ℕ), (acc : List Bool))`:
* `mode = 0`: expect header bit (`true` → `mode = 1`, `false` → `mode = 2` done framing).
* `mode = 1`: read framed payload bit `b`, append to `acc`, return to `mode = 0`.
* `mode = 2`: read unframed suffix bits (collected into second output when decoding). -/
private def unframeStep (st : (ℕ × List Bool) × List Bool) (b : Bool) :
    (ℕ × List Bool) × List Bool :=
  if st.1.1 = 0 then
    if b then ((1, st.1.2), st.2) else ((2, st.1.2), st.2)
  else if st.1.1 = 1 then
    ((0, st.1.2 ++ [b]), st.2)
  else
    ((2, st.1.2), st.2 ++ [b])

private theorem unframeStep_foldl_mode2 (a b w : List Bool) :
    w.foldl unframeStep ((2, a), b) = ((2, a), b ++ w) := by
  induction w generalizing b with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, unframeStep]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [ih, List.append_assoc, List.singleton_append]

private theorem unframeStep_foldl_frame (x u a : List Bool) :
    (frame x ++ u).foldl unframeStep ((0, a), []) = ((2, a ++ x), u) := by
  induction x generalizing a with
  | nil =>
    rw [frame_nil, List.singleton_append, List.foldl_cons, unframeStep]
    simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]
    simpa using unframeStep_foldl_mode2 a [] u
  | cons hd tl ih =>
    rw [frame_cons, List.cons_append, List.cons_append, List.foldl_cons, unframeStep]
    simp only [↓reduceIte]
    rw [List.foldl_cons, unframeStep]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [ih, List.append_assoc, List.singleton_append]

/-- `bitsToNat q.bits = q` for every `q : ℕ`. -/
theorem bitsToNat_bits (q : ℕ) : bitsToNat q.bits = q := by
  rw [bitsToNat_eq]
  induction q using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit m b (fun hm ↦ by cases b <;> simp_all), List.foldr_cons, ih]

/-- `Nat.bits` is primitive recursive. -/
theorem primrec_nat_bits : Primrec Nat.bits := by
  let step : List Bool × Bool → Bool → List Bool × Bool := fun acc b ↦
    if acc.2 then (if b then (acc.1 ++ [false], true) else (acc.1 ++ [true], false))
    else (acc.1 ++ [b], false)
  have hfold_eq : ∀ (L acc : List Bool) (c : Bool),
      L.foldl step (acc, c) =
        (acc ++ (if c then (if L.all id then List.replicate L.length false else NatSucc.incr true L)
          else L), c && L.all id) := by
    intro L
    induction L with
    | nil => intro acc c; cases c <;> simp
    | cons hd tl ih =>
      intro acc c
      rw [List.foldl_cons]
      cases c with
      | false =>
        simp only [step, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        rw [ih (acc ++ [hd]) false]
        simp [List.append_assoc]
      | true =>
        cases hd with
        | false =>
          simp only [step, ↓reduceIte, Bool.false_eq_true, List.all_cons, id_eq, Bool.false_and,
            Bool.true_and, NatSucc.incr]
          rw [ih (acc ++ [true]) false]
          simp [List.append_assoc]
        | true =>
          simp only [step, ↓reduceIte, List.all_cons, id_eq, Bool.true_and, NatSucc.incr]
          rw [ih (acc ++ [false]) true]
          cases htl : tl.all id <;> simp [List.append_assoc, List.replicate_succ]
  have hincr_eq : ∀ L : List Bool,
      (let p := L.foldl step ([], true); if p.2 then p.1 ++ [true] else p.1) =
        NatSucc.incr true L := by
    intro L
    rw [hfold_eq L [] true]
    simp only [List.nil_append, Bool.true_and]
    cases hall : L.all id with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
        rcases hall with ⟨rfl, htl⟩
        simp [NatSucc.incr, List.replicate_succ, ih htl]
  have hstep : Primrec₂ fun (_ : List Bool) (arg : (List Bool × Bool) × Bool) ↦
      step arg.1 arg.2 := by
    have hacc : Primrec fun z : List Bool × ((List Bool × Bool) × Bool) ↦ z.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hc : Primrec fun z : List Bool × ((List Bool × Bool) × Bool) ↦ z.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hb : Primrec fun z : List Bool × ((List Bool × Bool) × Bool) ↦ z.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hbrTT := Primrec.pair
      (Primrec.list_append.comp hacc (Primrec.const [false])) (Primrec.const true)
    have hbrTF := Primrec.pair
      (Primrec.list_append.comp hacc (Primrec.const [true])) (Primrec.const false)
    have hbrF := Primrec.pair
      (Primrec.list_append.comp hacc (Primrec.list_cons.comp hb (Primrec.const [])))
      (Primrec.const false)
    exact Primrec₂.mk <| (Primrec.ite (Primrec.eq.comp hc (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) hbrTT hbrTF) hbrF).of_eq fun z ↦ by
        rcases z with ⟨_, ⟨⟨acc, c⟩, b⟩⟩
        cases c <;> cases b <;> simp [step]
  have hfold : Primrec fun L : List Bool ↦ L.foldl step ([], true) :=
    Primrec.list_foldl Primrec.id (Primrec.const ([], true)) hstep
  have hincr : Primrec fun L : List Bool ↦ NatSucc.incr true L :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hfold) (Primrec.const true))
      (Primrec.list_append.comp (Primrec.fst.comp hfold) (Primrec.const [true]))
      (Primrec.fst.comp hfold)).of_eq fun L ↦ by
        have := hincr_eq L
        cases h : (L.foldl step ([], true)).2 <;> simpa [h] using this
  have hrec : Primrec (Nat.rec ([] : List Bool) (fun _ ih ↦ NatSucc.incr true ih)) :=
    Primrec.nat_rec₁ ([] : List Bool) (Primrec₂.mk <| hincr.comp Primrec.snd)
  exact hrec.of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change NatSucc.incr true (Nat.rec ([] : List Bool) (fun _ ih ↦ NatSucc.incr true ih) n) =
        (n + 1).bits
      rw [NatSucc.bits_succ, ih]

/-- Primitive recursive decoder for `encPair encBits encNat`: returns `some (x, q)` iff
`w = encPair encBits encNat (x, q)`. -/
def decodeOracleQuery (w : List Bool) : Option (List Bool × ℕ) :=
  let res := w.foldl unframeStep ((0, []), [])
  let x := res.1.2
  let q := bitsToNat res.2
  if frame x ++ q.bits = w then some (x, q) else none

/-- `decodeOracleQuery w = some (x, q) ↔ w = encPair encBits encNat (x, q)`. -/
theorem decodeOracleQuery_eq_some_iff {w : List Bool} {x : List Bool} {q : ℕ} :
    decodeOracleQuery w = some (x, q) ↔ w = encPair encBits encNat (x, q) := by
  constructor
  · intro h
    dsimp only [decodeOracleQuery] at h
    split_ifs at h with heq
    cases h
    simpa [encPair_apply, encBits, encNat_apply] using heq.symm
  · rintro rfl
    simp only [decodeOracleQuery, encPair_apply, encBits, Function.Embedding.refl_apply,
      encNat_apply]
    rw [unframeStep_foldl_frame x q.bits [], List.nil_append, bitsToNat_bits]
    simp only [↓reduceIte]

/-- `decodeOracleQuery (encPair encBits encNat (x, q)) = some (x, q)`. -/
theorem decodeOracleQuery_encPair (x : List Bool) (q : ℕ) :
    decodeOracleQuery (encPair encBits encNat (x, q)) = some (x, q) :=
  decodeOracleQuery_eq_some_iff.mpr rfl

/-- `frame` is primitive recursive. -/
theorem primrec_frame : Primrec frame := by
  have hflat : Primrec fun w : List Bool ↦ w.flatMap fun b ↦ [true, b] :=
    Primrec.list_flatMap Primrec.id
      (Primrec₂.mk <| Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  exact (Primrec.list_append.comp hflat (Primrec.const [false])).of_eq fun _ ↦ rfl

/-- `decodeOracleQuery` is primitive recursive. -/
theorem primrec_decodeOracleQuery : Primrec decodeOracleQuery := by
  have hstep : Primrec₂ fun (_ : List Bool)
      (arg : ((ℕ × List Bool) × List Bool) × Bool) ↦ unframeStep arg.1 arg.2 := by
    have hm : Primrec fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.1.1.1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have ha : Primrec fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.1.1.2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have hu : Primrec fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hb : Primrec fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.2 := Primrec.snd.comp Primrec.snd
    have h0 : PrimrecPred fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.1.1.1 = 0 := Primrec.eq.comp hm (Primrec.const 0)
    have h1 : PrimrecPred fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.1.1.1 = 1 := Primrec.eq.comp hm (Primrec.const 1)
    have hbt : PrimrecPred fun z : List Bool × (((ℕ × List Bool) × List Bool) × Bool) ↦
        z.2.2 = true := Primrec.eq.comp hb (Primrec.const true)
    have hbr0 := Primrec.ite hbt
      (Primrec.pair (Primrec.pair (Primrec.const 1) ha) hu)
      (Primrec.pair (Primrec.pair (Primrec.const 2) ha) hu)
    have hbr1 := Primrec.pair (Primrec.pair (Primrec.const 0)
      (Primrec.list_append.comp ha (Primrec.list_cons.comp hb (Primrec.const [])))) hu
    have hbr2 := Primrec.pair (Primrec.pair (Primrec.const 2) ha)
      (Primrec.list_append.comp hu (Primrec.list_cons.comp hb (Primrec.const [])))
    exact Primrec₂.mk <| (Primrec.ite h0 hbr0 (Primrec.ite h1 hbr1 hbr2)).of_eq fun z ↦ by
      rcases z with ⟨_, ⟨⟨⟨m, a⟩, u⟩, b⟩⟩
      cases b <;> simp [unframeStep]
  have hfold : Primrec fun w : List Bool ↦ w.foldl unframeStep ((0, []), []) :=
    Primrec.list_foldl Primrec.id (Primrec.const ((0, []), [])) hstep
  have hx : Primrec fun w : List Bool ↦ (w.foldl unframeStep ((0, []), [])).1.2 :=
    Primrec.snd.comp (Primrec.fst.comp hfold)
  have hq : Primrec fun w : List Bool ↦ bitsToNat (w.foldl unframeStep ((0, []), [])).2 :=
    primrec_bitsToNat.comp (Primrec.snd.comp hfold)
  have hcond : PrimrecPred fun w : List Bool ↦
      frame (w.foldl unframeStep ((0, []), [])).1.2 ++
        (bitsToNat (w.foldl unframeStep ((0, []), [])).2).bits = w :=
    Primrec.eq.comp (Primrec.list_append.comp (primrec_frame.comp hx) (primrec_nat_bits.comp hq))
      Primrec.id
  exact Primrec.ite hcond (Primrec.option_some.comp (Primrec.pair hx hq)) (Primrec.const none)

/-! ### Raw tapes and finite transition tables -/

/-- Encode `SignType` as `0` (neg), `1` (zero), `2` (pos). -/
def signToNat : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- Raw `Primcodable` bidirectional tape `(left, head, right)` representing a `BiTape Bool`. -/
abbrev RawTape : Type := (List (Option Bool) × Option Bool) × List (Option Bool)

/-- Empty raw tape. -/
def rawTapeNil : RawTape := (([], none), [])

/-- Construct a raw tape initialized with a word `w` starting at position `0`. -/
def rawTapeMk₁ (w : List Bool) : RawTape :=
  (([], w.head?), w.tail.map some)

/-- Integer-indexed read of a `RawTape`. -/
def rawTapeRead (t : RawTape) : ℤ → Option Bool
  | .ofNat 0 => t.1.2
  | .ofNat (n + 1) => (t.2[n]?).getD none
  | .negSucc n => (t.1.1[n]?).getD none

/-- Write an optional symbol to the head cell of a `RawTape`. -/
def rawTapeWrite (t : RawTape) (s : Option (Option Bool)) : RawTape :=
  match s with
  | none => t
  | some v => ((t.1.1, v), t.2)

/-- Move a `RawTape` head according to `dir` (`0` = left, `1` = stay, `2` = right). -/
def rawTapeMove (t : RawTape) (dir : ℕ) : RawTape :=
  if dir = 0 then
    ((t.1.1.tail, t.1.1.head?.getD none), t.1.2 :: t.2)
  else if dir = 2 then
    ((t.1.2 :: t.1.1, t.2.head?.getD none), t.2.tail)
  else t

/-- Apply one tape action `(writeOpt, dir)` to a `RawTape`. -/
def rawTapeStep (t : RawTape) (act : Option (Option Bool) × ℕ) : RawTape :=
  rawTapeMove (rawTapeWrite t act.1) act.2

/-- Relation asserting that a `RawTape` represents a `BiTape Bool` at every integer offset. -/
def RawTapeEquiv (rt : RawTape) (bt : BiTape Bool) : Prop :=
  ∀ z : ℤ, rawTapeRead rt z = bt.read z

private theorem rawTapeEquiv_nil : RawTapeEquiv rawTapeNil BiTape.nil := by
  intro z
  rw [BiTape.read_nil]
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem rawTapeEquiv_mk₁ (w : List Bool) : RawTapeEquiv (rawTapeMk₁ w) (BiTape.mk₁ w) := by
  intro z
  rw [BiTape.read_mk₁]
  cases w with
  | nil =>
    cases z with
    | ofNat n => cases n <;> simp [rawTapeRead, rawTapeMk₁]
    | negSucc n => simp [rawTapeRead, rawTapeMk₁]
  | cons hd tl =>
    cases z with
    | ofNat n =>
      cases n with
      | zero => simp [rawTapeRead, rawTapeMk₁]
      | succ n =>
        simp only [rawTapeRead, rawTapeMk₁, List.tail_cons, List.getElem?_map,
          Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
          List.getElem?_cons_succ]
        cases tl[n]? <;> rfl
    | negSucc n => simp [rawTapeRead, rawTapeMk₁]

private theorem rawTapeRead_moveLeft (t : RawTape) (z : ℤ) :
    rawTapeRead (rawTapeMove t 0) z = rawTapeRead t (z - 1) := by
  simp only [rawTapeMove, ↓reduceIte]
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change t.1.1.head?.getD none = (t.1.1[0]?).getD none
      cases t.1.1 <;> rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have h : Int.ofNat (n + 1 + 1) - 1 = Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [h]; rfl
  | negSucc n =>
    change (t.1.1.tail[n]?).getD none = (t.1.1[n + 1]?).getD none
    cases t.1.1 <;> simp

private theorem rawTapeRead_moveRight (t : RawTape) (z : ℤ) :
    rawTapeRead (rawTapeMove t 2) z = rawTapeRead t (z + 1) := by
  simp only [rawTapeMove, OfNat.ofNat_ne_zero, ↓reduceIte]
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change t.2.head?.getD none = (t.2[0]?).getD none
      cases t.2 <;> rfl
    | succ n =>
      change (t.2.tail[n]?).getD none = (t.2[n + 1]?).getD none
      cases t.2 <;> simp
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [h]; rfl

private theorem rawTapeEquiv_step {rt : RawTape} {bt : BiTape Bool}
    (h : RawTapeEquiv rt bt) (act : Option (Option Bool) × SignType) :
    RawTapeEquiv (rawTapeStep rt (act.1, signToNat act.2)) (bt.step act) := by
  have hw : RawTapeEquiv (rawTapeWrite rt act.1) (act.1.elim bt bt.write) := by
    cases hact : act.1 with
    | none => simpa [rawTapeWrite] using h
    | some v =>
      intro z
      rw [Option.elim_some, BiTape.read_write]
      cases z with
      | ofNat n =>
        cases n with
        | zero => simp [rawTapeRead, rawTapeWrite]
        | succ n =>
          have hne : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
          simp only [hne, ↓reduceIte]
          exact h (Int.ofNat (n + 1))
      | negSucc n =>
        have hne : Int.negSucc n ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        exact h (Int.negSucc n)
  intro z
  unfold rawTapeStep BiTape.step
  cases hd : act.2 with
  | neg =>
    simpa [signToNat, BiTape.read_moveLeft, rawTapeRead_moveLeft] using hw (z - 1)
  | zero =>
    simpa [signToNat, rawTapeMove] using hw z
  | pos =>
    simpa [signToNat, BiTape.read_moveRight, rawTapeRead_moveRight] using hw (z + 1)

private theorem primrec_rawTapeWrite : Primrec₂ rawTapeWrite := by
  have hsome : Primrec₂ fun (arg : RawTape × Option (Option Bool)) (v : Option Bool) ↦
      ((arg.1.1.1, v), arg.1.2) :=
    Primrec₂.mk <| Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact Primrec₂.mk <| (Primrec.option_casesOn Primrec.snd Primrec.fst hsome).of_eq fun arg ↦ by
    cases arg.2 <;> rfl

private theorem primrec_rawTapeMove : Primrec₂ rawTapeMove := by
  have hl : Primrec fun arg : RawTape × ℕ ↦ arg.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hh : Primrec fun arg : RawTape × ℕ ↦ arg.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec fun arg : RawTape × ℕ ↦ arg.1.2 := Primrec.snd.comp Primrec.fst
  have hbr0 : Primrec fun arg : RawTape × ℕ ↦
      ((arg.1.1.1.tail, arg.1.1.1.head?.getD none), arg.1.1.2 :: arg.1.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.list_tail.comp hl)
        (Primrec.option_getD.comp (Primrec.list_head?.comp hl) (Primrec.const none)))
      (Primrec.list_cons.comp hh hr)
  have hbr2 : Primrec fun arg : RawTape × ℕ ↦
      ((arg.1.1.2 :: arg.1.1.1, arg.1.2.head?.getD none), arg.1.2.tail) :=
    Primrec.pair
      (Primrec.pair (Primrec.list_cons.comp hh hl)
        (Primrec.option_getD.comp (Primrec.list_head?.comp hr) (Primrec.const none)))
      (Primrec.list_tail.comp hr)
  exact Primrec₂.mk <| Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) hbr0
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) hbr2 Primrec.fst)

private theorem primrec_rawTapeStep : Primrec₂ rawTapeStep :=
  Primrec₂.mk <| primrec_rawTapeMove.comp
    (primrec_rawTapeWrite.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

/-! ### Finite transition table representation `OracleMachineDesc` -/

/-- Transition lookup key: `((state, inSym), (workSyms, ansSym))`. -/
abbrev RuleKey : Type := (ℕ × Option Bool) × (List (Option Bool) × Option Bool)

/-- Local transition payload:
`(((inMove, workActs), (outSym, nextState)), (qSym, ansMove))`. -/
abbrev RuleLocal : Type :=
  ((ℕ × List (Option (Option Bool) × ℕ)) × (Option Bool × Option ℕ)) × (Option Bool × ℕ)

/-- Transition action: `(some loc, 0)` for a local step or `(none, nextState)` for an oracle
query. -/
abbrev RuleAction : Type := Option RuleLocal × ℕ

/-- Effective `Primcodable` description of a clocked deterministic multi-tape oracle machine:
`(((numWorkTapes, initState), (clockC, clockD)), rules)`. -/
abbrev OracleMachineDesc : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × List (RuleKey × RuleAction)

/-- Effective `Primcodable` simulation state:
`(((state, inPos), (workTapes, output)), (queryBuf, ansTape))`. -/
abbrev SimState : Type :=
  ((Option ℕ × ℕ) × (List RawTape × List Bool)) × (List Bool × RawTape)

/-- Default trivial halting machine description. -/
def defaultOracleDesc : OracleMachineDesc := (((0, 0), (0, 0)), [])

/-- Clock bound `c * (m + 1) ^ d` of an `OracleMachineDesc` on inputs of length `m`. -/
def descClock (desc : OracleMachineDesc) (m : ℕ) : ℕ :=
  desc.1.2.1 * (m + 1) ^ desc.1.2.2

/-- Formula for `descClock`. -/
theorem descClock_eq (desc : OracleMachineDesc) (m : ℕ) :
    descClock desc m = desc.1.2.1 * (m + 1) ^ desc.1.2.2 := by rfl

/-- Initial simulation state for `desc` on `input`. -/
def initSimState (desc : OracleMachineDesc) : SimState :=
  (((some desc.1.1.2, 1), (List.replicate desc.1.1.1 rawTapeNil, [])), ([], rawTapeNil))

/-- Lookup the first value matching `key` in an association list. -/
def assocLookup {α β : Type*} [DecidableEq α] (L : List (α × β)) (key : α) : Option β :=
  L.foldr (fun kv acc ↦ if kv.1 = key then some kv.2 else acc) none

private theorem primrec₂_assocLookup {α β : Type*} [Primcodable α] [Primcodable β]
    [DecidableEq α] : Primrec₂ (assocLookup (α := α) (β := β)) := by
  have hstep : Primrec₂ fun (arg : List (α × β) × α) (kvAcc : (α × β) × Option β) ↦
      if kvAcc.1.1 = arg.2 then some kvAcc.1.2 else kvAcc.2 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| (Primrec.list_foldr Primrec.fst (Primrec.const none) hstep).of_eq fun _ ↦ rfl

/-- Raw input-head movement matching `Turing.moveInputPos`. -/
def rawMoveInputPos (inputLen pos dir : ℕ) : ℕ :=
  if dir = 0 then pos - 1
  else if dir = 2 then (if pos < inputLen + 1 then pos + 1 else inputLen + 1)
  else pos

private theorem rawMoveInputPos_eq_moveInputPos {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    rawMoveInputPos n pos.val (signToNat m) = (moveInputPos pos m).val := by
  cases m with
  | neg =>
    simp only [signToNat, rawMoveInputPos, ↓reduceIte]
    by_cases h0 : pos = 0
    · subst h0; simp
    · rw [moveInputPos_neg_of_ne_left pos h0]
  | zero =>
    simp [signToNat, rawMoveInputPos]
  | pos =>
    simp only [signToNat, rawMoveInputPos, OfNat.ofNat_ne_zero, ↓reduceIte]
    by_cases hr : pos.val = n + 1
    · have hpos : pos = ⟨n + 1, by omega⟩ := Fin.ext hr
      have h1 : SignType.pos = (1 : SignType) := rfl
      rw [hpos, h1, moveInputPos_rightBoundary]
      simp
    · have hlt : pos.val < n + 1 := by have := pos.isLt; omega
      simp only [hlt, ↓reduceIte]
      rw [moveInputPos_pos_of_ne_right pos hr]

/-- One deterministic simulation step of `desc` on `input` with oracle `ans : List Bool → Bool`. -/
def simStep (desc : OracleMachineDesc) (input : List Bool) (ans : List Bool → Bool)
    (st : SimState) : SimState :=
  match st.1.1.1 with
  | none => st
  | some s =>
    let inSym : Option Bool := ((none :: input.map some)[st.1.1.2]?).getD none
    let workSyms : List (Option Bool) := st.1.2.1.map fun t ↦ t.1.2
    let ansSym : Option Bool := st.2.2.1.2
    match assocLookup desc.2 ((s, inSym), (workSyms, ansSym)) with
    | none => (((none, st.1.1.2), st.1.2), st.2)
    | some (some loc, _) =>
      let newPos := rawMoveInputPos input.length st.1.1.2 loc.1.1.1
      let newWork := (List.range st.1.2.1.length).map fun i ↦
        rawTapeStep ((st.1.2.1[i]?).getD rawTapeNil) ((loc.1.1.2[i]?).getD (none, 1))
      let newOut := st.1.2.2 ++ loc.1.2.1.toList
      let newQBuf := st.2.1 ++ loc.2.1.toList
      let newAns := rawTapeStep st.2.2 (none, loc.2.2)
      (((loc.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns))
    | some (none, nextS) =>
      let reply := [ans st.2.1]
      (((some nextS, st.1.1.2), st.1.2), ([], rawTapeMk₁ reply))

/-- Output of running `desc` on `input` for `fuel` steps with oracle `ans`. -/
def runOracleDescFuel (desc : OracleMachineDesc) (input : List Bool) (fuel : ℕ)
    (ans : List Bool → Bool) : List Bool :=
  ((simStep desc input ans)^[fuel] (initSimState desc)).1.2.2

/-- Clocked output of `desc` on `input` with oracle `ans`. -/
def runOracleDesc (desc : OracleMachineDesc) (input : List Bool)
    (ans : List Bool → Bool) : List Bool :=
  runOracleDescFuel desc input (descClock desc input.length) ans

/-- Query-length invariance: `runOracleDescFuel desc input fuel` depends only on oracle answers
on queries of length strictly less than `fuel`. -/
theorem runOracleDescFuel_congr_oracle (desc : OracleMachineDesc) (input : List Bool)
    (fuel : ℕ) {ans₁ ans₂ : List Bool → Bool}
    (h : ∀ w : List Bool, w.length < fuel → ans₁ w = ans₂ w) :
    runOracleDescFuel desc input fuel ans₁ = runOracleDescFuel desc input fuel ans₂ := by
  have hinv : ∀ t ≤ fuel,
      (simStep desc input ans₁)^[t] (initSimState desc) =
        (simStep desc input ans₂)^[t] (initSimState desc) ∧
      ((simStep desc input ans₁)^[t] (initSimState desc)).2.1.length ≤ t := by
    intro t ht
    induction t with
    | zero => simp [initSimState]
    | succ t ih =>
      obtain ⟨heq, hlen⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq]
      set st := (simStep desc input ans₁)^[t] (initSimState desc)
      have hlen' : st.2.1.length ≤ t := hlen
      have hstep_eq : simStep desc input ans₁ st = simStep desc input ans₂ st ∧
          (simStep desc input ans₁ st).2.1.length ≤ t + 1 := by
        unfold simStep
        cases hst : st.1.1.1 with
        | none => exact ⟨rfl, by simpa using hlen'.trans (Nat.le_succ t)⟩
        | some s =>
          dsimp only []
          cases hlu : assocLookup desc.2
              ((s, ((none :: input.map some)[st.1.1.2]?).getD none),
                (st.1.2.1.map fun t ↦ t.1.2, st.2.2.1.2)) with
          | none => exact ⟨rfl, by simpa using hlen'.trans (Nat.le_succ t)⟩
          | some act =>
            rcases act with ⟨locOpt, nextS⟩
            cases locOpt with
            | some loc =>
              refine ⟨rfl, ?_⟩
              simp only [List.length_append]
              have : loc.2.1.toList.length ≤ 1 := by cases loc.2.1 <;> simp
              omega
            | none =>
              have hans : ans₁ st.2.1 = ans₂ st.2.1 := h st.2.1 (by omega)
              simp [hans]
      exact hstep_eq
  exact congrArg (fun st : SimState ↦ st.1.2.2) (hinv fuel le_rfl).1

/-- Query-length invariance for `runOracleDesc`: depends only on oracle answers on queries of
length strictly less than `descClock desc input.length`. -/
theorem runOracleDesc_congr_oracle (desc : OracleMachineDesc) (input : List Bool)
    {ans₁ ans₂ : List Bool → Bool}
    (h : ∀ w : List Bool, w.length < descClock desc input.length → ans₁ w = ans₂ w) :
    runOracleDesc desc input ans₁ = runOracleDesc desc input ans₂ :=
  runOracleDescFuel_congr_oracle desc input (descClock desc input.length) h

private theorem primrec₂_nat_pow : Primrec₂ (fun a b : ℕ ↦ a ^ b) := by
  have hstep : Primrec₂ fun (a : ℕ) (ni : ℕ × ℕ) ↦ ni.2 * a :=
    Primrec₂.mk <| Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact (Primrec.nat_rec (Primrec.const 1) hstep).of_eq fun a b ↦ by
    induction b with
    | zero => rfl
    | succ n ih =>
      change Nat.rec 1 (fun _ IH ↦ IH * a) n * a = a ^ (n + 1)
      rw [pow_succ, ih]

/-- `descClock` is primitive recursive. -/
theorem primrec₂_descClock : Primrec₂ descClock :=
  Primrec₂.mk <| Primrec.nat_mul.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (primrec₂_nat_pow.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))

/-- Higher-order primitive recursiveness of `simStep` for any `Primrec₂` oracle family `fAns`. -/
theorem primrec_simStep_of_oracle {α : Type*} [Primcodable α]
    {fDesc : α → OracleMachineDesc} {fInput : α → List Bool} {fAns : α → List Bool → Bool}
    (hDesc : Primrec fDesc) (hInput : Primrec fInput) (hAns : Primrec₂ fAns) :
    Primrec fun arg : α × SimState ↦ simStep (fDesc arg.1) (fInput arg.1) (fAns arg.1) arg.2 := by
  have ha : Primrec fun arg : α × SimState ↦ arg.1 := Primrec.fst
  have hst : Primrec fun arg : α × SimState ↦ arg.2 := Primrec.snd
  have hd : Primrec fun arg : α × SimState ↦ fDesc arg.1 := hDesc.comp ha
  have hin : Primrec fun arg : α × SimState ↦ fInput arg.1 := hInput.comp ha
  have hstate : Primrec fun arg : α × SimState ↦ arg.2.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hst))
  have hpos : Primrec fun arg : α × SimState ↦ arg.2.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hst))
  have hwork : Primrec fun arg : α × SimState ↦ arg.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hst))
  have hout : Primrec fun arg : α × SimState ↦ arg.2.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hst))
  have hqbuf : Primrec fun arg : α × SimState ↦ arg.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hst)
  have hansT : Primrec fun arg : α × SimState ↦ arg.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hst)
  have hinSym : Primrec fun arg : α × SimState ↦
      ((none :: (fInput arg.1).map some)[arg.2.1.1.2]?).getD none :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Primrec.list_cons.comp (Primrec.const none)
          (Primrec.list_map hin (Primrec.option_some.comp Primrec.snd).to₂))
        hpos)
      (Primrec.const none)
  have hworkSyms : Primrec fun arg : α × SimState ↦ arg.2.1.2.1.map fun t ↦ t.1.2 :=
    Primrec.list_map hwork (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to₂
  have hansSym : Primrec fun arg : α × SimState ↦ arg.2.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp hansT)
  -- Local branch given `(arg, loc)`:
  have hoptToList : Primrec (fun o : Option Bool ↦ o.toList) := by
    have hsome : Primrec₂ fun (_ : Option Bool) (b : Bool) ↦ ([b] : List Bool) :=
      Primrec₂.mk <| Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Bool))
    exact (Primrec.option_casesOn Primrec.id (Primrec.const ([] : List Bool)) hsome).of_eq
      fun o ↦ by cases o <;> simp
  have hrawMovePos : Primrec fun z : (ℕ × ℕ) × ℕ ↦ rawMoveInputPos z.1.1 z.1.2 z.2 := by
    have hlen : Primrec fun z : (ℕ × ℕ) × ℕ ↦ z.1.1 := Primrec.fst.comp Primrec.fst
    have hp : Primrec fun z : (ℕ × ℕ) × ℕ ↦ z.1.2 := Primrec.snd.comp Primrec.fst
    have hdir : Primrec fun z : (ℕ × ℕ) × ℕ ↦ z.2 := Primrec.snd
    exact Primrec.ite (Primrec.eq.comp hdir (Primrec.const 0))
      (Primrec.nat_sub.comp hp (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hdir (Primrec.const 2))
        (Primrec.ite (Primrec.nat_lt.comp hp (Primrec.succ.comp hlen))
          (Primrec.succ.comp hp) (Primrec.succ.comp hlen))
        hp)
  have hlocBr : Primrec fun z : (α × SimState) × RuleLocal ↦
      let newPos := rawMoveInputPos (fInput z.1.1).length z.1.2.1.1.2 z.2.1.1.1
      let newWork := (List.range z.1.2.1.2.1.length).map fun i ↦
        rawTapeStep ((z.1.2.1.2.1[i]?).getD rawTapeNil) ((z.2.1.1.2[i]?).getD (none, 1))
      let newOut := z.1.2.1.2.2 ++ z.2.1.2.1.toList
      let newQBuf := z.1.2.2.1 ++ z.2.2.1.toList
      let newAns := rawTapeStep z.1.2.2.2 (none, z.2.2.2)
      (((z.2.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns)) := by
    have hnewPos : Primrec fun z : (α × SimState) × RuleLocal ↦
        rawMoveInputPos (fInput z.1.1).length z.1.2.1.1.2 z.2.1.1.1 :=
      hrawMovePos.comp <| Primrec.pair
        (Primrec.pair (Primrec.list_length.comp (hin.comp Primrec.fst)) (hpos.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    have hnewWork : Primrec fun z : (α × SimState) × RuleLocal ↦
        (List.range z.1.2.1.2.1.length).map fun i ↦
          rawTapeStep ((z.1.2.1.2.1[i]?).getD rawTapeNil) ((z.2.1.1.2[i]?).getD (none, 1)) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (hwork.comp Primrec.fst)))
        (Primrec₂.mk <| primrec_rawTapeStep.comp
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp (hwork.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
            (Primrec.const rawTapeNil))
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
                (Primrec.snd.comp Primrec.fst))))
              Primrec.snd)
            (Primrec.const (none, 1))))
    have hnewOut : Primrec fun z : (α × SimState) × RuleLocal ↦
        z.1.2.1.2.2 ++ z.2.1.2.1.toList :=
      Primrec.list_append.comp (hout.comp Primrec.fst)
        (hoptToList.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    have hnewQBuf : Primrec fun z : (α × SimState) × RuleLocal ↦
        z.1.2.2.1 ++ z.2.2.1.toList :=
      Primrec.list_append.comp (hqbuf.comp Primrec.fst)
        (hoptToList.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hnewAns : Primrec fun z : (α × SimState) × RuleLocal ↦
        rawTapeStep z.1.2.2.2 (none, z.2.2.2) :=
      primrec_rawTapeStep.comp (hansT.comp Primrec.fst)
        (Primrec.pair (Primrec.const none) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec.pair
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) hnewPos)
        (Primrec.pair hnewWork hnewOut))
      (Primrec.pair hnewQBuf hnewAns)
  -- Query branch given `(arg, nextS)`:
  have hqryBr : Primrec fun z : (α × SimState) × ℕ ↦
      (((some z.2, z.1.2.1.1.2), z.1.2.1.2), ([], rawTapeMk₁ [fAns z.1.1 z.1.2.2.1])) :=
    Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.option_some.comp Primrec.snd) (hpos.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.pair (Primrec.const ([] : List Bool))
        (Primrec.pair
          (Primrec.pair (Primrec.const ([] : List (Option Bool)))
            (Primrec.option_some.comp (hAns.comp (ha.comp Primrec.fst) (hqbuf.comp Primrec.fst))))
          (Primrec.const ([] : List (Option Bool)))))
  -- Dispatch on `RuleAction = Option RuleLocal × ℕ`:
  have hlocBr2 : Primrec₂ fun (z : (α × SimState) × RuleAction) (loc : RuleLocal) ↦
      let newPos := rawMoveInputPos (fInput z.1.1).length z.1.2.1.1.2 loc.1.1.1
      let newWork := (List.range z.1.2.1.2.1.length).map fun i ↦
        rawTapeStep ((z.1.2.1.2.1[i]?).getD rawTapeNil) ((loc.1.1.2[i]?).getD (none, 1))
      let newOut := z.1.2.1.2.2 ++ loc.1.2.1.toList
      let newQBuf := z.1.2.2.1 ++ loc.2.1.toList
      let newAns := rawTapeStep z.1.2.2.2 (none, loc.2.2)
      (((loc.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns)) :=
    Primrec₂.mk <| hlocBr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hactBr : Primrec fun z : (α × SimState) × RuleAction ↦
      match z.2 with
      | (some loc, _) =>
        let newPos := rawMoveInputPos (fInput z.1.1).length z.1.2.1.1.2 loc.1.1.1
        let newWork := (List.range z.1.2.1.2.1.length).map fun i ↦
          rawTapeStep ((z.1.2.1.2.1[i]?).getD rawTapeNil) ((loc.1.1.2[i]?).getD (none, 1))
        let newOut := z.1.2.1.2.2 ++ loc.1.2.1.toList
        let newQBuf := z.1.2.2.1 ++ loc.2.1.toList
        let newAns := rawTapeStep z.1.2.2.2 (none, loc.2.2)
        (((loc.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns))
      | (none, nextS) =>
        (((some nextS, z.1.2.1.1.2), z.1.2.1.2), ([], rawTapeMk₁ [fAns z.1.1 z.1.2.2.1])) :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (hqryBr.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
      hlocBr2).of_eq fun z ↦ by
      rcases z with ⟨arg, ⟨locOpt, nextS⟩⟩
      cases locOpt <;> rfl
  -- Lookup dispatch given `(arg, s)`:
  have hsomeS : Primrec₂ fun (arg : α × SimState) (s : ℕ) ↦
      match assocLookup (fDesc arg.1).2
          ((s, ((none :: (fInput arg.1).map some)[arg.2.1.1.2]?).getD none),
            (arg.2.1.2.1.map fun t ↦ t.1.2, arg.2.2.2.1.2)) with
      | none => (((none, arg.2.1.1.2), arg.2.1.2), arg.2.2)
      | some (some loc, _) =>
        let newPos := rawMoveInputPos (fInput arg.1).length arg.2.1.1.2 loc.1.1.1
        let newWork := (List.range arg.2.1.2.1.length).map fun i ↦
          rawTapeStep ((arg.2.1.2.1[i]?).getD rawTapeNil) ((loc.1.1.2[i]?).getD (none, 1))
        let newOut := arg.2.1.2.2 ++ loc.1.2.1.toList
        let newQBuf := arg.2.2.1 ++ loc.2.1.toList
        let newAns := rawTapeStep arg.2.2.2 (none, loc.2.2)
        (((loc.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns))
      | some (none, nextS) =>
        (((some nextS, arg.2.1.1.2), arg.2.1.2), ([], rawTapeMk₁ [fAns arg.1 arg.2.2.1])) := by
    have hlu : Primrec fun z : (α × SimState) × ℕ ↦
        assocLookup (fDesc z.1.1).2
          ((z.2, ((none :: (fInput z.1.1).map some)[z.1.2.1.1.2]?).getD none),
            (z.1.2.1.2.1.map fun t ↦ t.1.2, z.1.2.2.2.1.2)) :=
      primrec₂_assocLookup.comp (Primrec.snd.comp (hd.comp Primrec.fst))
        (Primrec.pair (Primrec.pair Primrec.snd (hinSym.comp Primrec.fst))
          (Primrec.pair (hworkSyms.comp Primrec.fst) (hansSym.comp Primrec.fst)))
    have hnone : Primrec fun z : (α × SimState) × ℕ ↦
        (((none, z.1.2.1.1.2), z.1.2.1.2), z.1.2.2) :=
      Primrec.pair
        (Primrec.pair (Primrec.pair (Primrec.const (none : Option ℕ)) (hpos.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hactBr2 : Primrec₂ fun (z : (α × SimState) × ℕ) (act : RuleAction) ↦
        match act with
        | (some loc, _) =>
          let newPos := rawMoveInputPos (fInput z.1.1).length z.1.2.1.1.2 loc.1.1.1
          let newWork := (List.range z.1.2.1.2.1.length).map fun i ↦
            rawTapeStep ((z.1.2.1.2.1[i]?).getD rawTapeNil) ((loc.1.1.2[i]?).getD (none, 1))
          let newOut := z.1.2.1.2.2 ++ loc.1.2.1.toList
          let newQBuf := z.1.2.2.1 ++ loc.2.1.toList
          let newAns := rawTapeStep z.1.2.2.2 (none, loc.2.2)
          (((loc.1.2.2, newPos), (newWork, newOut)), (newQBuf, newAns))
        | (none, nextS) =>
          (((some nextS, z.1.2.1.1.2), z.1.2.1.2), ([], rawTapeMk₁ [fAns z.1.1 z.1.2.2.1])) :=
      Primrec₂.mk <| hactBr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact Primrec₂.mk <| (Primrec.option_casesOn hlu hnone hactBr2).of_eq fun z ↦ by
      cases assocLookup (fDesc z.1.1).2
          ((z.2, ((none :: (fInput z.1.1).map some)[z.1.2.1.1.2]?).getD none),
            (z.1.2.1.2.1.map fun t ↦ t.1.2, z.1.2.2.2.1.2)) with
      | none => rfl
      | some act => rcases act with ⟨locOpt, nextS⟩; cases locOpt <;> rfl
  exact (Primrec.option_casesOn hstate hst hsomeS).of_eq fun arg ↦ by
    dsimp only [simStep]
    cases arg.2.1.1.1 <;> rfl

/-- Higher-order primitive recursiveness of `runOracleDescFuel` for any `Primrec₂` oracle family. -/
theorem primrec_runOracleDescFuel_of_oracle {α : Type*} [Primcodable α]
    {fDesc : α → OracleMachineDesc} {fInput : α → List Bool} {fFuel : α → ℕ}
    {fAns : α → List Bool → Bool}
    (hDesc : Primrec fDesc) (hInput : Primrec fInput) (hFuel : Primrec fFuel)
    (hAns : Primrec₂ fAns) :
    Primrec fun a ↦ runOracleDescFuel (fDesc a) (fInput a) (fFuel a) (fAns a) := by
  have hinit : Primrec fun a : α ↦ initSimState (fDesc a) :=
    (Primrec.pair
      (Primrec.pair
        (Primrec.pair (Primrec.option_some.comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hDesc))))
          (Primrec.const 1))
        (Primrec.pair
          (Primrec.list_map (Primrec.list_range.comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hDesc))))
            (Primrec.const rawTapeNil).to₂)
          (Primrec.const ([] : List Bool))))
      (Primrec.const (([] : List Bool), rawTapeNil))).of_eq fun a ↦ by
        simp [initSimState]
  have hstep := primrec_simStep_of_oracle hDesc hInput hAns
  have hiter : Primrec fun a : α ↦
      (simStep (fDesc a) (fInput a) (fAns a))^[fFuel a] (initSimState (fDesc a)) := by
    have hrec_step : Primrec₂ fun (a : α) (ns : ℕ × SimState) ↦
        simStep (fDesc a) (fInput a) (fAns a) ns.2 :=
      Primrec₂.mk <| hstep.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))
    exact ((Primrec.nat_rec hinit hrec_step).comp Primrec.id hFuel).of_eq fun a ↦ by
      induction fFuel a with
      | zero => rfl
      | succ n ih =>
        dsimp only [id] at ih ⊢
        change simStep (fDesc a) (fInput a) (fAns a)
            (Nat.rec (initSimState (fDesc a))
              (fun _ IH ↦ simStep (fDesc a) (fInput a) (fAns a) IH) n) = _
        rw [Function.iterate_succ_apply', ih]
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hiter))

/-- Higher-order primitive recursiveness of `runOracleDesc` for any `Primrec₂` oracle family. -/
theorem primrec_runOracleDesc_of_oracle {α : Type*} [Primcodable α]
    {fDesc : α → OracleMachineDesc} {fInput : α → List Bool} {fAns : α → List Bool → Bool}
    (hDesc : Primrec fDesc) (hInput : Primrec fInput) (hAns : Primrec₂ fAns) :
    Primrec fun a ↦ runOracleDesc (fDesc a) (fInput a) (fAns a) :=
  primrec_runOracleDescFuel_of_oracle hDesc hInput
    (primrec₂_descClock.comp hDesc (Primrec.list_length.comp hInput)) hAns

/-! ### Compilation of `MultiTapePTM` to `OracleMachineDesc` and universal enumeration -/

/-- Compile a `MultiTapePTM k Bool (Fin m) Unit` (with coin fixed to `false`) and clock `(c, d)`
into an equivalent finite `OracleMachineDesc`. -/
noncomputable def compilePTM {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (c d : ℕ) : OracleMachineDesc := by
  classical
  let allKeys : List (Fin m × Option Bool × (Fin k → Option Bool) × Option Bool) :=
    Finset.univ.toList
  let rules : List (RuleKey × RuleAction) := allKeys.map fun ⟨s, inS, wS, aS⟩ ↦
    let key : RuleKey := ((s.val, inS), ((List.finRange k).map wS, aS))
    let act : RuleAction :=
      match machine.tr s inS wS (fun _ ↦ aS) false with
      | .step a qS aM =>
        let workActs := (List.finRange k).map fun i ↦
          ((a.workTapes i).1, signToNat (a.workTapes i).2)
        (some (((signToNat a.inputTape, workActs), (a.output, a.state.map Fin.val)),
          (qS (), signToNat (aM ()))), 0)
      | .query () next => (none, next.val)
    (key, act)
  exact (((k, machine.initial.val), (c, d)), rules)

private theorem assocLookup_map_of_nodup {α β γ : Type*} [DecidableEq β]
    {L : List α} {f : α → β} {g : α → γ} {a : α}
    (hmem : a ∈ L) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    assocLookup (L.map fun x ↦ (f x, g x)) (f a) = some (g a) := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, assocLookup, List.foldr_cons]
    by_cases heq : f hd = f a
    · have hda : hd = a := hinj hd a heq
      simp [hda]
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl heq
      · exact ih htl

/-- Simulation invariant relating `SimState` and `FiniteConfig k Bool (Fin m) Unit`. -/
private def SimMatches {k m : ℕ} (input : List Bool) (st : SimState)
    (cfg : MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit) : Prop :=
  cfg.tapes.input = input ∧
  st.1.1.1 = cfg.tapes.state.map Fin.val ∧
  st.1.1.2 = cfg.tapes.inputPos.val ∧
  st.1.2.1.length = k ∧
  (∀ i : Fin k, RawTapeEquiv ((st.1.2.1[i.val]?).getD rawTapeNil) (cfg.tapes.workTapes i)) ∧
  st.1.2.2 = cfg.tapes.output ∧
  st.2.1 = (cfg.channels ()).1 ∧
  RawTapeEquiv st.2.2 (cfg.channels ()).2

/-- `compilePTM` reproduces `MultiTapePTM.answerStep` identically at every step. -/
theorem runOracleDesc_compilePTM {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (c d : ℕ) (input : List Bool) (ans : List Bool → Bool) :
    runOracleDesc (compilePTM machine c d) input ans =
      ((machine.answerStep (fun q ↦ [ans q.2]))^[c * (input.length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial input)).tapes.output := by
  classical
  have hstep_match : ∀ t : ℕ,
      SimMatches input ((simStep (compilePTM machine c d) input ans)^[t]
        (initSimState (compilePTM machine c d)))
        ((machine.answerStep (fun q ↦ [ans q.2]))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial input)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, rfl, rfl, by simp [initSimState, compilePTM], ?_, rfl, rfl, rawTapeEquiv_nil⟩
      intro i
      change RawTapeEquiv (((List.replicate k rawTapeNil)[i.val]?).getD rawTapeNil) BiTape.nil
      simp only [List.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]
      exact rawTapeEquiv_nil
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set st := (simStep (compilePTM machine c d) input ans)^[t]
        (initSimState (compilePTM machine c d))
      set cfg := (machine.answerStep (fun q ↦ [ans q.2]))^[t]
        (MultiTapeMachine.FiniteConfig.init machine.initial input)
      obtain ⟨hin, hst_eq, hpos_eq, hlen_w, hwork_eq, hout_eq, hq_eq, hans_eq⟩ := ih
      unfold simStep MultiTapePTM.answerStep
      cases hcst : cfg.tapes.state with
      | none =>
        rw [hcst, Option.map_none] at hst_eq
        rw [hst_eq]
        exact ⟨hin, by rw [hcst]; exact hst_eq, hpos_eq, hlen_w, hwork_eq, hout_eq, hq_eq, hans_eq⟩
      | some s =>
        rw [hcst, Option.map_some] at hst_eq
        rw [hst_eq]
        have hinSym : ((none :: input.map some)[st.1.1.2]?).getD none = cfg.tapes.inputSymbol := by
          rw [FiniteCfg.inputSymbol_eq_getD, ← hpos_eq, hin]
        have hworkSyms : (st.1.2.1.map fun t ↦ t.1.2) =
            (List.finRange k).map cfg.tapes.workTapeSymbols := by
          apply List.ext_getElem (by simp [hlen_w])
          intro i hi1 hi2
          rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
          have hi1' : i < st.1.2.1.length := by simpa using hi1
          have hi_lt : i < k := by omega
          have hw := hwork_eq ⟨i, hi_lt⟩ 0
          change (st.1.2.1[i]?.getD rawTapeNil).1.2 = cfg.tapes.workTapeSymbols ⟨i, hi_lt⟩ at hw
          rw [List.getElem?_eq_getElem hi1', Option.getD_some] at hw
          exact hw
        have hansSym : st.2.2.1.2 = cfg.answerSymbols () := by
          simpa [MultiTapeMachine.FiniteConfig.answerSymbols, rawTapeRead, BiTape.read_zero] using
            hans_eq 0
        have hinj : ∀ p₁ p₂ : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool,
            (((p₁.1.val, p₁.2.1), ((List.finRange k).map p₁.2.2.1, p₁.2.2.2)) : RuleKey) =
              ((p₂.1.val, p₂.2.1), ((List.finRange k).map p₂.2.2.1, p₂.2.2.2)) → p₁ = p₂ := by
          rintro ⟨s1, i1, w1, a1⟩ ⟨s2, i2, w2, a2⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨⟨hs, hi⟩, ⟨hw, ha⟩⟩ := h
          have hw' : w1 = w2 := by
            funext j
            have hj := congrArg (fun L : List (Option Bool) ↦ L[j.val]?) hw
            have hlt : j.val < (List.finRange k).length := by simp
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt,
              List.getElem_finRange] at hj
            exact Option.some.inj hj
          exact Prod.ext (Fin.ext hs) (Prod.ext hi (Prod.ext hw' ha))
        have hlu := assocLookup_map_of_nodup (L := Finset.univ.toList)
          (f := fun p : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool ↦
            (((p.1.val, p.2.1), ((List.finRange k).map p.2.2.1, p.2.2.2)) : RuleKey))
          (g := fun p : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool ↦
            match machine.tr p.1 p.2.1 p.2.2.1 (fun _ ↦ p.2.2.2) false with
            | .step a qS aM =>
              let workActs := (List.finRange k).map fun i ↦
                ((a.workTapes i).1, signToNat (a.workTapes i).2)
              (some (((signToNat a.inputTape, workActs), (a.output, a.state.map Fin.val)),
                (qS (), signToNat (aM ()))), 0)
            | .query () next => (none, next.val))
          (a := (s, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols, cfg.answerSymbols ()))
          (Finset.mem_toList.mpr (Finset.mem_univ _)) hinj
        have hkey_eq : ((s.val, ((none :: input.map some)[st.1.1.2]?).getD none),
            (st.1.2.1.map fun t ↦ t.1.2, st.2.2.1.2)) =
            ((s.val, cfg.tapes.inputSymbol),
              ((List.finRange k).map cfg.tapes.workTapeSymbols, cfg.answerSymbols ())) := by
          rw [hinSym, hworkSyms, hansSym]
        have hans_fun : (fun _ : Unit ↦ cfg.answerSymbols ()) = cfg.answerSymbols := by
          funext ⟨⟩; rfl
        have hlu' : assocLookup (compilePTM machine c d).2
            ((s.val, ((none :: input.map some)[st.1.1.2]?).getD none),
              (st.1.2.1.map fun t ↦ t.1.2, st.2.2.1.2)) =
            some (match machine.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols false with
              | .step a qS aM =>
                let workActs := (List.finRange k).map fun i ↦
                  ((a.workTapes i).1, signToNat (a.workTapes i).2)
                (some (((signToNat a.inputTape, workActs), (a.output, a.state.map Fin.val)),
                  (qS (), signToNat (aM ()))), 0)
              | .query () next => (none, next.val)) := by
          rw [hkey_eq]; dsimp only [compilePTM]; rw [hlu, hans_fun]
        dsimp only []
        rw [hlu']
        cases htr : machine.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step a qS aM =>
          refine ⟨hin, rfl, ?_, by simp [hlen_w], ?_, ?_, ?_, ?_⟩
          · rw [hpos_eq, ← hin]
            exact rawMoveInputPos_eq_moveInputPos cfg.tapes.inputPos a.inputTape
          · intro i
            have hi_lt : i.val < (List.finRange k).length := by simp
            simp only [hlen_w, List.getElem?_map, List.getElem?_range, i.isLt, Option.map_some,
              Option.getD_some, List.getElem?_eq_getElem hi_lt, List.getElem_finRange,
              MultiTapeMachine.FiniteConfig.step, FiniteCfg.step]
            exact rawTapeEquiv_step (hwork_eq i) (a.workTapes i)
          · simp [hout_eq, MultiTapeMachine.FiniteConfig.step, FiniteCfg.step]
          · simp [hq_eq, MultiTapeMachine.FiniteConfig.step]
          · simpa [MultiTapeMachine.FiniteConfig.step] using
              rawTapeEquiv_step hans_eq (none, aM ())
        | query op next =>
          cases op
          refine ⟨hin, rfl, hpos_eq, hlen_w, hwork_eq, hout_eq, ?_, ?_⟩
          · simp [MultiTapeMachine.FiniteConfig.receive]
          · rw [hq_eq]
            simpa [MultiTapeMachine.FiniteConfig.receive] using
              rawTapeEquiv_mk₁ [ans (cfg.channels ()).1]
  have hfin := hstep_match (c * (input.length + 1) ^ d)
  simpa [runOracleDesc, runOracleDescFuel, descClock, compilePTM] using hfin.2.2.2.2.2.1

/-- Effective primitive recursive enumeration of all `OracleMachineDesc`s in which every
description occurs infinitely often (`arXiv:2605.16261`, §2.2 & §3.1). -/
def enumOracleDesc (l : ℕ) : OracleMachineDesc :=
  (decode (α := OracleMachineDesc) l.unpair.1).getD defaultOracleDesc

/-- `enumOracleDesc` is primitive recursive. -/
theorem primrec_enumOracleDesc : Primrec enumOracleDesc :=
  Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.const defaultOracleDesc)

/-- Every `OracleMachineDesc` appears at arbitrarily large indices `l` in `enumOracleDesc`. -/
theorem exists_ge_enumOracleDesc_eq (desc : OracleMachineDesc) (L₀ : ℕ) :
    ∃ l ≥ L₀, enumOracleDesc l = desc := by
  refine ⟨Nat.pair (encode desc) L₀, Nat.right_le_pair _ _, ?_⟩
  simp [enumOracleDesc, Nat.unpair_pair, encodek]

/-- Every polynomial-time oracle function `f : ℕ → ℕ` (unary input, binary output) relative to `A`
is realized identically on all unary inputs by some `desc : OracleMachineDesc` occurring
infinitely often in `enumOracleDesc`. -/
theorem exists_enumOracleDesc_of_computableInPolyTimeWithOracle
    {A : Set (List Bool)} {f : ℕ → ℕ}
    (hf : ComputableInPolyTimeWithOracle A f encUnary encNat) :
    ∃ desc : OracleMachineDesc,
      (∀ L₀ : ℕ, ∃ l ≥ L₀, enumOracleDesc l = desc) ∧
      ∀ m : ℕ, bitsToNat (runOracleDesc desc (encUnary m)
        (fun w ↦ by classical exact decide (w ∈ A))) = f m := by
  classical
  obtain ⟨program, hcert, hprog⟩ := hf
  obtain ⟨k, mS, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  refine ⟨compilePTM machine c d, fun L₀ ↦ exists_ge_enumOracleDesc_eq _ L₀, fun m ↦ ?_⟩
  have h1 := hrun m (languageOracle A)
  rw [hprog m, MultiTapePTM.interpret_run_pure_false] at h1
  have hlang : languageOracle A = fun q : Unit × List Bool ↦ [decide (q.2 ∈ A)] := by
    funext ⟨⟨⟩, w⟩; simp [languageOracle_apply]
  rw [hlang] at h1
  have h2 := runOracleDesc_compilePTM machine c d (encUnary m) (fun w ↦ decide (w ∈ A))
  rw [h2, h1, encNat_apply]
  exact bitsToNat_bits (f m)

end Papers.arxiv_2605_16261
